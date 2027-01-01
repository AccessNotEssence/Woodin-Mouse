#!/usr/bin/env python3
"""
verify_qasm_audit.py
Woodin-Mouse v2.0 OpenQASM 3.0 Pauli Anticommutation Tamper-Audit Verifier.

Performs four layers of local verification (zero external network / pip deps):
  1. Algebraic verification of 2x2 Pauli anticommutation (X*Z = -Z*X, etc.).
  2. Strict OpenQASM 3.0 statement parsing of the `.qasm` circuit files on disk
     into both an `openqasm3.ast.Program` AST (validated via `openqasm3.dumps`)
     and a `qiskit.QuantumCircuit` (validated via `qiskit.qasm3.dumps`).
  3. 4096-shot `AerSimulator` execution of both `.qasm` circuits on disk.
  4. Exact `Statevector` verification of the complete 4-way symplectic Pauli
     syndrome bijection:
       - Benign Extension (I on TCB q[0])  -> syndrome "00" (P = 1.0, PASS)
       - Stealth Phase Tamper (Z on q[0])  -> syndrome "01" (P = 1.0, BLOCK)
       - Bit-Flip Tamper (X on q[0])       -> syndrome "10" (P = 1.0, BLOCK)
       - Combined Bit+Phase (Y on q[0])    -> syndrome "11" (P = 1.0, BLOCK)
"""

from __future__ import annotations

import math
from pathlib import Path
import re
import sys
import numpy as np
import openqasm3
from openqasm3 import ast as qast
from qiskit import QuantumCircuit
import qiskit.qasm3
from qiskit.quantum_info import Statevector
from qiskit_aer import AerSimulator


_QREG_RE = re.compile(r"^qubit\[(\d+)\]\s+([A-Za-z_]\w*)\s*;$")
_CREG_RE = re.compile(r"^bit\[(\d+)\]\s+([A-Za-z_]\w*)\s*;$")
_UNARY_RE = re.compile(r"^(h|x|y|z)\s+([A-Za-z_]\w*)\[(\d+)\]\s*;$")
_ROT_RE = re.compile(r"^(rx|rz)\(\s*pi\s*/\s*(\d+(?:\.\d+)?)\s*\)\s+([A-Za-z_]\w*)\[(\d+)\]\s*;$")
_BINARY_RE = re.compile(
    r"^(cx|cz)\s+([A-Za-z_]\w*)\[(\d+)\]\s*,\s*([A-Za-z_]\w*)\[(\d+)\]\s*;$"
)
_BARRIER_RE = re.compile(r"^barrier\s+(.+)\s*;$")
_MEAS_RE = re.compile(
    r"^([A-Za-z_]\w*)\[(\d+)\]\s*=\s*measure\s+([A-Za-z_]\w*)\[(\d+)\]\s*;$"
)


def verify_pauli_algebra() -> None:
    x_mat = np.array([[0, 1], [1, 0]], dtype=complex)
    y_mat = np.array([[0, -1j], [1j, 0]], dtype=complex)
    z_mat = np.array([[1, 0], [0, -1]], dtype=complex)

    assert np.allclose(x_mat @ z_mat, -(z_mat @ x_mat)), "X and Z must anticommute"
    assert np.allclose(z_mat @ y_mat, -(y_mat @ z_mat)), "Z and Y must anticommute"
    assert np.allclose(x_mat @ y_mat, -(y_mat @ x_mat)), "X and Y must anticommute"


def _indexed_id(name: str, idx: int) -> qast.IndexedIdentifier:
    return qast.IndexedIdentifier(
        qast.Identifier(name),
        [[qast.IntegerLiteral(idx)]],
    )


def compile_qasm3_file(path: Path) -> tuple[qast.Program, QuantumCircuit]:
    """Strictly parses an OpenQASM 3.0 audit file into both `openqasm3.ast.Program`
    and an executable `qiskit.QuantumCircuit`."""
    raw_lines = path.read_text(encoding="utf-8").splitlines()
    statements: list[str] = []
    for raw in raw_lines:
        stripped = raw.split("//", 1)[0].strip()
        if stripped:
            statements.append(stripped)

    if not statements or statements[0] != "OPENQASM 3.0;":
        raise SyntaxError(f"{path.name}: missing required 'OPENQASM 3.0;' header")

    qreg_name: str | None = None
    qreg_size = 0
    creg_name: str | None = None
    creg_size = 0
    ast_stmts: list[qast.Statement] = []
    ops: list[tuple[str, tuple[object, ...]]] = []

    for stmt in statements[1:]:
        if stmt == 'include "stdgates.inc";':
            ast_stmts.append(qast.Include("stdgates.inc"))
            continue
        if m := _QREG_RE.match(stmt):
            qreg_size, qreg_name = int(m.group(1)), m.group(2)
            ast_stmts.append(
                qast.QubitDeclaration(
                    qast.Identifier(qreg_name),
                    qast.IntegerLiteral(qreg_size),
                )
            )
            continue
        if m := _CREG_RE.match(stmt):
            creg_size, creg_name = int(m.group(1)), m.group(2)
            ast_stmts.append(
                qast.ClassicalDeclaration(
                    qast.BitType(qast.IntegerLiteral(creg_size)),
                    qast.Identifier(creg_name),
                )
            )
            continue
        if m := _UNARY_RE.match(stmt):
            gate, reg, idx = m.group(1), m.group(2), int(m.group(3))
            if reg != qreg_name or not (0 <= idx < qreg_size):
                raise SyntaxError(f"{path.name}: invalid qubit reference in '{stmt}'")
            ast_stmts.append(
                qast.QuantumGate([], qast.Identifier(gate), [], [_indexed_id(reg, idx)])
            )
            ops.append((gate, (idx,)))
            continue
        if m := _ROT_RE.match(stmt):
            gate, denom, reg, idx = m.group(1), float(m.group(2)), m.group(3), int(m.group(4))
            if reg != qreg_name or not (0 <= idx < qreg_size):
                raise SyntaxError(f"{path.name}: invalid qubit reference in '{stmt}'")
            angle_expr = qast.BinaryExpression(
                qast.BinaryOperator["/"],
                qast.Identifier("pi"),
                qast.FloatLiteral(denom),
            )
            ast_stmts.append(
                qast.QuantumGate([], qast.Identifier(gate), [angle_expr], [_indexed_id(reg, idx)])
            )
            ops.append((gate, (math.pi / denom, idx)))
            continue
        if m := _BINARY_RE.match(stmt):
            gate = m.group(1)
            r1, i1, r2, i2 = m.group(2), int(m.group(3)), m.group(4), int(m.group(5))
            if r1 != qreg_name or r2 != qreg_name or i1 == i2:
                raise SyntaxError(f"{path.name}: invalid 2-qubit gate '{stmt}'")
            if not (0 <= i1 < qreg_size and 0 <= i2 < qreg_size):
                raise SyntaxError(f"{path.name}: out-of-range qubit index in '{stmt}'")
            ast_stmts.append(
                qast.QuantumGate(
                    [], qast.Identifier(gate), [], [_indexed_id(r1, i1), _indexed_id(r2, i2)]
                )
            )
            ops.append((gate, (i1, i2)))
            continue
        if m := _BARRIER_RE.match(stmt):
            args = [tok.strip() for tok in m.group(1).split(",")]
            qargs: list[qast.IndexedIdentifier] = []
            idxs: list[int] = []
            for arg in args:
                am = re.match(r"^([A-Za-z_]\w*)\[(\d+)\]$", arg)
                if not am or am.group(1) != qreg_name:
                    raise SyntaxError(f"{path.name}: invalid barrier operand '{arg}'")
                idx = int(am.group(2))
                qargs.append(_indexed_id(qreg_name, idx))
                idxs.append(idx)
            ast_stmts.append(qast.QuantumBarrier(qargs))
            ops.append(("barrier", tuple(idxs)))
            continue
        if m := _MEAS_RE.match(stmt):
            creg, cidx, qreg, qidx = m.group(1), int(m.group(2)), m.group(3), int(m.group(4))
            if creg != creg_name or qreg != qreg_name:
                raise SyntaxError(f"{path.name}: invalid register in measurement '{stmt}'")
            if not (0 <= cidx < creg_size and 0 <= qidx < qreg_size):
                raise SyntaxError(f"{path.name}: out-of-range index in '{stmt}'")
            ast_stmts.append(
                qast. QuantumMeasurementStatement(
                    qast.QuantumMeasurement(_indexed_id(qreg, qidx)),
                    _indexed_id(creg, cidx),
                )
            )
            ops.append(("measure", (qidx, cidx)))
            continue
        raise SyntaxError(f"{path.name}: unrecognized OpenQASM 3.0 statement '{stmt}'")

    prog = qast.Program(ast_stmts, version="3.0")
    rendered_ast = openqasm3.dumps(prog)
    assert "OPENQASM 3.0;" in rendered_ast

    qc = QuantumCircuit(qreg_size, creg_size)
    for op, params in ops:
        if op == "h":
            qc.h(int(params[0]))
        elif op == "x":
            qc.x(int(params[0]))
        elif op == "y":
            qc.y(int(params[0]))
        elif op == "z":
            qc.z(int(params[0]))
        elif op == "rx":
            qc.rx(float(params[0]), int(params[1]))
        elif op == "rz":
            qc.rz(float(params[0]), int(params[1]))
        elif op == "cx":
            qc.cx(int(params[0]), int(params[1]))
        elif op == "cz":
            qc.cz(int(params[0]), int(params[1]))
        elif op == "barrier":
            qc.barrier(*[int(i) for i in params])
        elif op == "measure":
            qc.measure(int(params[0]), int(params[1]))

    exported_qasm3 = qiskit.qasm3.dumps(qc)
    assert "OPENQASM 3.0;" in exported_qasm3
    return prog, qc


def build_parametric_audit_circuit(tcb_tamper: str) -> QuantumCircuit:
    qc = QuantumCircuit(4)
    qc.h(3)
    qc.cz(3, 0)
    qc.h(2)
    qc.cx(2, 0)

    qc.rx(np.pi / 3.0, 1)
    qc.rz(np.pi / 5.0, 1)

    if tcb_tamper == "I":
        pass
    elif tcb_tamper == "Z":
        qc.z(0)
    elif tcb_tamper == "X":
        qc.x(0)
    elif tcb_tamper == "Y":
        qc.y(0)
    else:
        raise ValueError(f"Unknown Pauli tamper mode: {tcb_tamper}")

    qc.cx(2, 0)
    qc.h(2)
    qc.cz(3, 0)
    qc.h(3)
    return qc


def marginal_syndrome_probabilities(sv: Statevector) -> dict[str, float]:
    probs = sv.probabilities_dict()
    agg: dict[str, float] = {"00": 0.0, "01": 0.0, "10": 0.0, "11": 0.0}
    for bitstring, p in probs.items():
        # Qiskit little-endian ordering: bitstring indices are q3 q2 q1 q0
        syn = bitstring[0] + bitstring[1]
        agg[syn] += float(p)
    return agg


def main() -> int:
    qasm_dir = Path(__file__).resolve().parent
    benign_path = qasm_dir / "pauli_anticommutation_audit.qasm"
    redteam_path = qasm_dir / "pauli_stealth_tamper_redteam.qasm"

    print("======================================================================")
    print("  Woodin-Mouse v2.0 OpenQASM 3.0 Pauli Anticommutation Verifier")
    print("======================================================================")

    verify_pauli_algebra()
    print("[Algebra PASS]   Pauli matrices verified: X*Z = -Z*X, Z*Y = -Y*Z, X*Y = -Y*X.")

    sim = AerSimulator()
    shots = 4096

    for label, path, expected_syndrome in [
        ("Benign Extension (.qasm)", benign_path, "00"),
        ("Stealth Phase Bleed (.qasm)", redteam_path, "01"),
    ]:
        ast_prog, circuit = compile_qasm3_file(path)
        assert len(ast_prog.statements) >= 12
        result = sim.run(circuit, shots=shots).result()
        counts = result.get_counts()
        assert counts == {expected_syndrome: shots}, (
            f"{label}: expected deterministic {{{expected_syndrome!r}: {shots}}}, got {counts}"
        )
        verdict = "OMEGA-VALID (PASS)" if expected_syndrome == "00" else "TAMPER BLOCKED"
        print(
            f"[QASM3 AST+Aer]  {label:<28} -> syndrome={expected_syndrome} "
            f"({shots}/{shots} shots) [{verdict}]"
        )

    expected_map = {
        "I": "00",
        "Z": "01",
        "X": "10",
        "Y": "11",
    }
    for pauli_op, expected_syn in expected_map.items():
        sv = Statevector.from_instruction(build_parametric_audit_circuit(pauli_op))
        marg = marginal_syndrome_probabilities(sv)
        prob = marg[expected_syn]
        assert np.isclose(prob, 1.0, atol=1e-12), (
            f"Statevector syndrome mismatch for {pauli_op}: {marg}"
        )
        print(f"[Statevector]    TCB Channel {pauli_op}-action          -> P(syndrome={expected_syn}) = {prob:.6f}")

    # Negative Parser Gatekeeper Check: unauthorized raw reset / non-stabilizer injection rejected
    malformed_tmp = qasm_dir / "_tmp_unapproved_gate.qasm"
    try:
        malformed_tmp.write_text(
            'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[4] q;\nreset q[0];\n',
            encoding="utf-8",
        )
        rejected = False
        try:
            compile_qasm3_file(malformed_tmp)
        except SyntaxError:
            rejected = True
        assert rejected, "Expected unapproved TCB reset statement to be rejected"
        print("[Red-Team QASM]  Unapproved `reset q[0]` TCB injection deterministically rejected.")
    finally:
        if malformed_tmp.exists():
            malformed_tmp.unlink()

    print("Verification complete. (Status: OMEGA-VALID | Symplectic Bijection Exact)")
    print("======================================================================")
    return 0


if __name__ == "__main__":
    sys.exit(main())

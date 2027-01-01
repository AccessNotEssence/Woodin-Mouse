OPENQASM 3.0;
include "stdgates.inc";

// =============================================================================
// pauli_anticommutation_audit.qasm
// Woodin-Mouse v2.0 Quantum Tamper-Audit Gatekeeper (Benign Extension Channel)
//
// Exploits nested Pauli anticommutation (X * Z = -Z * X):
//   q[0] : Protected TCB sub-critical anchor qubit
//   q[1] : Upper Extension workspace qubit (decoupled from q[0], beta = 0)
//   q[2] : Inner Pauli-X conjugator ancilla (detects Z / Y phase tampering)
//   q[3] : Outer Pauli-Z conjugator ancilla (detects X / Y bit tampering)
//
// Symmetric commutator sandwich:
//   U_audit = (H_3 * CZ_{3,0}) * (H_2 * CX_{2,0}) * E_ext * (CX_{2,0} * H_2) * (CZ_{3,0} * H_3)
// When E_ext acts exclusively on upper extension q[1], constructive self-inverse
// cancellation yields deterministic zero syndrome (syndrome == "00", P = 1.0).
// =============================================================================

qubit[4] q;
bit[2] syndrome;

// 1. Arm outer Pauli-Z trap (q[3]) and inner Pauli-X trap (q[2]) around TCB q[0]
h q[3];
cz q[3], q[0];

h q[2];
cx q[2], q[0];

barrier q[0], q[1], q[2], q[3];

// 2. Benign upper-layer extension workload isolated strictly to q[1] (beta = 0)
rx(pi / 3) q[1];
rz(pi / 5) q[1];

barrier q[0], q[1], q[2], q[3];

// 3. Uncompute inner and outer traps to interfere anticommuting phases
cx q[2], q[0];
h q[2];

cz q[3], q[0];
h q[3];

// 4. Read out 2-bit symplectic obstruction syndrome (00 => Omega-VALID)
syndrome[0] = measure q[2];
syndrome[1] = measure q[3];

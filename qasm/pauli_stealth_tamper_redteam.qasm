OPENQASM 3.0;
include "stdgates.inc";

// =============================================================================
// pauli_stealth_tamper_redteam.qasm
// Woodin-Mouse v2.0 Red-Team Exploit: Covert Cross-Stratum Phase Bleed
//
// Models a stealth attack analogous to `e in ker(f_Ext)` with `beta != 0`:
//   - Attacker excites upper extension q[1] -> |1>, injects a covert `cz q[1], q[0]`
//     phase kick into TCB q[0], and uncomputes q[1] -> |0> to erase surface
//     evidence on q[1] while leaving q[0]'s computational Z-basis population
//     unchanged (Z|0> = |0>).
//   - Because X * Z = -Z * X, the inner CX(2,0) trap flips ancilla q[2] from
//     |+> to |->, mapping deterministically after H to syndrome = "01" != "00".
// =============================================================================

qubit[4] q;
bit[2] syndrome;

// 1. Arm outer Pauli-Z trap (q[3]) and inner Pauli-X trap (q[2])
h q[3];
cz q[3], q[0];

h q[2];
cx q[2], q[0];

barrier q[0], q[1], q[2], q[3];

// 2. Red-Team stealth phase-bleed payload across q[1] -> q[0]
x q[1];
cz q[1], q[0];
x q[1];

barrier q[0], q[1], q[2], q[3];

// 3. Uncompute traps: anticommutation X_0 * Z_0 * X_0 = -Z_0 flips q[2] -> |1>
cx q[2], q[0];
h q[2];

cz q[3], q[0];
h q[3];

// 4. Deterministic non-zero syndrome readout (01 => TAMPER INTERCEPTED)
syndrome[0] = measure q[2];
syndrome[1] = measure q[3];

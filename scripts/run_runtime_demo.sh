#!/usr/bin/env bash
# ==============================================================================
# Woodin-Mouse: 2LTT Self-Referential Safety Micro-Kernel Telemetry Runner
# Executes the compiled Lean 4 strict-layer binary (`woodin-mouse-demo`).
# ==============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

cd "${REPO_ROOT}/lean"
lake exe woodin-mouse-demo

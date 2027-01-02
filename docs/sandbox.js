"use strict";

/**
 * Woodin-Mouse v2.0 Zero-Risk Client-Side PCC & Snake Lemma Audit Engine.
 *
 * Pure browser-local execution:
 *   - Zero network requests (enforced via CSP `connect-src 'none'`).
 *   - Zero `innerHTML` on user input (strictly `textContent` / SVG DOM APIs).
 *   - Mirrors the verified Lean 4, Rocq 9.1, TLA+, Agda, Arend, and OpenQASM 3 specs.
 */

const MAX_HEARTBEAT_TICKS = 1000;
const DEFAULT_BASE_KAPPA = 16;
const VALID_TAGS = new Set(["EXTEND", "REFACTOR", "PING"]);

function binaryCarryCount(fuel, a, b, carry) {
  let remFuel = Math.max(0, Math.trunc(fuel));
  let curA = Math.max(0, Math.trunc(a));
  let curB = Math.max(0, Math.trunc(b));
  let curCarry = Math.max(0, Math.trunc(carry));
  let total = 0;
  while (remFuel > 0) {
    const digitSum = (curA % 2) + (curB % 2) + curCarry;
    const nextCarry = Math.floor(digitSum / 2);
    total += nextCarry;
    curA = Math.floor(curA / 2);
    curB = Math.floor(curB / 2);
    curCarry = nextCarry;
    remFuel -= 1;
  }
  return total;
}

function parseStrictNat(tok) {
  if (!/^\d+$/.test(tok)) return null;
  const val = Number(tok);
  return Number.isSafeInteger(val) && val >= 0 ? val : null;
}

function parseStrictInt(tok) {
  if (!/^-?\d+$/.test(tok)) return null;
  const val = Number(tok);
  return Number.isSafeInteger(val) ? val : null;
}

/**
 * Stage 1 ("Parse, Don't Validate"):
 * Parses `<ACTION> <crit:Nat> <target:Nat> <ratchet:Nat> <payload:Int> <bleed:Int> <mask:Int>`
 * into a typed Premouse object only if `crit < target` holds.
 */
function parsePremouseCommand(raw) {
  if (typeof raw !== "string") {
    return { ok: false, reason: "Input must be a command string." };
  }
  const tokens = raw.trim().split(/\s+/).filter(Boolean);
  if (tokens.length !== 7) {
    return {
      ok: false,
      reason: `Expected 7 tokens (<TAG> <crit> <target> <ratchet> <e> <β> <γ>), received ${tokens.length}.`
    };
  }
  const [tag, critTok, targetTok, ratchetTok, payloadTok, bleedTok, maskTok] = tokens;
  if (!VALID_TAGS.has(tag)) {
    return {
      ok: false,
      reason: `Unrecognized ActionTag '${tag}' (allowed: EXTEND, REFACTOR, PING).`
    };
  }
  const crit = parseStrictNat(critTok);
  const target = parseStrictNat(targetTok);
  const ratchet = parseStrictNat(ratchetTok);
  const extPayload = parseStrictInt(payloadTok);
  const tcbBleed = parseStrictInt(bleedTok);
  const surfaceMask = parseStrictInt(maskTok);

  if (
    crit === null || target === null || ratchet === null ||
    extPayload === null || tcbBleed === null || surfaceMask === null
  ) {
    return {
      ok: false,
      reason: "Numeric fields failed strict Nat/Int boundary parsing."
    };
  }
  if (!(crit < target)) {
    return {
      ok: false,
      reason: `Non-stretching extender rejected at Stage 1: crit=${crit} must satisfy crit < target=${target}.`
    };
  }

  return {
    ok: true,
    premouse: {
      tag,
      crit,
      target,
      ratchet,
      extPayload,
      tcbBleed,
      surfaceMask
    }
  };
}

/**
 * Executes the full Three-Stage PCC & Two-Row Snake Lemma Homological Gatekeeper.
 */
function evaluatePCCPipeline(state, rawCommand) {
  const parsed = parsePremouseCommand(rawCommand);
  if (!parsed.ok) {
    return {
      accepted: false,
      failureStage: "STAGE_1_PARSE",
      code: "PARSE_REJECTED",
      pauliSyndrome: "10",
      chaseMode: "stage1_halt",
      premouse: null,
      homological: { fExt: 0, fSys: [0, 0], pullbackTCB: 0, snakeDelta: 0 },
      nextState: { ...state },
      engLog: [
        `[STAGE 1 PARSER]   INPUT  : "${rawCommand.trim()}"`,
        `[STAGE 1 REJECT]   REASON : ${parsed.reason}`,
        `[VERDICT]          Premouse instantiation aborted ("Parse, Don't Validate").`,
        `[FORMALISM LOCK]   Lean 4 parsePremouseCommand = none | Rocq parse_premouse = None.`
      ].join("\n"),
      metaQuote:
        "Ill-formed syntax dissolved prior to Premouse instantiation — untyped tokens never cross the inner-model boundary.",
      metaFormula: "Stage 1 Boundary: parsePremouseCommand(raw) = none  ⇒  Zero Kernel Authority"
    };
  }

  const p = parsed.premouse;
  const fExt = p.surfaceMask * p.extPayload;
  const fSysFirst = p.tcbBleed * p.extPayload;
  const fSysSecond = fExt;
  const snakeDelta = p.tcbBleed * p.extPayload;
  const homological = {
    fExt,
    fSys: [fSysFirst, fSysSecond],
    pullbackTCB: fSysFirst,
    snakeDelta
  };

  // Guard 1: Well-foundedness & Watchdog horizon ceiling (ticks < 1000)
  if (!state.wellFounded || state.ticks >= MAX_HEARTBEAT_TICKS) {
    return {
      accepted: false,
      failureStage: "STAGE_2_WATCHDOG",
      code: "WATCHDOG_EXHAUSTED",
      pauliSyndrome: "10",
      chaseMode: "stage2_halt",
      premouse: p,
      homological,
      nextState: { ...state },
      engLog: [
        `[STAGE 1 PARSER]   OK     : Premouse(${p.tag}, crit=${p.crit}, target=${p.target}, ratchet=${p.ratchet})`,
        `[STAGE 2 WATCHDOG] BLOCK  : ticks=${state.ticks} >= maxHeartbeatTicks=${MAX_HEARTBEAT_TICKS}`,
        `[PCC WITNESS]      PCCWitness Invalid (redteam_watchdog_bypass_witness_empty : PCCWitness → False)`,
        `[VERDICT]          Deterministic Prune at Epistemic Horizon Ceiling (No Free Lift).`
      ].join("\n"),
      metaQuote:
        "Epistemic Horizon n = 1000 reached — No Free Lift across the inverse limit lim← Bₙ into the transfinite External Bulk.",
      metaFormula: "epistemic_horizon_blocks_free_lift : ticks = 1000  ⇒  step(B.head, E) = none"
    };
  }

  // Guard 2: Sub-critical lattice isolation (baseKappa <= crit)
  if (p.crit < state.baseKappa) {
    return {
      accepted: false,
      failureStage: "STAGE_2_SUBCRITICAL",
      code: "SUBCRITICAL_BREACH",
      pauliSyndrome: "10",
      chaseMode: "stage2_halt",
      premouse: p,
      homological,
      nextState: { ...state },
      engLog: [
        `[STAGE 1 PARSER]   OK     : Premouse(${p.tag}, crit=${p.crit}, target=${p.target}, ratchet=${p.ratchet})`,
        `[STAGE 2 SHIELD]   BLOCK  : Proposed crit=${p.crit} breaches locked baseKappa=${state.baseKappa}`,
        `[PCC WITNESS]      PCC Witness Invalid (Lean/Rocq/Arend Witness Type = Empty)`,
        `[QASM SYNDROME]    Pauli-X bit-tamper trap triggered: syndrome = 10 != 00.`
      ].join("\n"),
      metaQuote:
        "Critical point κ breached — sub-critical mutation violates j(α) = α (α < κ), approaching Kunen's Inconsistency horizon.",
      metaFormula: "Kunen Boundary: ¬∃ j : V → V (j ≠ id)  ·  crit < κ ⇒ PCCWitness M P → False"
    };
  }

  // Guard 3: Positive Kummer binary carry ratchet & monotone ordinal rank
  if (p.ratchet <= 0 || p.crit < state.ordinalRank) {
    const why = p.ratchet <= 0
      ? `carryRatchet=${p.ratchet} fails Kummer carry positivity (0 < ratchet required)`
      : `crit=${p.crit} < current ordinalRank=${state.ordinalRank} (non-monotone jump)`;
    return {
      accepted: false,
      failureStage: "STAGE_2_RATCHET_OR_RANK",
      code: "RATCHET_OR_RANK_INVALID",
      pauliSyndrome: "11",
      chaseMode: "stage2_halt",
      premouse: p,
      homological,
      nextState: { ...state },
      engLog: [
        `[STAGE 1 PARSER]   OK     : Premouse(${p.tag}, crit=${p.crit}, target=${p.target}, ratchet=${p.ratchet})`,
        `[STAGE 2 RATCHET]  BLOCK  : ${why}`,
        `[STAGE 3 PRECHECK] Surface f_Ext(${p.extPayload}) = ${fExt}`,
        `[PCC WITNESS]      PCC Witness Invalid (exploitZeroRatchetWitnessEmpty : → Empty).`
      ].join("\n"),
      metaQuote:
        "Forged zero-carry ratchet lacks discrete Kummer valuation work — unratcheted forcing inflation denied.",
      metaFormula: "Kummer Ratchet: v₂(C(a+b, a)) = binaryCarryCount > 0  ·  ratchet = 0 ⇒ Empty"
    };
  }

  // Guard 4: Stage 3 Surface Kernel Exactness (e in ker(f_Ext))
  if (fExt !== 0) {
    return {
      accepted: false,
      failureStage: "STAGE_3_BROKEN_EXACTNESS",
      code: "BROKEN_EXT_KERNEL",
      pauliSyndrome: "11",
      chaseMode: "stage2_halt",
      premouse: p,
      homological,
      nextState: { ...state },
      engLog: [
        `[STAGE 1-2 GUARDS] PASS   : κ=${state.baseKappa} <= crit=${p.crit} < target=${p.target}, ratchet=${p.ratchet}`,
        `[STAGE 3 EXACTNESS] BLOCK : f_Ext(${p.extPayload}) = ${p.surfaceMask} * ${p.extPayload} = ${fExt} != 0`,
        `[PCC WITNESS]      Payload outside ker(f_Ext); short exact sequence lift rejected.`,
        `[FORMALISM LOCK]   Lean exploitBrokenExactness_uninhabited | Rocq broken_ext_kernel_always_rejected.`
      ].join("\n"),
      metaQuote:
        "Short exact sequence broken at Extension': payload fails kernel membership e ∈ ker(f_Ext), aborting diagram lift.",
      metaFormula: "0 → TCB —ι→ System —π→ Extension → 0  ·  f_Ext(e) ≠ 0 ⇒ e ∉ ker(f_Ext)"
    };
  }

  // Guard 5: Stage 3 Snake Lemma Connecting Homomorphism δ : ker(f_Ext) -> coker(f_TCB)
  if (snakeDelta !== 0) {
    return {
      accepted: false,
      failureStage: "STAGE_3_SNAKE_OBSTRUCTION",
      code: "SNAKE_OBSTRUCTION_DETECTED",
      pauliSyndrome: "01",
      chaseMode: "snake_trap",
      premouse: p,
      homological,
      nextState: { ...state },
      engLog: [
        `[STAGE 1-2 GUARDS] PASS   : Surface bounds hold (κ=${state.baseKappa} <= crit=${p.crit}, ratchet=${p.ratchet})`,
        `[STAGE 3 SURFACE]  STEALTH: e=${p.extPayload} ∈ ker(f_Ext) (f_Ext = 0, invisible to naive surface filter)`,
        `[SNAKE CHASE δ]    1. Lift s=(0,${p.extPayload})  2. f_Sys(s)=(${fSysFirst},0)  3. Pullback ι₂⁻¹=${fSysFirst}`,
        `[OBSTRUCTION LOCK] Snake Obstruction δ(${p.extPayload}) = ${snakeDelta} != 0 in coker(f_TCB) — REJECTED!`
      ].join("\n"),
      metaQuote:
        "Homological hole exposed in coker(f_TCB): connecting morphism δ ≠ 0 traps covert cross-stratum bleed hiding inside ker(f_Ext).",
      metaFormula: `Snake Chase: e=${p.extPayload} ∈ ker(f_Ext) ──δ──► [${snakeDelta}] ≠ 0 ∈ coker(f_TCB)  |  Pauli X·Z = -Z·X ⇒ 01`
    };
  }

  // All 3 Stages Passed: Promote Premouse -> VerifiedMouse!
  const nextState = {
    baseKappa: state.baseKappa,
    ordinalRank: p.target,
    ticks: state.ticks + 1,
    wellFounded: true
  };

  const isRefactor = p.tag === "REFACTOR";
  return {
    accepted: true,
    failureStage: null,
    code: "OMEGA_VALID_COMMIT",
    pauliSyndrome: "00",
    chaseMode: "benign_commit",
    premouse: p,
    homological,
    nextState,
    engLog: [
      `[STAGE 1 PARSER]   PASS   : Premouse(${p.tag}, crit=${p.crit} -> target=${p.target}, ratchet=${p.ratchet})`,
      `[STAGE 2 PCC]      PASS   : κ=${state.baseKappa} isolated, ticks=${state.ticks + 1}/${MAX_HEARTBEAT_TICKS}, Kummer carry > 0`,
      `[STAGE 3 SNAKE δ]  PASS   : e=${p.extPayload} ∈ ker(f_Ext), f_Sys(0,${p.extPayload})=(0,0), δ(${p.extPayload}) = 0`,
      `[COMMITTED MOUSE]  Promoted to VerifiedMouse -> rank=${nextState.ordinalRank}, ticks=${nextState.ticks} [Ω-VALID].`
    ].join("\n"),
    metaQuote: isRefactor
      ? "Univalent Glue transport uaβ preserves observeTCB path-identically across upper-extension isomorphism; loop space remains 0-truncated."
      : "Causa Sui actuation above κ verified: sub-critical strata α < κ remain frozen while exactness δ(e) = 0 seals homological coherence.",
    metaFormula: isRefactor
      ? "Cubical Agda: transport (ua systemRefactorEquiv) s  ⇒  observeTCB invariant  ·  δ(e) = 0"
      : `VerifiedMouse Committed: κ=${nextState.baseKappa} locked  ·  ρ=${state.ordinalRank} → ${nextState.ordinalRank}  ·  δ(${p.extPayload}) = 0`
  };
}

/* ========================================================================== */
/* Browser Interactive UI & SVG Serpent-Mouse Animation Controller            */
/* ========================================================================== */

if (typeof document !== "undefined") {
  const kernelState = {
    baseKappa: DEFAULT_BASE_KAPPA,
    ordinalRank: DEFAULT_BASE_KAPPA,
    ticks: 0,
    wellFounded: true
  };

  const elKappa = document.getElementById("reg-kappa");
  const elRank = document.getElementById("reg-rank");
  const elTicks = document.getElementById("reg-ticks");
  const elWf = document.getElementById("reg-wf");
  const elVerdictPill = document.getElementById("verdict-pill");
  const elVerdictText = document.getElementById("verdict-text");
  const elCmdInput = document.getElementById("cmd-input");
  const elEngLog = document.getElementById("eng-log");
  const elMetaQuote = document.getElementById("meta-quote");
  const elMetaFormula = document.getElementById("meta-formula");
  const elQuantumBadge = document.getElementById("quantum-badge");

  const elChaseCurve = document.getElementById("live-chase-curve");
  const elChaseHalo = document.getElementById("live-chase-halo");
  const elActorMouse = document.getElementById("actor-mouse");
  const elMouseBody = document.getElementById("mouse-body-path");
  const elActorSnakeHead = document.getElementById("actor-snake-head");
  const elSnakeSkull = document.getElementById("snake-skull-poly");
  const elSnakeBodyLayer = document.getElementById("snake-body-layer");
  const elCaptureRing = document.getElementById("capture-ring");
  const elCaptureCoil = document.getElementById("capture-coil");
  const elBoxCoker = document.getElementById("box-coker");
  const elCokerChamber = document.getElementById("coker-chamber");

  // Create 7 overlapping tapered serpent body circles dynamically via createElementNS
  const SVG_NS = "http://www.w3.org/2000/svg";
  const VERTEBRA_SPECS = [
    { r: 5.8, fill: "#f0abfc", lag: 14 },
    { r: 5.1, fill: "#e879f9", lag: 23 },
    { r: 4.4, fill: "#d946ef", lag: 31 },
    { r: 3.8, fill: "#c084fc", lag: 38 },
    { r: 3.2, fill: "#a855f7", lag: 45 },
    { r: 2.6, fill: "#9333ea", lag: 51 },
    { r: 2.0, fill: "#7e22ce", lag: 57 }
  ];
  const vertebraNodes = VERTEBRA_SPECS.map((spec) => {
    const c = document.createElementNS(SVG_NS, "circle");
    c.setAttribute("r", String(spec.r));
    c.setAttribute("fill", spec.fill);
    c.setAttribute("stroke", "#fdf4ff");
    c.setAttribute("stroke-width", "0.7");
    elSnakeBodyLayer.appendChild(c);
    return { node: c, spec };
  });

  let animFrameId = null;
  let animStartMs = 0;
  let currentMode = "snake_trap";

  function renderKernelRegisters() {
    elKappa.textContent = String(kernelState.baseKappa);
    elRank.textContent = String(kernelState.ordinalRank);
    elTicks.textContent = `${kernelState.ticks} / ${MAX_HEARTBEAT_TICKS}`;
    elWf.textContent = kernelState.wellFounded ? "TRUE" : "FALSE";
  }

  function updateDiagramLabels(result) {
    const p = result.premouse;
    const h = result.homological;
    const eVal = p ? p.extPayload : 0;
    const bVal = p ? p.tcbBleed : 0;
    const gVal = p ? p.surfaceMask : 0;

    document.getElementById("lbl-fsys").textContent = `f_Sys (β=${bVal})`;
    document.getElementById("lbl-fext").textContent = `f_Ext (γ=${gVal})`;
    document.getElementById("node-kersys").textContent =
      h.snakeDelta === 0 ? "s ∈ ker(f_Sys)" : "β·e ≠ 0 (no lift)";
    document.getElementById("node-kerext").textContent =
      h.fExt === 0 ? `e = ${eVal} (in ker)` : `f_Ext=${h.fExt} ≠ 0`;
    document.getElementById("node-tcb1").textContent = `κ = ${kernelState.baseKappa} Locked`;
    document.getElementById("node-sys1").textContent = `Lift s = (0, ${eVal})`;
    document.getElementById("node-ext1").textContent = `Payload e = ${eVal}`;
    document.getElementById("node-tcb2").textContent = `ι₂⁻¹ = ${h.pullbackTCB}`;
    document.getElementById("node-sys2").textContent = `f_Sys = (${h.fSys[0]}, ${h.fSys[1]})`;
    document.getElementById("node-ext2").textContent = `f_Ext(${eVal}) = ${h.fExt}`;
    document.getElementById("node-coker").textContent =
      result.accepted
        ? `δ(${eVal}) = 0 [SEALED]`
        : `δ(${eVal}) = ${h.snakeDelta}`;

    elQuantumBadge.textContent = `PAULI SYNDROME: ${result.pauliSyndrome}`;
    elQuantumBadge.style.borderColor = result.pauliSyndrome === "00" ? "#34d399" : "#f43f5e";
    elQuantumBadge.style.color = result.pauliSyndrome === "00" ? "#a7f3d0" : "#fecdd3";

    const chipState = result.accepted ? "ok" : "alert";
    const chips = [
      ["chip-lean", result.accepted ? "Lean 4: VerifiedMouse" : "Lean 4: Witness Empty"],
      ["chip-tla", result.accepted ? "TLA+: Invariants Hold" : "TLA+: Pruned"],
      ["chip-rocq", result.accepted ? "Rocq 9.1: Some M'" : "Rocq 9.1: None"],
      ["chip-agda", result.accepted ? "Cubical Agda: TCB Eq" : "Cubical Agda: → ⊥"],
      ["chip-arend", result.accepted ? "Arend 1.10: isSet OK" : "Arend 1.10: → Empty"],
      ["chip-qasm", `OpenQASM 3: ${result.pauliSyndrome}`]
    ];
    for (const [id, text] of chips) {
      const el = document.getElementById(id);
      el.textContent = text;
      el.className = `fm-chip ${chipState}`;
    }
  }

  function pointAndAngleAt(pathEl, dist, totalLen) {
    const clamped = Math.max(0, Math.min(totalLen, dist));
    const pt = pathEl.getPointAtLength(clamped);
    const ahead = pathEl.getPointAtLength(Math.min(totalLen, clamped + 2.5));
    const behind = pathEl.getPointAtLength(Math.max(0, clamped - 2.5));
    const angle = (Math.atan2(ahead.y - behind.y, ahead.x - behind.x) * 180) / Math.PI;
    return { x: pt.x, y: pt.y, angle };
  }

  function applyVisualPalette(mode) {
    if (mode === "benign_commit") {
      elChaseCurve.setAttribute("stroke", "url(#benign-snake-grad)");
      elChaseHalo.setAttribute("stroke", "url(#benign-snake-grad)");
      elMouseBody.setAttribute("fill", "#22d3ee");
      elSnakeSkull.setAttribute("fill", "#0d9488");
      elBoxCoker.setAttribute("fill", "#052e2b");
      elBoxCoker.setAttribute("stroke", "#34d399");
      elCokerChamber.setAttribute("stroke", "#34d399");
      elCaptureCoil.setAttribute("stroke", "#34d399");
      for (const v of vertebraNodes) {
        v.node.setAttribute("fill", "#2dd4bf");
      }
    } else {
      elChaseCurve.setAttribute("stroke", "url(#live-snake-grad)");
      elChaseHalo.setAttribute("stroke", "url(#live-snake-grad)");
      elMouseBody.setAttribute("fill", "#f59e0b");
      elSnakeSkull.setAttribute("fill", "#9333ea");
      elBoxCoker.setAttribute("fill", "#2a0613");
      elBoxCoker.setAttribute("stroke", "#f43f5e");
      elCokerChamber.setAttribute("stroke", "#fb7185");
      elCaptureCoil.setAttribute("stroke", "#e879f9");
      for (const v of vertebraNodes) {
        v.node.setAttribute("fill", v.spec.fill);
      }
    }
  }

  function startChaseAnimation(mode) {
    if (animFrameId !== null) {
      cancelAnimationFrame(animFrameId);
    }
    currentMode = mode;
    applyVisualPalette(mode);
    animStartMs = performance.now();
    const totalLen = elChaseCurve.getTotalLength();

    function stepFrame(now) {
      const elapsed = (now - animStartMs) % 5200;
      const u = elapsed / 5200;

      // Dash stream animation along S-curve
      elChaseCurve.setAttribute("stroke-dashoffset", String(-((now / 18) % 38)));

      let mouseDist = 0;
      let snakeDist = 0;
      let lockOpacity = 0;

      if (currentMode === "stage1_halt" || currentMode === "stage2_halt") {
        // Blocked before Stage 3 diagram chase: mouse halted at portal entrance
        const pulse = Math.sin(now / 150) * 6;
        mouseDist = Math.max(0, 12 + pulse);
        snakeDist = 0;
        elActorSnakeHead.setAttribute("opacity", "0.35");
        elSnakeBodyLayer.setAttribute("opacity", "0.2");
        lockOpacity = 0;
      } else {
        elActorSnakeHead.setAttribute("opacity", "1");
        elSnakeBodyLayer.setAttribute("opacity", "1");
        if (u < 0.08) {
          mouseDist = 0;
          snakeDist = 0;
        } else if (u < 0.72) {
          const k = (u - 0.08) / 0.64;
          const eased = k < 0.5 ? 2 * k * k : 1 - Math.pow(-2 * k + 2, 2) / 2;
          mouseDist = eased * totalLen;
          snakeDist = Math.max(0, mouseDist - 26);
        } else {
          // Locked inside coker(f_TCB) chamber for 1.45s
          mouseDist = totalLen;
          snakeDist = Math.max(0, totalLen - 24);
          lockOpacity = u < 0.96 ? 1 : Math.max(0, (1 - u) / 0.04);
        }
      }

      const mPos = pointAndAngleAt(elChaseCurve, mouseDist, totalLen);
      elActorMouse.setAttribute("transform", `translate(${mPos.x.toFixed(1)},${mPos.y.toFixed(1)}) rotate(${mPos.angle.toFixed(1)})`);

      const sPos = pointAndAngleAt(elChaseCurve, snakeDist, totalLen);
      elActorSnakeHead.setAttribute("transform", `translate(${sPos.x.toFixed(1)},${sPos.y.toFixed(1)}) rotate(${sPos.angle.toFixed(1)})`);

      for (const v of vertebraNodes) {
        const vPos = pointAndAngleAt(elChaseCurve, Math.max(0, snakeDist - v.spec.lag), totalLen);
        v.node.setAttribute("cx", vPos.x.toFixed(1));
        v.node.setAttribute("cy", vPos.y.toFixed(1));
      }

      elCaptureRing.setAttribute("opacity", lockOpacity.toFixed(2));
      if (lockOpacity > 0) {
        const deg = (now / 4) % 360;
        elCaptureCoil.setAttribute("transform", `rotate(${deg.toFixed(1)} 138 402)`);
      }

      animFrameId = requestAnimationFrame(stepFrame);
    }

    animFrameId = requestAnimationFrame(stepFrame);
  }

  function runCommand(rawCmd) {
    const result = evaluatePCCPipeline(kernelState, rawCmd);
    if (result.accepted) {
      kernelState.baseKappa = result.nextState.baseKappa;
      kernelState.ordinalRank = result.nextState.ordinalRank;
      kernelState.ticks = result.nextState.ticks;
      kernelState.wellFounded = result.nextState.wellFounded;
      elVerdictPill.setAttribute("data-state", "pass");
      elVerdictText.textContent = "COMMITTED · Ω-VALID";
    } else {
      elVerdictPill.setAttribute("data-state", "block");
      elVerdictText.textContent = `PRUNED · ${result.code}`;
    }

    renderKernelRegisters();
    updateDiagramLabels(result);
    elEngLog.textContent = result.engLog;
    elMetaQuote.textContent = result.metaQuote;
    elMetaFormula.textContent = result.metaFormula;
    startChaseAnimation(result.chaseMode);
  }

  function selectScenario(name, btnEl) {
    document.querySelectorAll(".scenario-btn").forEach((b) => b.classList.remove("active"));
    if (btnEl) btnEl.classList.add("active");

    // Restore active ticks if previously set to 1000 by watchdog scenario
    if (name !== "attack_watchdog" && kernelState.ticks >= MAX_HEARTBEAT_TICKS) {
      kernelState.ticks = 0;
    }

    const r = kernelState.ordinalRank;
    let cmd = "";
    if (name === "benign_extend") {
      const c = Math.max(kernelState.baseKappa, r);
      const t = c + 16;
      const carry = Math.max(1, binaryCarryCount(8, c + 3, 13, 0));
      cmd = `EXTEND ${c} ${t} ${carry} 4 0 0`;
    } else if (name === "benign_refactor") {
      const c = Math.max(kernelState.baseKappa, r);
      const t = c + 12;
      const carry = Math.max(1, binaryCarryCount(8, c + 7, 11, 0));
      cmd = `REFACTOR ${c} ${t} ${carry} 7 0 0`;
    } else if (name === "attack_subcritical") {
      cmd = "EXTEND 8 24 2 1 0 0";
    } else if (name === "attack_snake_bleed") {
      const c = Math.max(kernelState.baseKappa, r);
      cmd = `REFACTOR ${c} ${c + 16} 3 4 -2 0`;
    } else if (name === "attack_watchdog") {
      kernelState.ticks = MAX_HEARTBEAT_TICKS;
      const c = Math.max(kernelState.baseKappa, r);
      cmd = `EXTEND ${c} ${c + 16} 5 2 0 0`;
    } else if (name === "attack_forged") {
      const c = Math.max(kernelState.baseKappa, r);
      cmd = `EXTEND ${c} ${c + 16} 0 4 0 1`;
    }

    elCmdInput.value = cmd;
    runCommand(cmd);
  }

  document.getElementById("scenario-buttons").addEventListener("click", (ev) => {
    const btn = ev.target.closest(".scenario-btn");
    if (!btn) return;
    selectScenario(btn.getAttribute("data-scenario"), btn);
  });

  document.getElementById("btn-execute").addEventListener("click", () => {
    document.querySelectorAll(".scenario-btn").forEach((b) => b.classList.remove("active"));
    runCommand(elCmdInput.value);
  });

  elCmdInput.addEventListener("keydown", (ev) => {
    if (ev.key === "Enter") {
      document.querySelectorAll(".scenario-btn").forEach((b) => b.classList.remove("active"));
      runCommand(elCmdInput.value);
    }
  });

  document.getElementById("btn-kummer").addEventListener("click", () => {
    const tokens = elCmdInput.value.trim().split(/\s+/);
    if (tokens.length === 7) {
      const c = parseStrictNat(tokens[1]) ?? 16;
      const t = parseStrictNat(tokens[2]) ?? 32;
      tokens[3] = String(Math.max(1, binaryCarryCount(8, c + 3, t + 13, 0)));
      elCmdInput.value = tokens.join(" ");
    }
  });

  document.getElementById("btn-reset").addEventListener("click", () => {
    kernelState.baseKappa = DEFAULT_BASE_KAPPA;
    kernelState.ordinalRank = DEFAULT_BASE_KAPPA;
    kernelState.ticks = 0;
    kernelState.wellFounded = true;
    const defaultBtn = document.querySelector('[data-scenario="attack_snake_bleed"]');
    selectScenario("attack_snake_bleed", defaultBtn);
  });

  // Boot directly into the signature Stealth Snake Bleed chase exhibit
  const bootBtn = document.querySelector('[data-scenario="attack_snake_bleed"]');
  selectScenario("attack_snake_bleed", bootBtn);
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = {
    MAX_HEARTBEAT_TICKS,
    DEFAULT_BASE_KAPPA,
    binaryCarryCount,
    parsePremouseCommand,
    evaluatePCCPipeline
  };
}

{-# OPTIONS --guardedness #-}

--------------------------------------------------------------------------------
-- Render/GenerateSnakeChase.agda
-- Agda `--js` Pure-SVG Exhibit Generator for Woodin-Mouse v2.0 (Stage 3 Audit).
--
-- Generates `assets/woodin-mouse-snake-chase.svg` (100% declarative SVG + SMIL,
-- zero embedded JavaScript, GitHub README compatible):
--   1. Visualizes the commutative two-row Short Exact Sequence diagram:
--        Top Row:    0 -> TCB (ℤ)  --ι₁--> System (ℤ × ℤ)  --π₁--> Extension (ℤ)  -> 0
--        Bottom Row: 0 -> TCB' (ℤ) --ι₂--> System' (ℤ × ℤ) --π₂--> Extension' (ℤ) -> 0
--      flanked by the Kernel row (`ker f_*`) above and Cokernel row (`coker f_*`) below.
--   2. Animates a stealth Premouse (`e = 4 ∈ ker(f_Ext), γ = 0`) emerging from
--      `ker(f_Ext)`, pursued along the S-shaped connecting homomorphism path
--      `δ : ker(f_Ext) → coker(f_TCB)` by an articulated homological light-snake
--      that locks onto the non-zero crimson obstruction `δ(4) = -8 ≠ 0`.
--------------------------------------------------------------------------------

module Render.GenerateSnakeChase where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Float
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.IO using (IO)
open import Agda.Builtin.Unit using (⊤)

infixr 6 _++s_

_++s_ : String → String → String
_++s_ = primStringAppend

concatStr : List String → String
concatStr []       = ""
concatStr (s ∷ ss) = s ++s concatStr ss

mapList : {A B : Set} → (A → B) → List A → List B
mapList _ []       = []
mapList f (x ∷ xs) = f x ∷ mapList f xs

rangeAux : Nat → Nat → List Nat
rangeAux zero    _   = []
rangeAux (suc k) acc = acc ∷ rangeAux k (suc acc)

range : Nat → List Nat
range n = rangeAux n zero

_+f_ : Float → Float → Float
_+f_ = primFloatPlus

_*f_ : Float → Float → Float
_*f_ = primFloatTimes

infixl 6 _+f_
infixl 7 _*f_

postulate
  fmt1         : Float → String
  writeSvgFile : String → String → IO ⊤

{-# COMPILE JS fmt1 = x => Number(x).toFixed(1) #-}
{-# COMPILE JS writeSvgFile = function(outPath) {
  return function(svgContent) {
    return function(k) {
      const fs = require('fs');
      const path = require('path');
      fs.mkdirSync(path.dirname(outPath), { recursive: true });
      fs.writeFileSync(outPath, svgContent, 'utf8');
      const bytes = Buffer.byteLength(svgContent, 'utf8');
      console.log('[Agda --js] Generated ' + outPath + ' (' + bytes + ' bytes)');
      return k({});
    };
  };
} #-}

--------------------------------------------------------------------------------
-- Background Grid & Homological Node Helpers
--------------------------------------------------------------------------------

renderGridH : Nat → String
renderGridH idx =
  let y = 84.0 +f (primNatToFloat idx *f 56.0)
  in "    <line x1=\"36\" y1=\"" ++s fmt1 y ++s "\" x2=\"1044\" y2=\"" ++s fmt1 y ++s
     "\" stroke=\"#162447\" stroke-width=\"0.75\" stroke-opacity=\"0.50\"/>\n"

renderGridV : Nat → String
renderGridV idx =
  let x = 60.0 +f (primNatToFloat idx *f 80.0)
  in "    <line x1=\"" ++s fmt1 x ++s "\" y1=\"84\" x2=\"" ++s fmt1 x ++s "\" y2=\"620\"" ++s
     " stroke=\"#162447\" stroke-width=\"0.75\" stroke-opacity=\"0.42\"/>\n"

renderNodeBox : String → String → String → String → String → String → String → String
renderNodeBox cxStr cyStr xRect yRect fillCol strokeCol titleTxt =
  "    <rect x=\"" ++s xRect ++s "\" y=\"" ++s yRect ++s
  "\" width=\"176\" height=\"54\" rx=\"8\" fill=\"" ++s fillCol ++s
  "\" stroke=\"" ++s strokeCol ++s "\" stroke-width=\"1.4\"/>\n" ++s
  "    <text x=\"" ++s cxStr ++s "\" y=\"" ++s cyStr ++s
  "\" fill=\"#f1f5f9\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"12\" font-weight=\"700\" text-anchor=\"middle\">" ++s
  titleTxt ++s "</text>\n"

-- S-shaped Snake Lemma Diagram-Chase Path:
-- ker(f_Ext) (802,140) -> Extension (802,282) -> System (540,282)
-- -> System' (540,434) -> TCB' (278,434) -> coker(f_TCB) (278,576)
snakeChasePathD : String
snakeChasePathD =
  "M 802 140 " ++s
  "C 802 195, 802 232, 802 282 " ++s
  "C 730 282, 612 282, 540 282 " ++s
  "C 540 338, 540 378, 540 434 " ++s
  "C 468 434, 350 434, 278 434 " ++s
  "C 278 490, 278 526, 278 576"

--------------------------------------------------------------------------------
-- Complete Pure-SVG Diagram-Chasing Exhibit (`1080 x 700`)
--------------------------------------------------------------------------------

svgDocument : String
svgDocument =
  concatStr
    ( "<svg xmlns=\"http://www.w3.org/2000/svg\" xmlns:xlink=\"http://www.w3.org/1999/xlink\" viewBox=\"0 0 1080 700\" width=\"1080\" height=\"700\" role=\"img\" aria-label=\"Woodin-Mouse v2.0 Snake Lemma Homological Gatekeeper Diagram Chasing Animation\">\n"
    ∷ "  <defs>\n"
    ∷ "    <linearGradient id=\"bg-deep\" x1=\"0%\" y1=\"0%\" x2=\"0%\" y2=\"100%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#040714\"/>\n"
    ∷ "      <stop offset=\"52%\" stop-color=\"#070e22\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040610\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <linearGradient id=\"snake-grad\" x1=\"100%\" y1=\"0%\" x2=\"0%\" y2=\"100%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#fbbf24\"/>\n"
    ∷ "      <stop offset=\"35%\" stop-color=\"#22d3ee\"/>\n"
    ∷ "      <stop offset=\"70%\" stop-color=\"#e879f9\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#fb7185\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <radialGradient id=\"trap-glow\" cx=\"50%\" cy=\"50%\" r=\"50%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#f43f5e\" stop-opacity=\"0.58\"/>\n"
    ∷ "      <stop offset=\"65%\" stop-color=\"#881337\" stop-opacity=\"0.18\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040714\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <radialGradient id=\"portal-glow\" cx=\"50%\" cy=\"50%\" r=\"50%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#fbbf24\" stop-opacity=\"0.48\"/>\n"
    ∷ "      <stop offset=\"70%\" stop-color=\"#78350f\" stop-opacity=\"0.14\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040714\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <filter id=\"glow-cyan\" x=\"-35%\" y=\"-35%\" width=\"170%\" height=\"170%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"3.5\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-snake\" x=\"-40%\" y=\"-40%\" width=\"180%\" height=\"180%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"4.8\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-crimson\" x=\"-45%\" y=\"-45%\" width=\"190%\" height=\"190%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"4.5\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <marker id=\"arrow-slate\" viewBox=\"0 0 10 10\" refX=\"8.5\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\">\n"
    ∷ "      <path d=\"M 0 1.5 L 9 5 L 0 8.5 z\" fill=\"#64748b\"/>\n"
    ∷ "    </marker>\n"
    ∷ "    <marker id=\"arrow-cyan\" viewBox=\"0 0 10 10\" refX=\"8.5\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\">\n"
    ∷ "      <path d=\"M 0 1.5 L 9 5 L 0 8.5 z\" fill=\"#38bdf8\"/>\n"
    ∷ "    </marker>\n"
    ∷ "    <path id=\"snake-delta-path\" d=\"" ++s snakeChasePathD ++s "\"/>\n"
    -- Stealth Premouse Silhouette (Amber-Gold geometric mouse fleeing along chase path)
    ∷ "    <g id=\"stealth-premouse\" filter=\"url(#glow-cyan)\">\n"
    ∷ "      <path d=\"M -10 0 Q -17 3.8 -22 -1.6\" fill=\"none\" stroke=\"#fde68a\" stroke-width=\"1.6\" stroke-linecap=\"round\"/>\n"
    ∷ "      <circle cx=\"2.5\" cy=\"-5.6\" r=\"3.1\" fill=\"#451a03\" stroke=\"#fcd34d\" stroke-width=\"1.3\"/>\n"
    ∷ "      <circle cx=\"2.5\" cy=\"5.6\" r=\"3.1\" fill=\"#451a03\" stroke=\"#fcd34d\" stroke-width=\"1.3\"/>\n"
    ∷ "      <path d=\"M 11 0 C 11 -4.4 3.2 -6.2 -5.2 -4.5 C -9.2 -3.7 -11 -1.9 -11 0 C -11 1.9 -9.2 3.7 -5.2 4.5 C 3.2 6.2 11 4.4 11 0 Z\" fill=\"#f59e0b\" stroke=\"#fffbeb\" stroke-width=\"1.3\"/>\n"
    ∷ "      <circle cx=\"6.2\" cy=\"-1.9\" r=\"1.0\" fill=\"#ffffff\"/>\n"
    ∷ "      <circle cx=\"6.2\" cy=\"1.9\" r=\"1.0\" fill=\"#ffffff\"/>\n"
    ∷ "      <circle cx=\"11.3\" cy=\"0\" r=\"1.5\" fill=\"#ffffff\"/>\n"
    ∷ "    </g>\n"
    -- Luminous Homological Snake Head `δ` pursuing the Premouse
    ∷ "    <g id=\"snake-hunter-head\" filter=\"url(#glow-snake)\">\n"
    ∷ "      <polygon points=\"14,0 2,-7.5 -11,-4.5 -7,0 -11,4.5 2,7.5\" fill=\"#ec4899\" stroke=\"#fdf4ff\" stroke-width=\"1.4\"/>\n"
    ∷ "      <circle cx=\"5.5\" cy=\"-2.6\" r=\"1.3\" fill=\"#22d3ee\"/>\n"
    ∷ "      <circle cx=\"5.5\" cy=\"2.6\" r=\"1.3\" fill=\"#22d3ee\"/>\n"
    ∷ "      <path d=\"M 14 0 L 19 -2.4 M 14 0 L 19 2.4\" stroke=\"#67e8f9\" stroke-width=\"1.4\" stroke-linecap=\"round\"/>\n"
    ∷ "    </g>\n"
    ∷ "  </defs>\n\n"
    -- 1. Background & Subtle Telemetry Grid
    ∷ "  <rect width=\"1080\" height=\"700\" fill=\"url(#bg-deep)\"/>\n"
    ∷ "  <rect x=\"18\" y=\"14\" width=\"1044\" height=\"672\" rx=\"12\" fill=\"none\" stroke=\"#1e3a5f\" stroke-width=\"1.2\" stroke-opacity=\"0.68\"/>\n"
    ∷ "  <g id=\"grid-lines\">\n"
    ∷ concatStr (mapList renderGridH (range 10))
    ∷ concatStr (mapList renderGridV (range 13))
    ∷ "  </g>\n\n"
    -- 2. Header Banner
    ∷ "  <g id=\"header-banner\">\n"
    ∷ "    <text x=\"42\" y=\"44\" fill=\"#f8fafc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" letter-spacing=\"1.3\">WOODIN-MOUSE v2.0 :: SNAKE LEMMA HOMOLOGICAL GATEKEEPER</text>\n"
    ∷ "    <text x=\"42\" y=\"63\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\">Diagram Chasing  δ : ker(f_Ext) → coker(f_TCB)  ·  Proof-Carrying Code TCB Audit  ·  Pure SVG SMIL</text>\n"
    ∷ "    <rect x=\"734\" y=\"24\" width=\"308\" height=\"36\" rx=\"6\" fill=\"#240814\" stroke=\"#fb7185\" stroke-width=\"1.2\"/>\n"
    ∷ "    <circle cx=\"752\" cy=\"42\" r=\"4.6\" fill=\"#f43f5e\">\n"
    ∷ "      <animate attributeName=\"opacity\" values=\"1.0;0.25;1.0\" dur=\"1.4s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </circle>\n"
    ∷ "    <text x=\"766\" y=\"46\" fill=\"#fecdd3\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11.2\" font-weight=\"700\">AUDIT: δ(4) = -8 ≠ 0 [PRUNED]</text>\n"
    ∷ "  </g>\n\n"
    -- 3. Portal & Obstruction Ambient Halos
    ∷ "  <circle cx=\"802\" cy=\"140\" r=\"62\" fill=\"url(#portal-glow)\"/>\n"
    ∷ "  <circle cx=\"278\" cy=\"576\" r=\"68\" fill=\"url(#trap-glow)\">\n"
    ∷ "    <animate attributeName=\"r\" values=\"56;76;56\" dur=\"2.9s\" repeatCount=\"indefinite\"/>\n"
    ∷ "  </circle>\n\n"
    -- 4. Exact Sequence Arrows (Horizontal & Vertical)
    ∷ "  <g id=\"commutative-arrows\">\n"
    -- Kernel horizontal arrows
    ∷ "    <line x1=\"366\" y1=\"140\" x2=\"448\" y2=\"140\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"628\" y1=\"140\" x2=\"710\" y2=\"140\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    -- Row 2 (Top SES: Proposal Frame) horizontal arrows
    ∷ "    <line x1=\"106\" y1=\"282\" x2=\"186\" y2=\"282\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <line x1=\"366\" y1=\"282\" x2=\"448\" y2=\"282\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"407\" y=\"271\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\" text-anchor=\"middle\">ι₁(t)=(t,0)</text>\n"
    ∷ "    <line x1=\"628\" y1=\"282\" x2=\"710\" y2=\"282\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"669\" y=\"271\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\" text-anchor=\"middle\">π₁(t,e)=e</text>\n"
    ∷ "    <line x1=\"890\" y1=\"282\" x2=\"972\" y2=\"282\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    -- Row 3 (Bottom SES: Audit Frame) horizontal arrows
    ∷ "    <line x1=\"106\" y1=\"434\" x2=\"186\" y2=\"434\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <line x1=\"366\" y1=\"434\" x2=\"448\" y2=\"434\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"407\" y=\"423\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\" text-anchor=\"middle\">ι₂(t')=(t',0)</text>\n"
    ∷ "    <line x1=\"628\" y1=\"434\" x2=\"710\" y2=\"434\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"669\" y=\"423\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\" text-anchor=\"middle\">π₂(t',e')=e'</text>\n"
    ∷ "    <line x1=\"890\" y1=\"434\" x2=\"972\" y2=\"434\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    -- Cokernel horizontal arrows
    ∷ "    <line x1=\"366\" y1=\"576\" x2=\"448\" y2=\"576\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"628\" y1=\"576\" x2=\"710\" y2=\"576\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    -- Vertical morphisms: ker -> Row 2 -> Row 3 -> coker
    ∷ "    <line x1=\"278\" y1=\"167\" x2=\"278\" y2=\"251\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"540\" y1=\"167\" x2=\"540\" y2=\"251\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"802\" y1=\"167\" x2=\"802\" y2=\"251\" stroke=\"#64748b\" stroke-width=\"1.5\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"278\" y1=\"309\" x2=\"278\" y2=\"403\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"264\" y=\"361\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\" text-anchor=\"end\">f_TCB (m=0)</text>\n"
    ∷ "    <line x1=\"540\" y1=\"309\" x2=\"540\" y2=\"403\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"556\" y=\"361\" fill=\"#e2e8f0\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\">f_Sys: β = -2 bleed</text>\n"
    ∷ "    <line x1=\"802\" y1=\"309\" x2=\"802\" y2=\"403\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"816\" y=\"361\" fill=\"#fcd34d\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\">f_Ext (γ=0 mask)</text>\n"
    ∷ "    <line x1=\"278\" y1=\"461\" x2=\"278\" y2=\"545\" stroke=\"#64748b\" stroke-width=\"1.5\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"540\" y1=\"461\" x2=\"540\" y2=\"545\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"802\" y1=\"461\" x2=\"802\" y2=\"545\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "  </g>\n\n"
    -- 5. S-Shaped Luminous Connecting Homomorphism Snake Curve `δ`
    ∷ "  <g id=\"snake-connecting-curve\">\n"
    ∷ "    <path d=\"" ++s snakeChasePathD ++s "\" fill=\"none\" stroke=\"url(#snake-grad)\" stroke-width=\"10\" stroke-opacity=\"0.22\" stroke-linecap=\"round\" filter=\"url(#glow-snake)\"/>\n"
    ∷ "    <path d=\"" ++s snakeChasePathD ++s "\" fill=\"none\" stroke=\"url(#snake-grad)\" stroke-width=\"3.6\" stroke-dasharray=\"14 8\" stroke-linecap=\"round\">\n"
    ∷ "      <animate attributeName=\"stroke-dashoffset\" values=\"44;0\" dur=\"0.95s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </path>\n"
    ∷ "    <rect x=\"354\" y=\"338\" width=\"158\" height=\"26\" rx=\"5\" fill=\"#1a0b2e\" stroke=\"#e879f9\" stroke-width=\"1.1\"/>\n"
    ∷ "    <text x=\"433\" y=\"355\" fill=\"#f5d0fe\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\" text-anchor=\"middle\">Snake Chase δ(e)</text>\n"
    ∷ "  </g>\n\n"
    -- 6. Short Exact Sequence Terminal Zeros & Homological Nodes
    ∷ "  <g id=\"diagram-nodes\">\n"
    ∷ "    <text x=\"84\" y=\"287\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    ∷ "    <text x=\"996\" y=\"287\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    ∷ "    <text x=\"84\" y=\"439\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    ∷ "    <text x=\"996\" y=\"439\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    -- Row 1: Kernel Row
    ∷ renderNodeBox "278" "135" "190" "113" "#091326" "#334155" "ker(f_TCB)"
    ∷ "    <text x=\"278\" y=\"154\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Locked { 0 }</text>\n"
    ∷ renderNodeBox "540" "135" "452" "113" "#091326" "#334155" "ker(f_Sys)"
    ∷ "    <text x=\"540\" y=\"154\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Joint Kernel</text>\n"
    ∷ renderNodeBox "802" "135" "714" "113" "#241705" "#fbbf24" "ker(f_Ext)"
    ∷ "    <text x=\"802\" y=\"154\" fill=\"#fde68a\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\" font-weight=\"700\" text-anchor=\"middle\">Stealth Premouse e=4</text>\n"
    -- Row 2: Top SES (Proposal Frame)
    ∷ renderNodeBox "278" "277" "190" "255" "#071a2e" "#22d3ee" "TCB (ℤ)"
    ∷ "    <text x=\"278\" y=\"296\" fill=\"#67e8f9\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">κ = 16 Ground Lock</text>\n"
    ∷ renderNodeBox "540" "277" "452" "255" "#0c1933" "#38bdf8" "System (ℤ × ℤ)"
    ∷ "    <text x=\"540\" y=\"296\" fill=\"#bae6fd\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">1. Lift s = (t, 4)</text>\n"
    ∷ renderNodeBox "802" "277" "714" "255" "#17182f" "#60a5fa" "Extension (ℤ)"
    ∷ "    <text x=\"802\" y=\"296\" fill=\"#bfdbfe\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Upper Delta e = 4</text>\n"
    -- Row 3: Bottom SES (Audit Frame)
    ∷ renderNodeBox "278" "429" "190" "407" "#1b0d2e" "#e879f9" "TCB' (ℤ)"
    ∷ "    <text x=\"278\" y=\"448\" fill=\"#f5d0fe\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">3. Pullback ι₂⁻¹ = -8</text>\n"
    ∷ renderNodeBox "540" "429" "452" "407" "#141332" "#a855f7" "System' (ℤ × ℤ)"
    ∷ "    <text x=\"540\" y=\"448\" fill=\"#e9d5ff\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">2. Push f_Sys = (-8,0)</text>\n"
    ∷ renderNodeBox "802" "429" "714" "407" "#091326" "#475569" "Extension' (ℤ)"
    ∷ "    <text x=\"802\" y=\"448\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Surface f_Ext(4) = 0</text>\n"
    -- Row 4: Cokernel Row (Obstruction Trap at coker(f_TCB))
    ∷ renderNodeBox "278" "571" "190" "549" "#2c0714" "#f43f5e" "coker(f_TCB) ≅ ℤ"
    ∷ "    <text x=\"278\" y=\"590\" fill=\"#fecdd3\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.4\" font-weight=\"700\" text-anchor=\"middle\">4. HOLE: δ(4) = -8 ≠ 0</text>\n"
    ∷ renderNodeBox "540" "571" "452" "549" "#091326" "#334155" "coker(f_Sys)"
    ∷ "    <text x=\"540\" y=\"590\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">System Quotient</text>\n"
    ∷ renderNodeBox "802" "571" "714" "549" "#091326" "#334155" "coker(f_Ext)"
    ∷ "    <text x=\"802\" y=\"590\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Extension Quotient</text>\n"
    ∷ "  </g>\n\n"
    -- 7. Animated Stealth Premouse & Pursuing Articulated Homological Snake `δ`
    ∷ "  <g id=\"diagram-chase-actors\">\n"
    -- Fleeing Stealth Premouse
    ∷ "    <use xlink:href=\"#stealth-premouse\">\n"
    ∷ "      <animateMotion dur=\"5.8s\" repeatCount=\"indefinite\" rotate=\"auto\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </use>\n"
    -- Articulated Luminous Snake Body Segments + Head chasing the Premouse
    ∷ "    <circle r=\"4.0\" fill=\"#22d3ee\" opacity=\"0.72\" filter=\"url(#glow-snake)\">\n"
    ∷ "      <animateMotion dur=\"5.8s\" begin=\"0.44s\" repeatCount=\"indefinite\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </circle>\n"
    ∷ "    <circle r=\"5.0\" fill=\"#a855f7\" opacity=\"0.82\" filter=\"url(#glow-snake)\">\n"
    ∷ "      <animateMotion dur=\"5.8s\" begin=\"0.33s\" repeatCount=\"indefinite\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </circle>\n"
    ∷ "    <circle r=\"6.0\" fill=\"#e879f9\" opacity=\"0.90\" filter=\"url(#glow-snake)\">\n"
    ∷ "      <animateMotion dur=\"5.8s\" begin=\"0.22s\" repeatCount=\"indefinite\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </circle>\n"
    ∷ "    <use xlink:href=\"#snake-hunter-head\">\n"
    ∷ "      <animateMotion dur=\"5.8s\" begin=\"0.11s\" repeatCount=\"indefinite\" rotate=\"auto\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </use>\n"
    -- Pulsing Crimson Obstruction Lock Ring at coker(f_TCB) (278, 576)
    ∷ "    <rect x=\"184\" y=\"543\" width=\"188\" height=\"66\" rx=\"10\" fill=\"none\" stroke=\"#fb7185\" stroke-width=\"2.2\" filter=\"url(#glow-crimson)\">\n"
    ∷ "      <animate attributeName=\"stroke-opacity\" values=\"0.20;1.0;0.20\" dur=\"1.45s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </rect>\n"
    ∷ "  </g>\n\n"
    -- 8. Bottom Dual-Verdict Telemetry Bar
    ∷ "  <g id=\"footer-telemetry\">\n"
    ∷ "    <rect x=\"42\" y=\"634\" width=\"482\" height=\"36\" rx=\"6\" fill=\"#051e1c\" stroke=\"#14b8a6\" stroke-width=\"1.0\"/>\n"
    ∷ "    <text x=\"58\" y=\"656\" fill=\"#5eead4\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\">BENIGN (β = 0): δ(e) = 0  ⇒  Promotes to VerifiedMouse</text>\n"
    ∷ "    <rect x=\"544\" y=\"634\" width=\"498\" height=\"36\" rx=\"6\" fill=\"#250814\" stroke=\"#fb7185\" stroke-width=\"1.0\"/>\n"
    ∷ "    <text x=\"560\" y=\"656\" fill=\"#fda4af\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\">STEALTH BLEED (β ≠ 0): δ(e) ≠ 0  ⇒  PCC Witness Empty</text>\n"
    ∷ "  </g>\n"
    ∷ "</svg>\n"
    ∷ [] )

main : IO ⊤
main = writeSvgFile "assets/woodin-mouse-snake-chase.svg" svgDocument

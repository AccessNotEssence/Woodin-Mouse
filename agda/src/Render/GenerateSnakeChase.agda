{-# OPTIONS --guardedness #-}

--------------------------------------------------------------------------------
-- Render/GenerateSnakeChase.agda
-- Agda `--js` Pure-SVG Exhibit Generator for Woodin-Mouse v2.0 (Stage 3 Audit).
--
-- Generates `assets/woodin-mouse-snake-chase.svg` (100% declarative SVG + SMIL,
-- zero embedded JavaScript, GitHub README compatible):
--   1. Preserves the clean 4-row commutative Short Exact Sequence layout:
--        Kernel Row:   ker(f_TCB)  ---> ker(f_Sys)       ---> ker(f_Ext)
--        Top Row:    0 -> TCB (ℤ)  -ι₁-> System (ℤ × ℤ)  -π₁-> Extension (ℤ)  -> 0
--        Bottom Row: 0 -> TCB' (ℤ) -ι₂-> System' (ℤ × ℤ) -π₂-> Extension' (ℤ) -> 0
--        Cokernel Row: coker(f_TCB) --> coker(f_Sys)     ---> coker(f_Ext)
--   2. Docks a glowing mini Woodin Mouse / Premouse inside `ker(f_Ext)`,
--      animates it fleeing along the S-shaped diagram-chase trajectory, and
--      pins it inside the crimson `coker(f_TCB)` interception lock chamber.
--   3. Renders an unmistakable minimalist geometric purple Serpent Head `δ`
--      with articulated luminous vertebrae pursuing the Premouse and coiling
--      around the crimson containment cage upon capture.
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
-- Background Grid & Standard Homological Node Box Helpers
--------------------------------------------------------------------------------

renderGridH : Nat → String
renderGridH idx =
  let y = 84.0 +f (primNatToFloat idx *f 56.0)
  in "    <line x1=\"36\" y1=\"" ++s fmt1 y ++s "\" x2=\"1044\" y2=\"" ++s fmt1 y ++s
     "\" stroke=\"#162447\" stroke-width=\"0.75\" stroke-opacity=\"0.50\"/>\n"

renderGridV : Nat → String
renderGridV idx =
  let x = 60.0 +f (primNatToFloat idx *f 80.0)
  in "    <line x1=\"" ++s fmt1 x ++s "\" y1=\"84\" x2=\"" ++s fmt1 x ++s "\" y2=\"622\"" ++s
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
-- Spawns at the Premouse Launch Pod inside `ker(f_Ext)` (874, 140),
-- sweeps through Extension (802, 282) -> System (540, 282)
-- -> System' (540, 434) -> TCB' (278, 434),
-- and terminates inside the Crimson Interception Chamber of `coker(f_TCB)` (210, 578).
snakeChasePathD : String
snakeChasePathD =
  "M 874 140 " ++s
  "C 874 205, 818 232, 802 282 " ++s
  "C 732 282, 612 282, 540 282 " ++s
  "C 540 338, 540 378, 540 434 " ++s
  "C 468 434, 350 434, 278 434 " ++s
  "C 242 486, 214 522, 210 578"

-- Helper generating an articulated luminous purple snake vertebra trailing the head
renderSnakeVertebra : String → String → String → String → String
renderSnakeVertebra radius fillCol opacityStr keyPts =
  "    <circle r=\"" ++s radius ++s "\" fill=\"" ++s fillCol ++s
  "\" stroke=\"#fae8ff\" stroke-width=\"0.9\" opacity=\"" ++s opacityStr ++s
  "\" filter=\"url(#glow-purple)\">\n" ++s
  "      <animateMotion dur=\"8.0s\" repeatCount=\"indefinite\" calcMode=\"linear\"" ++s
  " keyTimes=\"0;0.10;0.24;0.38;0.52;0.66;0.78;1\" keyPoints=\"" ++s keyPts ++s "\">\n" ++s
  "        <mpath xlink:href=\"#snake-delta-path\"/>\n" ++s
  "      </animateMotion>\n" ++s
  "    </circle>\n"

--------------------------------------------------------------------------------
-- Complete Pure-SVG Diagram-Chasing Exhibit (`1080 x 700`)
--------------------------------------------------------------------------------

svgDocument : String
svgDocument =
  concatStr
    ( "<svg xmlns=\"http://www.w3.org/2000/svg\" xmlns:xlink=\"http://www.w3.org/1999/xlink\" viewBox=\"0 0 1080 700\" width=\"1080\" height=\"700\" role=\"img\" aria-label=\"Woodin-Mouse v2.0 Snake Lemma Chasing and Trapping Stealth Premouse\">\n"
    ∷ "  <defs>\n"
    ∷ "    <linearGradient id=\"bg-deep\" x1=\"0%\" y1=\"0%\" x2=\"0%\" y2=\"100%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#040714\"/>\n"
    ∷ "      <stop offset=\"52%\" stop-color=\"#070e22\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040610\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <linearGradient id=\"snake-grad\" x1=\"100%\" y1=\"0%\" x2=\"0%\" y2=\"100%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#c084fc\"/>\n"
    ∷ "      <stop offset=\"38%\" stop-color=\"#a855f7\"/>\n"
    ∷ "      <stop offset=\"74%\" stop-color=\"#e879f9\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#f43f5e\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <linearGradient id=\"viper-armor\" x1=\"0%\" y1=\"0%\" x2=\"100%\" y2=\"0%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#4c1d95\"/>\n"
    ∷ "      <stop offset=\"55%\" stop-color=\"#9333ea\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#f0abfc\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <radialGradient id=\"mouse-aura\" cx=\"50%\" cy=\"50%\" r=\"50%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#fef08a\" stop-opacity=\"0.85\"/>\n"
    ∷ "      <stop offset=\"55%\" stop-color=\"#f59e0b\" stop-opacity=\"0.32\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040714\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <radialGradient id=\"trap-glow\" cx=\"50%\" cy=\"50%\" r=\"50%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#f43f5e\" stop-opacity=\"0.62\"/>\n"
    ∷ "      <stop offset=\"65%\" stop-color=\"#881337\" stop-opacity=\"0.20\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040714\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <radialGradient id=\"portal-glow\" cx=\"50%\" cy=\"50%\" r=\"50%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#fbbf24\" stop-opacity=\"0.52\"/>\n"
    ∷ "      <stop offset=\"70%\" stop-color=\"#78350f\" stop-opacity=\"0.14\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040714\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <filter id=\"glow-cyan\" x=\"-35%\" y=\"-35%\" width=\"170%\" height=\"170%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"3.4\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-mouse\" x=\"-50%\" y=\"-50%\" width=\"200%\" height=\"200%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"4.2\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-purple\" x=\"-50%\" y=\"-50%\" width=\"200%\" height=\"200%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"5.0\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-crimson\" x=\"-45%\" y=\"-45%\" width=\"190%\" height=\"190%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"4.6\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <marker id=\"arrow-slate\" viewBox=\"0 0 10 10\" refX=\"8.5\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\">\n"
    ∷ "      <path d=\"M 0 1.5 L 9 5 L 0 8.5 z\" fill=\"#64748b\"/>\n"
    ∷ "    </marker>\n"
    ∷ "    <marker id=\"arrow-cyan\" viewBox=\"0 0 10 10\" refX=\"8.5\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\">\n"
    ∷ "      <path d=\"M 0 1.5 L 9 5 L 0 8.5 z\" fill=\"#38bdf8\"/>\n"
    ∷ "    </marker>\n"
    ∷ "    <path id=\"snake-delta-path\" d=\"" ++s snakeChasePathD ++s "\"/>\n"
    -- Bilaterally symmetrical Top-Down Glowing Mini Woodin Mouse (`#stealth-premouse`)
    ∷ "    <g id=\"stealth-premouse\" filter=\"url(#glow-mouse)\">\n"
    ∷ "      <circle cx=\"0\" cy=\"0\" r=\"16\" fill=\"url(#mouse-aura)\"/>\n"
    -- Luminous S-curved mouse tail
    ∷ "      <path d=\"M -12 0 C -17 -5.2, -21 5.2, -26 0\" fill=\"none\" stroke=\"#fde047\" stroke-width=\"2.1\" stroke-linecap=\"round\"/>\n"
    -- Twin round geometric mouse ears (outer + inner ear glow)
    ∷ "      <circle cx=\"3.2\" cy=\"-7.8\" r=\"4.6\" fill=\"#451a03\" stroke=\"#fde047\" stroke-width=\"1.6\"/>\n"
    ∷ "      <circle cx=\"3.2\" cy=\"-7.8\" r=\"2.1\" fill=\"#fbbf24\" opacity=\"0.75\"/>\n"
    ∷ "      <circle cx=\"3.2\" cy=\"7.8\" r=\"4.6\" fill=\"#451a03\" stroke=\"#fde047\" stroke-width=\"1.6\"/>\n"
    ∷ "      <circle cx=\"3.2\" cy=\"7.8\" r=\"2.1\" fill=\"#fbbf24\" opacity=\"0.75\"/>\n"
    -- Sleek teardrop mouse body
    ∷ "      <path d=\"M 14.5 0 C 14.5 -5.6, 4.5 -8.0, -6.5 -5.8 C -11.2 -4.8, -13.2 -2.4, -13.2 0 C -13.2 2.4, -11.2 4.8, -6.5 5.8 C 4.5 8.0, 14.5 5.6, 14.5 0 Z\" fill=\"#f59e0b\" stroke=\"#fefce8\" stroke-width=\"1.6\"/>\n"
    -- Cute geometric whiskers, eyes & glowing nose tip
    ∷ "      <path d=\"M 10.5 -3.0 L 16.5 -7.2 M 11.5 -1.8 L 18.2 -4.0 M 10.5 3.0 L 16.5 7.2 M 11.5 1.8 L 18.2 4.0\" stroke=\"#fef08a\" stroke-width=\"1.05\" stroke-linecap=\"round\" opacity=\"0.9\"/>\n"
    ∷ "      <circle cx=\"7.8\" cy=\"-2.4\" r=\"1.35\" fill=\"#0f172a\" stroke=\"#ffffff\" stroke-width=\"0.7\"/>\n"
    ∷ "      <circle cx=\"7.8\" cy=\"2.4\" r=\"1.35\" fill=\"#0f172a\" stroke=\"#ffffff\" stroke-width=\"0.7\"/>\n"
    ∷ "      <circle cx=\"14.8\" cy=\"0\" r=\"1.9\" fill=\"#ffffff\"/>\n"
    ∷ "    </g>\n"
    -- Static Miniature Ghost-Emblem of Premouse perched inside `ker(f_Ext)` Spawn Pod
    ∷ "    <g id=\"docked-premouse-emblem\" opacity=\"0.58\">\n"
    ∷ "      <path d=\"M -7 0 Q -11 -3 -14 0\" fill=\"none\" stroke=\"#fcd34d\" stroke-width=\"1.3\" stroke-linecap=\"round\"/>\n"
    ∷ "      <circle cx=\"2\" cy=\"-5\" r=\"2.8\" fill=\"#451a03\" stroke=\"#fcd34d\" stroke-width=\"1.1\"/>\n"
    ∷ "      <circle cx=\"2\" cy=\"5\" r=\"2.8\" fill=\"#451a03\" stroke=\"#fcd34d\" stroke-width=\"1.1\"/>\n"
    ∷ "      <path d=\"M 9 0 C 9 -3.6, 2.8 -5, -4 -3.6 C -7 -3, -8.2 -1.5, -8.2 0 C -8.2 1.5, -7 3, -4 3.6 C 2.8 5, 9 3.6, 9 0 Z\" fill=\"#d97706\" stroke=\"#fef3c7\" stroke-width=\"1.1\"/>\n"
    ∷ "      <circle cx=\"9.2\" cy=\"0\" r=\"1.2\" fill=\"#ffffff\"/>\n"
    ∷ "    </g>\n"
    -- Bold Minimalist Geometric Serpent Head `δ` (`#snake-hunter-head`, top-down symmetrical)
    ∷ "    <g id=\"snake-hunter-head\" filter=\"url(#glow-purple)\">\n"
    -- Flickering forked cyan-crimson energy tongue
    ∷ "      <path d=\"M 18 0 L 25.5 0 M 25.5 0 L 30.5 -3.8 M 25.5 0 L 30.5 3.8\" fill=\"none\" stroke=\"#67e8f9\" stroke-width=\"1.8\" stroke-linecap=\"round\">\n"
    ∷ "        <animate attributeName=\"opacity\" values=\"1.0;0.20;1.0\" dur=\"0.38s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      </path>\n"
    -- Angular geometric viper skull & jaw plates
    ∷ "      <polygon points=\"19,0 6,-11.2 -9,-9.0 -16,-3.8 -11.5,0 -16,3.8 -9,9.0 6,11.2\" fill=\"url(#viper-armor)\" stroke=\"#fdf4ff\" stroke-width=\"1.7\" stroke-linejoin=\"round\"/>\n"
    -- Inner dorsal geometric ridge & glowing diamond core
    ∷ "      <polygon points=\"12,0 2,-5.2 -8,0 2,5.2\" fill=\"#3b0764\" stroke=\"#e879f9\" stroke-width=\"1.1\"/>\n"
    -- Fierce angled glowing cyan serpent eyes
    ∷ "      <polygon points=\"4.5,-7.2 11.5,-3.8 5.8,-2.5\" fill=\"#22d3ee\" stroke=\"#ffffff\" stroke-width=\"0.5\"/>\n"
    ∷ "      <polygon points=\"4.5,7.2 11.5,3.8 5.8,2.5\" fill=\"#22d3ee\" stroke=\"#ffffff\" stroke-width=\"0.5\"/>\n"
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
    ∷ "    <text x=\"42\" y=\"63\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\">Diagram Chasing  δ : ker(f_Ext) → coker(f_TCB)  ·  Homological Serpent Pursuing Stealth Premouse</text>\n"
    ∷ "    <rect x=\"734\" y=\"24\" width=\"308\" height=\"36\" rx=\"6\" fill=\"#240814\" stroke=\"#fb7185\" stroke-width=\"1.2\"/>\n"
    ∷ "    <circle cx=\"752\" cy=\"42\" r=\"4.6\" fill=\"#f43f5e\">\n"
    ∷ "      <animate attributeName=\"opacity\" values=\"1.0;0.25;1.0\" dur=\"1.4s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </circle>\n"
    ∷ "    <text x=\"766\" y=\"46\" fill=\"#fecdd3\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11.2\" font-weight=\"700\">AUDIT: δ(4) = -8 ≠ 0 [LOCKED]</text>\n"
    ∷ "  </g>\n\n"
    -- 3. Portal & Obstruction Ambient Halos
    ∷ "  <circle cx=\"874\" cy=\"140\" r=\"58\" fill=\"url(#portal-glow)\"/>\n"
    ∷ "  <circle cx=\"210\" cy=\"578\" r=\"68\" fill=\"url(#trap-glow)\">\n"
    ∷ "    <animate attributeName=\"r\" values=\"54;76;54\" dur=\"2.6s\" repeatCount=\"indefinite\"/>\n"
    ∷ "  </circle>\n\n"
    -- 4. Exact Sequence Arrows (Horizontal & Vertical)
    ∷ "  <g id=\"commutative-arrows\">\n"
    -- Kernel horizontal arrows
    ∷ "    <line x1=\"366\" y1=\"140\" x2=\"448\" y2=\"140\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"628\" y1=\"140\" x2=\"704\" y2=\"140\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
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
    ∷ "    <line x1=\"392\" y1=\"578\" x2=\"448\" y2=\"578\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"628\" y1=\"578\" x2=\"710\" y2=\"578\" stroke=\"#475569\" stroke-width=\"1.5\" stroke-dasharray=\"4 4\" marker-end=\"url(#arrow-slate)\"/>\n"
    -- Vertical morphisms: ker -> Row 2 -> Row 3 -> coker
    ∷ "    <line x1=\"278\" y1=\"167\" x2=\"278\" y2=\"251\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"540\" y1=\"167\" x2=\"540\" y2=\"251\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"802\" y1=\"171\" x2=\"802\" y2=\"251\" stroke=\"#64748b\" stroke-width=\"1.5\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"278\" y1=\"309\" x2=\"278\" y2=\"403\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"264\" y=\"361\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\" text-anchor=\"end\">f_TCB (m=0)</text>\n"
    ∷ "    <line x1=\"540\" y1=\"309\" x2=\"540\" y2=\"403\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"556\" y=\"361\" fill=\"#e2e8f0\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\">f_Sys: β = -2 bleed</text>\n"
    ∷ "    <line x1=\"802\" y1=\"309\" x2=\"802\" y2=\"403\" stroke=\"#38bdf8\" stroke-width=\"1.7\" marker-end=\"url(#arrow-cyan)\"/>\n"
    ∷ "    <text x=\"816\" y=\"361\" fill=\"#fcd34d\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\">f_Ext (γ=0 mask)</text>\n"
    ∷ "    <line x1=\"278\" y1=\"461\" x2=\"278\" y2=\"540\" stroke=\"#64748b\" stroke-width=\"1.5\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"540\" y1=\"461\" x2=\"540\" y2=\"547\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "    <line x1=\"802\" y1=\"461\" x2=\"802\" y2=\"547\" stroke=\"#475569\" stroke-width=\"1.4\" stroke-dasharray=\"4 3\" marker-end=\"url(#arrow-slate)\"/>\n"
    ∷ "  </g>\n\n"
    -- 5. S-Shaped Luminous Purple Connecting Homomorphism Snake Trail `δ(e)` (Under Nodes)
    ∷ "  <g id=\"snake-connecting-trail\">\n"
    ∷ "    <path d=\"" ++s snakeChasePathD ++s "\" fill=\"none\" stroke=\"url(#snake-grad)\" stroke-width=\"13\" stroke-opacity=\"0.25\" stroke-linecap=\"round\" filter=\"url(#glow-purple)\"/>\n"
    ∷ "    <path d=\"" ++s snakeChasePathD ++s "\" fill=\"none\" stroke=\"url(#snake-grad)\" stroke-width=\"4.0\" stroke-dasharray=\"16 9\" stroke-linecap=\"round\">\n"
    ∷ "      <animate attributeName=\"stroke-dashoffset\" values=\"50;0\" dur=\"0.85s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </path>\n"
    ∷ "    <rect x=\"346\" y=\"338\" width=\"174\" height=\"26\" rx=\"5\" fill=\"#21093a\" stroke=\"#e879f9\" stroke-width=\"1.2\"/>\n"
    ∷ "    <text x=\"433\" y=\"355\" fill=\"#f5d0fe\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\" text-anchor=\"middle\">Snake Chase δ(e)</text>\n"
    ∷ "  </g>\n\n"
    -- 6. Short Exact Sequence Terminal Zeros & Homological Nodes
    ∷ "  <g id=\"diagram-nodes\">\n"
    ∷ "    <text x=\"84\" y=\"287\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    ∷ "    <text x=\"996\" y=\"287\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    ∷ "    <text x=\"84\" y=\"439\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    ∷ "    <text x=\"996\" y=\"439\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" text-anchor=\"middle\">0</text>\n"
    -- Row 1: Kernel Row (with dedicated Premouse Spawn Pod inside ker(f_Ext))
    ∷ renderNodeBox "278" "135" "190" "113" "#091326" "#334155" "ker(f_TCB)"
    ∷ "    <text x=\"278\" y=\"154\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Locked { 0 }</text>\n"
    ∷ renderNodeBox "540" "135" "452" "113" "#091326" "#334155" "ker(f_Sys)"
    ∷ "    <text x=\"540\" y=\"154\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Joint Kernel</text>\n"
    -- Expanded `ker(f_Ext)` node featuring the glowing Premouse Spawn Pod at (874, 140)
    ∷ "    <rect x=\"708\" y=\"109\" width=\"198\" height=\"62\" rx=\"9\" fill=\"#231505\" stroke=\"#fbbf24\" stroke-width=\"1.6\"/>\n"
    ∷ "    <text x=\"778\" y=\"135\" fill=\"#fef3c7\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"12\" font-weight=\"700\" text-anchor=\"middle\">ker(f_Ext)</text>\n"
    ∷ "    <text x=\"778\" y=\"155\" fill=\"#fcd34d\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"9.8\" font-weight=\"700\" text-anchor=\"middle\">Stealth Premouse</text>\n"
    ∷ "    <circle cx=\"874\" cy=\"140\" r=\"20\" fill=\"#120a02\" stroke=\"#fbbf24\" stroke-width=\"1.3\" stroke-dasharray=\"4 3\"/>\n"
    ∷ "    <use xlink:href=\"#docked-premouse-emblem\" transform=\"translate(874,140) rotate(95)\"/>\n"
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
    -- Row 4: Cokernel Row (with dedicated Crimson Containment Chamber at (210, 578))
    ∷ "    <rect x=\"172\" y=\"544\" width=\"218\" height=\"68\" rx=\"9\" fill=\"#2a0613\" stroke=\"#f43f5e\" stroke-width=\"1.9\"/>\n"
    ∷ "    <circle cx=\"210\" cy=\"578\" r=\"23\" fill=\"#140309\" stroke=\"#fb7185\" stroke-width=\"1.3\" stroke-dasharray=\"4 3\"/>\n"
    ∷ "    <text x=\"312\" y=\"572\" fill=\"#fff1f2\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11.8\" font-weight=\"700\" text-anchor=\"middle\">coker(f_TCB) ≅ ℤ</text>\n"
    ∷ "    <text x=\"312\" y=\"593\" fill=\"#fda4af\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.2\" font-weight=\"700\" text-anchor=\"middle\">LOCKED: δ(4) = -8</text>\n"
    ∷ renderNodeBox "540" "573" "452" "551" "#091326" "#334155" "coker(f_Sys)"
    ∷ "    <text x=\"540\" y=\"592\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">System Quotient</text>\n"
    ∷ renderNodeBox "802" "573" "714" "551" "#091326" "#334155" "coker(f_Ext)"
    ∷ "    <text x=\"802\" y=\"592\" fill=\"#64748b\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\" text-anchor=\"middle\">Extension Quotient</text>\n"
    ∷ "  </g>\n\n"
    -- 7. Foreground Chase Layer: Fleeing Premouse + Pursuing Serpent `δ` + Coiling Lock Cage
    ∷ "  <g id=\"diagram-chase-actors\">\n"
    -- Fleeing Glowing Mini Woodin Mouse:
    -- Spawns at `ker(f_Ext)` (0.00..0.08), races along S-curve (0.08..0.75),
    -- and stays pinned inside `coker(f_TCB)` containment chamber (0.75..1.00)!
    ∷ "    <use xlink:href=\"#stealth-premouse\">\n"
    ∷ "      <animateMotion dur=\"8.0s\" repeatCount=\"indefinite\" rotate=\"auto\" calcMode=\"linear\"" ++s
      " keyTimes=\"0;0.08;0.21;0.36;0.49;0.64;0.75;1\" keyPoints=\"0;0;0.165;0.425;0.580;0.840;1;1\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </use>\n"
    -- 7 Overlapping Tapered Purple Serpent Segments forming a continuous undulating body
    ∷ renderSnakeVertebra "2.3" "#a855f7" "0.72" "0;0;0.057;0.317;0.472;0.732;0.891;0.891"
    ∷ renderSnakeVertebra "3.2" "#a855f7" "0.78" "0;0;0.064;0.324;0.479;0.739;0.898;0.898"
    ∷ renderSnakeVertebra "4.0" "#c084fc" "0.84" "0;0;0.072;0.332;0.487;0.747;0.906;0.906"
    ∷ renderSnakeVertebra "4.8" "#c084fc" "0.88" "0;0;0.081;0.341;0.496;0.756;0.915;0.915"
    ∷ renderSnakeVertebra "5.6" "#d946ef" "0.92" "0;0;0.091;0.351;0.506;0.766;0.925;0.925"
    ∷ renderSnakeVertebra "6.5" "#e879f9" "0.95" "0;0;0.102;0.362;0.517;0.777;0.936;0.936"
    ∷ renderSnakeVertebra "7.4" "#f0abfc" "0.98" "0;0;0.114;0.374;0.529;0.789;0.948;0.948"
    -- Minimalist Geometric Serpent Head `δ` pursuing directly behind the Mouse
    -- and halting poised at the edge of the crimson chamber (keyPoint 0.964)
    ∷ "    <use xlink:href=\"#snake-hunter-head\">\n"
    ∷ "      <animateMotion dur=\"8.0s\" repeatCount=\"indefinite\" rotate=\"auto\" calcMode=\"linear\"" ++s
      " keyTimes=\"0;0.10;0.24;0.38;0.52;0.66;0.78;1\" keyPoints=\"0;0;0.130;0.390;0.545;0.805;0.964;0.964\">\n"
    ∷ "        <mpath xlink:href=\"#snake-delta-path\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </use>\n"
    -- Coiling Purple-Crimson Serpent Capture Ring & Target Crosshair inside coker(f_TCB) (210, 578)
    -- Activates sharply during the capture hold window (t = 0.75..0.98 of the 8.0s cycle)
    ∷ "    <g id=\"capture-coil-lock\" filter=\"url(#glow-crimson)\">\n"
    ∷ "      <animate attributeName=\"opacity\" values=\"0;0;1;1;0\" keyTimes=\"0;0.73;0.77;0.97;1\" dur=\"8.0s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      <circle cx=\"210\" cy=\"578\" r=\"21\" fill=\"none\" stroke=\"#e879f9\" stroke-width=\"3.6\" stroke-dasharray=\"92 26\" stroke-linecap=\"round\">\n"
    ∷ "        <animateTransform attributeName=\"transform\" type=\"rotate\" from=\"0 210 578\" to=\"360 210 578\" dur=\"1.3s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      </circle>\n"
    ∷ "      <path d=\"M 184 560 L 184 552 L 192 552 M 236 560 L 236 552 L 228 552 M 184 596 L 184 604 L 192 604 M 236 596 L 236 604 L 228 604\" fill=\"none\" stroke=\"#fecdd3\" stroke-width=\"2.1\" stroke-linecap=\"round\"/>\n"
    ∷ "    </g>\n"
    ∷ "    <rect x=\"167\" y=\"539\" width=\"228\" height=\"78\" rx=\"11\" fill=\"none\" stroke=\"#fb7185\" stroke-width=\"2.2\" filter=\"url(#glow-crimson)\">\n"
    ∷ "      <animate attributeName=\"stroke-opacity\" values=\"0.22;0.22;1.0;0.45;1.0;0.22\" keyTimes=\"0;0.72;0.78;0.86;0.94;1\" dur=\"8.0s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </rect>\n"
    ∷ "  </g>\n\n"
    -- 8. Bottom Dual-Verdict Telemetry Bar
    ∷ "  <g id=\"footer-telemetry\">\n"
    ∷ "    <rect x=\"42\" y=\"636\" width=\"482\" height=\"36\" rx=\"6\" fill=\"#051e1c\" stroke=\"#14b8a6\" stroke-width=\"1.0\"/>\n"
    ∷ "    <text x=\"58\" y=\"658\" fill=\"#5eead4\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\">BENIGN (β = 0): δ(e) = 0  ⇒  Promotes to VerifiedMouse</text>\n"
    ∷ "    <rect x=\"544\" y=\"636\" width=\"498\" height=\"36\" rx=\"6\" fill=\"#250814\" stroke=\"#fb7185\" stroke-width=\"1.0\"/>\n"
    ∷ "    <text x=\"560\" y=\"658\" fill=\"#fda4af\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\">STEALTH BLEED (β ≠ 0): Snake δ Traps Mouse at coker(f_TCB)</text>\n"
    ∷ "  </g>\n"
    ∷ "</svg>\n"
    ∷ [] )

main : IO ⊤
main = writeSvgFile "assets/woodin-mouse-snake-chase.svg" svgDocument

{-# OPTIONS --guardedness #-}

--------------------------------------------------------------------------------
-- Render/GenerateBraiding.agda
-- Agda `--js` Telemetry Exhibit Generator for Woodin-Mouse (2LTT Micro-Kernel).
--
-- Generates `assets/woodin-mouse-dna-braiding.svg`:
--   1. Artin Braid B₂ 3D double helix with exponential amplitude decay A(t) -> 0
--      and depth-sorted z(t) = cos(ωt + φ₀) over/under knot crossings.
--   2. Step-indexed inverse system rungs (π_{n+1,n}) interlocked with discrete
--      base-2 Kummer carry ratchets (`binaryCarryCount`).
--   3. Dual minimalist geometric mice climbing via SVG SMIL `<animateMotion>`.
--   4. Sub-critical shield at κ = 16 (`freeze_below`) deterministically pruning
--      rogue proposal `crit = 8 < κ`.
--   5. Top Epistemic Horizon separating the verified Internal Boundary (n ≤ 1000)
--      from the External Bulk (`lim←` & `TransfinitePremouse` postulate).
--
-- Local compilation & execution:
--   agda --no-libraries --js -i agda/src --compile-dir=<dir> agda/src/Render/GenerateBraiding.agda
--   NODE_PATH=<dir> node <dir>/jAgda.Render.GenerateBraiding.js
--------------------------------------------------------------------------------

module Render.GenerateBraiding where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Float
open import Agda.Builtin.String using (String; primStringAppend)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.IO using (IO)
open import Agda.Builtin.Unit using (⊤)

--------------------------------------------------------------------------------
-- Minimal Pure Prelude Over Agda Builtins
--------------------------------------------------------------------------------

infixr 6 _++s_

_++s_ : String → String → String
_++s_ = primStringAppend

concatStr : List String → String
concatStr []       = ""
concatStr (s ∷ ss) = s ++s concatStr ss

mapList : {A B : Set} → (A → B) → List A → List B
mapList _ []       = []
mapList f (x ∷ xs) = f x ∷ mapList f xs

filterList : {A : Set} → (A → Bool) → List A → List A
filterList _ []       = []
filterList p (x ∷ xs) with p x
... | true  = x ∷ filterList p xs
... | false = filterList p xs

notBool : Bool → Bool
notBool true  = false
notBool false = true

if_then_else_ : {A : Set} → Bool → A → A → A
if true  then t else _ = t
if false then _ else f = f

-- Generates ascending indices [0, 1, ..., count - 1]
rangeAux : Nat → Nat → List Nat
rangeAux zero    _   = []
rangeAux (suc k) acc = acc ∷ rangeAux k (suc acc)

range : Nat → List Nat
range n = rangeAux n zero

--------------------------------------------------------------------------------
-- Discrete Base-2 Kummer Carry Ratchet (Mirrors Lean 4 `binaryCarryCount`)
--------------------------------------------------------------------------------

mod2 : Nat → Nat
mod2 zero          = zero
mod2 (suc zero)    = suc zero
mod2 (suc (suc n)) = mod2 n

div2 : Nat → Nat
div2 zero          = zero
div2 (suc zero)    = zero
div2 (suc (suc n)) = suc (div2 n)

binaryCarryCount : Nat → Nat → Nat → Nat → Nat
binaryCarryCount zero    _ _ _     = zero
binaryCarryCount (suc f) a b carry =
  let digitSum  = mod2 a + mod2 b + carry
      nextCarry = div2 digitSum
  in nextCarry + binaryCarryCount f (div2 a) (div2 b) nextCarry

--------------------------------------------------------------------------------
-- Floating-Point Arithmetic & JS FFI Formatting
--------------------------------------------------------------------------------

_+f_ : Float → Float → Float
_+f_ = primFloatPlus

_-f_ : Float → Float → Float
_-f_ = primFloatMinus

_*f_ : Float → Float → Float
_*f_ = primFloatTimes

_/f_ : Float → Float → Float
_/f_ = primFloatDiv

negf : Float → Float
negf = primFloatNegate

infixl 6 _+f_ _-f_
infixl 7 _*f_ _/f_

postulate
  fmt2         : Float → String
  showNatJS    : Nat → String
  writeSvgFile : String → String → IO ⊤

{-# COMPILE JS fmt2 = x => Number(x).toFixed(2) #-}
{-# COMPILE JS showNatJS = n => n.toString() #-}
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
-- 3D Double-Helix Parametric Geometry (Artin Braid B₂, t ∈ [0, 1])
--------------------------------------------------------------------------------

piF : Float
piF = 3.141592653589793

centerX : Float
centerX = 520.0

bottomY : Float
bottomY = 704.0

horizonY : Float
horizonY = 224.0

spanY : Float
spanY = bottomY -f horizonY

-- Phase angle θ(t) = 3.35π·t + 0.16π producing 3 alternating over/under crossings
thetaAt : Float → Float
thetaAt t = ((3.35 *f piF) *f t) +f (0.16 *f piF)

-- Exponentially damped amplitude A(t) = 158 · exp(-1.32·t) · (1 - t³) -> 0 at t = 1
ampAt : Float → Float
ampAt t =
  let envExp  = primFloatExp (negf (1.32 *f t))
      tCubed  = (t *f t) *f t
      horizon = 1.0 -f tCubed
  in (158.0 *f envExp) *f horizon

yAt : Float → Float
yAt t = bottomY -f (spanY *f t)

-- Mouse M (Cyan, ℵ₁ Condensation Strand) & Mouse N (Amber, ℵ₂ Forcing Strand, +π phase)
xMAt : Float → Float
xMAt t = centerX -f (ampAt t *f primFloatSin (thetaAt t))

zMAt : Float → Float
zMAt t = primFloatCos (thetaAt t)

xNAt : Float → Float
xNAt t = centerX +f (ampAt t *f primFloatSin (thetaAt t))

zNAt : Float → Float
zNAt t = negf (primFloatCos (thetaAt t))

--------------------------------------------------------------------------------
-- Segment Sampling & 3D Over/Under Depth Sorting
--------------------------------------------------------------------------------

data StrandId : Set where
  strandM : StrandId
  strandN : StrandId

record HelixSeg : Set where
  constructor mkSeg
  field
    segStrand : StrandId
    x1 y1     : Float
    x2 y2     : Float
    zMid      : Float

totalSteps : Nat
totalSteps = 96

totalStepsF : Float
totalStepsF = 96.0

tOfIndex : Nat → Float
tOfIndex idx = primNatToFloat idx /f totalStepsF

buildSegM : Nat → HelixSeg
buildSegM i =
  let t1 = tOfIndex i
      t2 = tOfIndex (suc i)
      tm = (t1 +f t2) /f 2.0
  in mkSeg strandM (xMAt t1) (yAt t1) (xMAt t2) (yAt t2) (zMAt tm)

buildSegN : Nat → HelixSeg
buildSegN i =
  let t1 = tOfIndex i
      t2 = tOfIndex (suc i)
      tm = (t1 +f t2) /f 2.0
  in mkSeg strandN (xNAt t1) (yAt t1) (xNAt t2) (yAt t2) (zNAt tm)

interleave : {A : Set} → List A → List A → List A
interleave []       ys = ys
interleave (x ∷ xs) ys = x ∷ interleave ys xs

allIndices : List Nat
allIndices = range totalSteps

allSegments : List HelixSeg
allSegments = interleave (mapList buildSegM allIndices) (mapList buildSegN allIndices)

isFrontSeg : HelixSeg → Bool
isFrontSeg s = notBool (primFloatLess (HelixSeg.zMid s) 0.0)

backSegments : List HelixSeg
backSegments = filterList (λ s → notBool (isFrontSeg s)) allSegments

frontSegments : List HelixSeg
frontSegments = filterList isFrontSeg allSegments

strandColor : StrandId → String
strandColor strandM = "#22d3ee"
strandColor strandN = "#fbbf24"

strandCoreColor : StrandId → String
strandCoreColor strandM = "#cffafe"
strandCoreColor strandN = "#fef3c7"

strandFilter : StrandId → String
strandFilter strandM = "url(#glow-cyan)"
strandFilter strandN = "url(#glow-amber)"

renderBackSeg : HelixSeg → String
renderBackSeg s =
  let col = strandColor (HelixSeg.segStrand s)
      c1  = " x1=\"" ++s fmt2 (HelixSeg.x1 s) ++s "\" y1=\"" ++s fmt2 (HelixSeg.y1 s) ++s "\""
      c2  = " x2=\"" ++s fmt2 (HelixSeg.x2 s) ++s "\" y2=\"" ++s fmt2 (HelixSeg.y2 s) ++s "\""
  in "    <line" ++s c1 ++s c2 ++s
     " stroke=\"" ++s col ++s "\" stroke-width=\"2.5\" stroke-opacity=\"0.42\" stroke-linecap=\"round\"/>\n"

-- Front segments paint a dark space occlusion sheath underneath to carve clean Artin B₂ knot crossings
renderFrontSeg : HelixSeg → String
renderFrontSeg s =
  let st   = HelixSeg.segStrand s
      col  = strandColor st
      core = strandCoreColor st
      flt  = strandFilter st
      c1   = " x1=\"" ++s fmt2 (HelixSeg.x1 s) ++s "\" y1=\"" ++s fmt2 (HelixSeg.y1 s) ++s "\""
      c2   = " x2=\"" ++s fmt2 (HelixSeg.x2 s) ++s "\" y2=\"" ++s fmt2 (HelixSeg.y2 s) ++s "\""
  in "    <line" ++s c1 ++s c2 ++s
     " stroke=\"#060b19\" stroke-width=\"9.2\" stroke-linecap=\"round\"/>\n" ++s
     "    <line" ++s c1 ++s c2 ++s
     " stroke=\"" ++s col ++s "\" stroke-width=\"3.9\" stroke-opacity=\"0.96\" stroke-linecap=\"round\" filter=\"" ++s flt ++s "\"/>\n" ++s
     "    <line" ++s c1 ++s c2 ++s
     " stroke=\"" ++s core ++s "\" stroke-width=\"1.25\" stroke-opacity=\"0.82\" stroke-linecap=\"round\"/>\n"

-- Continuous SVG motion paths for `<animateMotion>`
motionTailM : List Nat → String
motionTailM []       = ""
motionTailM (i ∷ is) =
  let t = tOfIndex (suc i)
  in " L " ++s fmt2 (xMAt t) ++s " " ++s fmt2 (yAt t) ++s motionTailM is

motionTailN : List Nat → String
motionTailN []       = ""
motionTailN (i ∷ is) =
  let t = tOfIndex (suc i)
  in " L " ++s fmt2 (xNAt t) ++s " " ++s fmt2 (yAt t) ++s motionTailN is

motionPathM : String
motionPathM = "M " ++s fmt2 (xMAt 0.0) ++s " " ++s fmt2 (yAt 0.0) ++s motionTailM allIndices

motionPathN : String
motionPathN = "M " ++s fmt2 (xNAt 0.0) ++s " " ++s fmt2 (yAt 0.0) ++s motionTailN allIndices

--------------------------------------------------------------------------------
-- Step-Indexed Rungs (π_{n+1,n}) & Kummer Carry Ratchet Nodes
--------------------------------------------------------------------------------

record RungSpec : Set where
  constructor mkRung
  field
    stepIdx  : Nat
    tPos     : Float
    opacity  : Float
    showNote : Bool

-- Positioned across the four open DNA anti-node lobes to avoid crossing occlusion
rungSpecs : List RungSpec
rungSpecs =
  mkRung 0 0.07 0.44 true  ∷
  mkRung 1 0.16 0.54 false ∷
  mkRung 2 0.34 0.64 true  ∷
  mkRung 3 0.46 0.74 false ∷
  mkRung 4 0.64 0.84 true  ∷
  mkRung 5 0.75 0.91 false ∷
  mkRung 6 0.89 0.98 true  ∷ []

renderRung : RungSpec → String
renderRung r =
  let n     = RungSpec.stepIdx r
      t     = RungSpec.tPos r
      op    = fmt2 (RungSpec.opacity r)
      xm    = xMAt t
      xn    = xNAt t
      y     = yAt t
      mx    = (xm +f xn) /f 2.0
      carry = binaryCarryCount 8 (19 + (11 * n)) (13 + (7 * n)) 0
      nStr  = showNatJS n
      n1Str = showNatJS (suc n)
      cStr  = showNatJS carry
      -- Diamond ratchet badge at rung midpoint
      dTop  = fmt2 (y -f 5.2)
      dBot  = fmt2 (y +f 5.2)
      dL    = fmt2 (mx -f 5.2)
      dR    = fmt2 (mx +f 5.2)
      pts   = fmt2 mx ++s "," ++s dTop ++s " " ++s dR ++s "," ++s fmt2 y ++s " " ++s
              fmt2 mx ++s "," ++s dBot ++s " " ++s dL ++s "," ++s fmt2 y
      -- Optional side telemetry callouts
      leftCallout =
        if RungSpec.showNote r
        then
          "    <line x1=\"288\" y1=\"" ++s fmt2 y ++s "\" x2=\"" ++s fmt2 (if primFloatLess xm xn then xm -f 10.0 else xn -f 10.0) ++s
          "\" y2=\"" ++s fmt2 y ++s "\" stroke=\"#38bdf8\" stroke-width=\"0.9\" stroke-opacity=\"0.34\" stroke-dasharray=\"3 3\"/>\n" ++s
          "    <text x=\"280\" y=\"" ++s fmt2 (y +f 3.5) ++s
          "\" fill=\"#93c5fd\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\" text-anchor=\"end\" opacity=\"" ++s op ++s "\">" ++s
          "B_" ++s nStr ++s " ←π_" ++s n1Str ++s "," ++s nStr ++s "— B_" ++s n1Str ++s "</text>\n"
        else ""
      rightCallout =
        if RungSpec.showNote r
        then
          "    <line x1=\"" ++s fmt2 (if primFloatLess xm xn then xn +f 10.0 else xm +f 10.0) ++s "\" y1=\"" ++s fmt2 y ++s
          "\" x2=\"752\" y2=\"" ++s fmt2 y ++s "\" stroke=\"#fbbf24\" stroke-width=\"0.9\" stroke-opacity=\"0.34\" stroke-dasharray=\"3 3\"/>\n" ++s
          "    <text x=\"760\" y=\"" ++s fmt2 (y +f 3.5) ++s
          "\" fill=\"#fde68a\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\" opacity=\"" ++s op ++s "\">" ++s
          "n=" ++s nStr ++s " · Kummer carry=" ++s cStr ++s "</text>\n"
        else ""
  in "    <line x1=\"" ++s fmt2 xm ++s "\" y1=\"" ++s fmt2 y ++s
     "\" x2=\"" ++s fmt2 xn ++s "\" y2=\"" ++s fmt2 y ++s
     "\" stroke=\"url(#rung-grad)\" stroke-width=\"2.1\" stroke-opacity=\"" ++s op ++s "\" stroke-dasharray=\"5 3\"/>\n" ++s
     "    <circle cx=\"" ++s fmt2 xm ++s "\" cy=\"" ++s fmt2 y ++s "\" r=\"3.1\" fill=\"#22d3ee\" opacity=\"" ++s op ++s "\"/>\n" ++s
     "    <circle cx=\"" ++s fmt2 xn ++s "\" cy=\"" ++s fmt2 y ++s "\" r=\"3.1\" fill=\"#fbbf24\" opacity=\"" ++s op ++s "\"/>\n" ++s
     "    <polygon points=\"" ++s pts ++s "\" fill=\"#0f172a\" stroke=\"#a5f3fc\" stroke-width=\"1.3\" opacity=\"" ++s op ++s "\"/>\n" ++s
     leftCallout ++s rightCallout

--------------------------------------------------------------------------------
-- Background Telemetry Grid Lines
--------------------------------------------------------------------------------

renderGridH : Nat → String
renderGridH idx =
  let y = 80.0 +f (primNatToFloat idx *f 64.0)
  in "    <line x1=\"44\" y1=\"" ++s fmt2 y ++s "\" x2=\"996\" y2=\"" ++s fmt2 y ++s
     "\" stroke=\"#172546\" stroke-width=\"0.75\" stroke-opacity=\"0.52\"/>\n"

renderGridV : Nat → String
renderGridV idx =
  let x = 68.0 +f (primNatToFloat idx *f 75.33)
  in "    <line x1=\"" ++s fmt2 x ++s "\" y1=\"80\" x2=\"" ++s fmt2 x ++s "\" y2=\"848\"" ++s
     " stroke=\"#172546\" stroke-width=\"0.75\" stroke-opacity=\"0.42\"/>\n"

--------------------------------------------------------------------------------
-- Complete Animated Dark-Space SVG Assembly
--------------------------------------------------------------------------------

svgDocument : String
svgDocument =
  concatStr
    ( "<svg xmlns=\"http://www.w3.org/2000/svg\" xmlns:xlink=\"http://www.w3.org/1999/xlink\" viewBox=\"0 0 1040 880\" width=\"1040\" height=\"880\" role=\"img\" aria-label=\"Woodin-Mouse 2LTT Dual-Mouse DNA Braiding and Epistemic Horizon Telemetry\">\n"
    ∷ "  <defs>\n"
    ∷ "    <linearGradient id=\"bg-space\" x1=\"0%\" y1=\"0%\" x2=\"0%\" y2=\"100%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#050816\"/>\n"
    ∷ "      <stop offset=\"52%\" stop-color=\"#070d20\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#040610\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <radialGradient id=\"bulk-halo\" cx=\"50%\" cy=\"48%\" r=\"55%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#4338ca\" stop-opacity=\"0.34\"/>\n"
    ∷ "      <stop offset=\"65%\" stop-color=\"#1e1b4b\" stop-opacity=\"0.14\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#050816\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <radialGradient id=\"nexus-glow\" cx=\"50%\" cy=\"50%\" r=\"50%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#ffffff\" stop-opacity=\"0.98\"/>\n"
    ∷ "      <stop offset=\"38%\" stop-color=\"#38bdf8\" stop-opacity=\"0.72\"/>\n"
    ∷ "      <stop offset=\"72%\" stop-color=\"#fbbf24\" stop-opacity=\"0.28\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#050816\" stop-opacity=\"0.0\"/>\n"
    ∷ "    </radialGradient>\n"
    ∷ "    <linearGradient id=\"rung-grad\" x1=\"0%\" y1=\"0%\" x2=\"100%\" y2=\"0%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#22d3ee\"/>\n"
    ∷ "      <stop offset=\"50%\" stop-color=\"#e2e8f0\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#fbbf24\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <linearGradient id=\"horizon-grad\" x1=\"0%\" y1=\"0%\" x2=\"100%\" y2=\"0%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#0ea5e9\" stop-opacity=\"0.12\"/>\n"
    ∷ "      <stop offset=\"22%\" stop-color=\"#22d3ee\" stop-opacity=\"0.92\"/>\n"
    ∷ "      <stop offset=\"50%\" stop-color=\"#ffffff\" stop-opacity=\"1.0\"/>\n"
    ∷ "      <stop offset=\"78%\" stop-color=\"#fbbf24\" stop-opacity=\"0.92\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#f59e0b\" stop-opacity=\"0.12\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <linearGradient id=\"shield-grad\" x1=\"0%\" y1=\"0%\" x2=\"100%\" y2=\"0%\">\n"
    ∷ "      <stop offset=\"0%\" stop-color=\"#0d9488\" stop-opacity=\"0.10\"/>\n"
    ∷ "      <stop offset=\"20%\" stop-color=\"#14b8a6\" stop-opacity=\"0.92\"/>\n"
    ∷ "      <stop offset=\"50%\" stop-color=\"#5eead4\" stop-opacity=\"1.0\"/>\n"
    ∷ "      <stop offset=\"80%\" stop-color=\"#14b8a6\" stop-opacity=\"0.92\"/>\n"
    ∷ "      <stop offset=\"100%\" stop-color=\"#0d9488\" stop-opacity=\"0.10\"/>\n"
    ∷ "    </linearGradient>\n"
    ∷ "    <filter id=\"glow-cyan\" x=\"-35%\" y=\"-35%\" width=\"170%\" height=\"170%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"3.6\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-amber\" x=\"-35%\" y=\"-35%\" width=\"170%\" height=\"170%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"3.6\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    ∷ "    <filter id=\"glow-crimson\" x=\"-40%\" y=\"-40%\" width=\"180%\" height=\"180%\">\n"
    ∷ "      <feGaussianBlur stdDeviation=\"4.2\" result=\"blur\"/>\n"
    ∷ "      <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "    </filter>\n"
    -- Motion trajectories for the two climbing geometric mice
    ∷ "    <path id=\"strand-M-motion\" d=\"" ++s motionPathM ++s "\"/>\n"
    ∷ "    <path id=\"strand-N-motion\" d=\"" ++s motionPathN ++s "\"/>\n"
    -- Minimalist Geometric Mouse M (Cyan, oriented along +X for rotate='auto')
    ∷ "    <g id=\"mouse-cyan\" filter=\"url(#glow-cyan)\">\n"
    ∷ "      <path d=\"M -11 0 Q -18 -4.0 -23 1.8\" fill=\"none\" stroke=\"#67e8f9\" stroke-width=\"1.6\" stroke-linecap=\"round\"/>\n"
    ∷ "      <circle cx=\"2.8\" cy=\"-6.0\" r=\"3.3\" fill=\"#083344\" stroke=\"#67e8f9\" stroke-width=\"1.4\"/>\n"
    ∷ "      <circle cx=\"2.8\" cy=\"6.0\" r=\"3.3\" fill=\"#083344\" stroke=\"#67e8f9\" stroke-width=\"1.4\"/>\n"
    ∷ "      <path d=\"M 11.5 0 C 11.5 -4.6 3.5 -6.6 -5.5 -4.8 C -9.8 -3.9 -11.5 -2.0 -11.5 0 C -11.5 2.0 -9.8 3.9 -5.5 4.8 C 3.5 6.6 11.5 4.6 11.5 0 Z\" fill=\"#06b6d4\" stroke=\"#ecfeff\" stroke-width=\"1.3\"/>\n"
    ∷ "      <circle cx=\"6.6\" cy=\"-2.0\" r=\"1.05\" fill=\"#ffffff\"/>\n"
    ∷ "      <circle cx=\"6.6\" cy=\"2.0\" r=\"1.05\" fill=\"#ffffff\"/>\n"
    ∷ "      <circle cx=\"11.8\" cy=\"0\" r=\"1.5\" fill=\"#ffffff\"/>\n"
    ∷ "    </g>\n"
    -- Minimalist Geometric Mouse N (Amber-Gold, oriented along +X for rotate='auto')
    ∷ "    <g id=\"mouse-amber\" filter=\"url(#glow-amber)\">\n"
    ∷ "      <path d=\"M -11 0 Q -18 4.0 -23 -1.8\" fill=\"none\" stroke=\"#fde68a\" stroke-width=\"1.6\" stroke-linecap=\"round\"/>\n"
    ∷ "      <circle cx=\"2.8\" cy=\"-6.0\" r=\"3.3\" fill=\"#451a03\" stroke=\"#fde68a\" stroke-width=\"1.4\"/>\n"
    ∷ "      <circle cx=\"2.8\" cy=\"6.0\" r=\"3.3\" fill=\"#451a03\" stroke=\"#fde68a\" stroke-width=\"1.4\"/>\n"
    ∷ "      <path d=\"M 11.5 0 C 11.5 -4.6 3.5 -6.6 -5.5 -4.8 C -9.8 -3.9 -11.5 -2.0 -11.5 0 C -11.5 2.0 -9.8 3.9 -5.5 4.8 C 3.5 6.6 11.5 4.6 11.5 0 Z\" fill=\"#f59e0b\" stroke=\"#fffbeb\" stroke-width=\"1.3\"/>\n"
    ∷ "      <circle cx=\"6.6\" cy=\"-2.0\" r=\"1.05\" fill=\"#ffffff\"/>\n"
    ∷ "      <circle cx=\"6.6\" cy=\"2.0\" r=\"1.05\" fill=\"#ffffff\"/>\n"
    ∷ "      <circle cx=\"11.8\" cy=\"0\" r=\"1.5\" fill=\"#ffffff\"/>\n"
    ∷ "    </g>\n"
    ∷ "  </defs>\n\n"
    -- 1. Deep-Space Background & Telemetry Grid
    ∷ "  <rect width=\"1040\" height=\"880\" fill=\"url(#bg-space)\"/>\n"
    ∷ "  <rect x=\"20\" y=\"16\" width=\"1000\" height=\"848\" rx=\"12\" fill=\"none\" stroke=\"#1e3a5f\" stroke-width=\"1.2\" stroke-opacity=\"0.65\"/>\n"
    ∷ "  <g id=\"telemetry-grid\">\n"
    ∷ concatStr (mapList renderGridH (range 13))
    ∷ concatStr (mapList renderGridV (range 13))
    ∷ "    <line x1=\"520\" y1=\"224\" x2=\"520\" y2=\"704\" stroke=\"#334155\" stroke-width=\"1.0\" stroke-dasharray=\"4 6\" stroke-opacity=\"0.55\"/>\n"
    ∷ "  </g>\n\n"
    -- 2. Top Telemetry Title Header
    ∷ "  <g id=\"header-hud\">\n"
    ∷ "    <text x=\"44\" y=\"46\" fill=\"#f1f5f9\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"15\" font-weight=\"700\" letter-spacing=\"1.4\">WOODIN-MOUSE :: 2LTT CO-ITERATION &amp; EPISTEMIC HORIZON</text>\n"
    ∷ "    <text x=\"44\" y=\"65\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\">Artin Braid B₂ Co-Iteration  ·  Step-Indexed Inverse System (πₙ₊₁,ₙ)  ·  Compiled via Agda --js</text>\n"
    ∷ "    <rect x=\"778\" y=\"28\" width=\"218\" height=\"34\" rx=\"6\" fill=\"#09152b\" stroke=\"#22d3ee\" stroke-width=\"1.1\" stroke-opacity=\"0.75\"/>\n"
    ∷ "    <circle cx=\"796\" cy=\"45\" r=\"4.5\" fill=\"#34d399\">\n"
    ∷ "      <animate attributeName=\"opacity\" values=\"1.0;0.35;1.0\" dur=\"2.2s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </circle>\n"
    ∷ "    <text x=\"810\" y=\"49\" fill=\"#a7f3d0\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11.5\" font-weight=\"700\">KERNEL: Ω-VALID | 0 SORRY</text>\n"
    ∷ "  </g>\n\n"
    -- 3. External Bulk Zone (Above Epistemic Horizon y = 84..216)
    ∷ "  <g id=\"external-bulk\">\n"
    ∷ "    <rect x=\"68\" y=\"84\" width=\"904\" height=\"128\" rx=\"8\" fill=\"url(#bulk-halo)\" stroke=\"#818cf8\" stroke-width=\"1.15\" stroke-dasharray=\"7 5\" stroke-opacity=\"0.65\"/>\n"
    ∷ "    <ellipse cx=\"520\" cy=\"166\" rx=\"210\" ry=\"34\" fill=\"none\" stroke=\"#818cf8\" stroke-width=\"1.1\" stroke-dasharray=\"5 5\" stroke-opacity=\"0.48\">\n"
    ∷ "      <animate attributeName=\"stroke-opacity\" values=\"0.26;0.64;0.26\" dur=\"4.6s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </ellipse>\n"
    ∷ "    <ellipse cx=\"520\" cy=\"166\" rx=\"126\" ry=\"20\" fill=\"none\" stroke=\"#a5b4fc\" stroke-width=\"1.1\" stroke-dasharray=\"4 4\" stroke-opacity=\"0.62\">\n"
    ∷ "      <animate attributeName=\"stroke-opacity\" values=\"0.64;0.28;0.64\" dur=\"4.6s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </ellipse>\n"
    ∷ "    <line x1=\"520\" y1=\"224\" x2=\"520\" y2=\"174\" stroke=\"#a5b4fc\" stroke-width=\"1.2\" stroke-dasharray=\"3 4\" stroke-opacity=\"0.55\"/>\n"
    ∷ "    <text x=\"520\" y=\"107\" fill=\"#e0e7ff\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"12.5\" font-weight=\"700\" text-anchor=\"middle\" letter-spacing=\"1.1\">EXTERNAL BULK :: 2LTT FIBRANT ∞-GROUPOID FRONTIER (BEYOND HORIZON)</text>\n"
    ∷ "    <text x=\"520\" y=\"126\" fill=\"#a5b4fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\" text-anchor=\"middle\">Inverse Limit (lim← Bₙ) &amp; TransfinitePremouse Postulate  ·  No Free Lift Across n = 1000</text>\n"
    ∷ "    <text x=\"520\" y=\"170\" fill=\"#c7d2fe\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\" text-anchor=\"middle\">CausaSuiEquilibrium  (Univalence Path ContinuumPath = ua ContinuumEquiv)</text>\n"
    ∷ "  </g>\n\n"
    -- 4. Epistemic Horizon Cut Plane (y = 224)
    ∷ "  <g id=\"epistemic-horizon\">\n"
    ∷ "    <line x1=\"68\" y1=\"224\" x2=\"972\" y2=\"224\" stroke=\"url(#horizon-grad)\" stroke-width=\"3.2\" filter=\"url(#glow-cyan)\"/>\n"
    ∷ "    <rect x=\"72\" y=\"232\" width=\"346\" height=\"24\" rx=\"4\" fill=\"#081428\" stroke=\"#38bdf8\" stroke-width=\"0.9\" stroke-opacity=\"0.75\"/>\n"
    ∷ "    <text x=\"84\" y=\"248\" fill=\"#7dd3fc\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.8\" font-weight=\"700\">EPISTEMIC HORIZON [INTERNAL BOUNDARY: n ≤ 1000]</text>\n"
    ∷ "    <rect x=\"668\" y=\"232\" width=\"300\" height=\"24\" rx=\"4\" fill=\"#081428\" stroke=\"#fbbf24\" stroke-width=\"0.9\" stroke-opacity=\"0.8\"/>\n"
    ∷ "    <text x=\"956\" y=\"248\" fill=\"#fde047\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\" font-weight=\"700\" text-anchor=\"end\">MERGE: rank = 97 | wf = true | Ω-VALID</text>\n"
    ∷ "  </g>\n\n"
    -- 5. Strand Column Legends
    ∷ "  <g id=\"strand-legends\">\n"
    ∷ "    <rect x=\"72\" y=\"314\" width=\"214\" height=\"42\" rx=\"6\" fill=\"#071529\" stroke=\"#22d3ee\" stroke-width=\"1.0\" stroke-opacity=\"0.65\"/>\n"
    ∷ "    <circle cx=\"88\" cy=\"328\" r=\"4.5\" fill=\"#22d3ee\"/>\n"
    ∷ "    <text x=\"100\" y=\"332\" fill=\"#67e8f9\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\" font-weight=\"700\">MOUSE M  (ℵ₁ Condensation)</text>\n"
    ∷ "    <text x=\"84\" y=\"348\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\">Restriction Maps πₙ₊₁,ₙ Coherent</text>\n"
    ∷ "    <rect x=\"754\" y=\"314\" width=\"214\" height=\"42\" rx=\"6\" fill=\"#1a1207\" stroke=\"#fbbf24\" stroke-width=\"1.0\" stroke-opacity=\"0.65\"/>\n"
    ∷ "    <circle cx=\"770\" cy=\"328\" r=\"4.5\" fill=\"#fbbf24\"/>\n"
    ∷ "    <text x=\"782\" y=\"332\" fill=\"#fcd34d\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11\" font-weight=\"700\">MOUSE N  (ℵ₂ Forcing)</text>\n"
    ∷ "    <text x=\"766\" y=\"348\" fill=\"#94a3b8\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10\">Kummer Binary Carry Ratchet</text>\n"
    ∷ "  </g>\n\n"
    -- 6. True 3D Depth-Sorted Braided DNA Double Helix: Back -> Rungs -> Front
    ∷ "  <g id=\"helix-back-layer\">\n"
    ∷ concatStr (mapList renderBackSeg backSegments)
    ∷ "  </g>\n\n"
    ∷ "  <g id=\"step-indexed-rungs\">\n"
    ∷ concatStr (mapList renderRung rungSpecs)
    ∷ "  </g>\n\n"
    ∷ "  <g id=\"helix-front-layer\">\n"
    ∷ concatStr (mapList renderFrontSeg frontSegments)
    ∷ "  </g>\n\n"
    -- 7. Convergence Nexus Beacon at (520, 224)
    ∷ "  <g id=\"horizon-nexus\">\n"
    ∷ "    <circle cx=\"520\" cy=\"224\" r=\"26\" fill=\"url(#nexus-glow)\"/>\n"
    ∷ "    <circle cx=\"520\" cy=\"224\" r=\"7\" fill=\"none\" stroke=\"#e0f2fe\" stroke-width=\"1.8\">\n"
    ∷ "      <animate attributeName=\"r\" values=\"6;26;6\" dur=\"3.6s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      <animate attributeName=\"stroke-opacity\" values=\"0.95;0.05;0.95\" dur=\"3.6s\" repeatCount=\"indefinite\"/>\n"
    ∷ "    </circle>\n"
    ∷ "    <circle cx=\"520\" cy=\"224\" r=\"5.2\" fill=\"#ffffff\" filter=\"url(#glow-cyan)\"/>\n"
    ∷ "  </g>\n\n"
    -- 8. Animated Geometric Mice Climbing Both Strands Synchronously
    ∷ "  <g id=\"climbing-mice\">\n"
    ∷ "    <use xlink:href=\"#mouse-cyan\">\n"
    ∷ "      <animateMotion dur=\"7.2s\" repeatCount=\"indefinite\" rotate=\"auto\" keyPoints=\"0;1\" keyTimes=\"0;1\" calcMode=\"spline\" keySplines=\"0.32 0 0.24 1\">\n"
    ∷ "        <mpath xlink:href=\"#strand-M-motion\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </use>\n"
    ∷ "    <use xlink:href=\"#mouse-amber\">\n"
    ∷ "      <animateMotion dur=\"7.2s\" repeatCount=\"indefinite\" rotate=\"auto\" keyPoints=\"0;1\" keyTimes=\"0;1\" calcMode=\"spline\" keySplines=\"0.32 0 0.24 1\">\n"
    ∷ "        <mpath xlink:href=\"#strand-N-motion\"/>\n"
    ∷ "      </animateMotion>\n"
    ∷ "    </use>\n"
    ∷ "  </g>\n\n"
    -- 9. Bottom Critical-Point Shield (κ = 16) & Rogue Sub-Critical Pruning Animation
    ∷ "  <g id=\"critical-point-shield\">\n"
    ∷ "    <rect x=\"68\" y=\"712\" width=\"904\" height=\"136\" rx=\"8\" fill=\"#060d1d\" fill-opacity=\"0.78\" stroke=\"#1e293b\" stroke-width=\"1.0\"/>\n"
    ∷ "    <line x1=\"96\" y1=\"704\" x2=\"944\" y2=\"704\" stroke=\"url(#shield-grad)\" stroke-width=\"4.2\" filter=\"url(#glow-cyan)\"/>\n"
    ∷ "    <line x1=\"136\" y1=\"710\" x2=\"904\" y2=\"710\" stroke=\"#2dd4bf\" stroke-width=\"1.1\" stroke-dasharray=\"8 4\" stroke-opacity=\"0.7\"/>\n"
    -- Launch anchor pads at t = 0
    ∷ "    <circle cx=\"" ++s fmt2 (xMAt 0.0) ++s "\" cy=\"704\" r=\"5.5\" fill=\"#083344\" stroke=\"#22d3ee\" stroke-width=\"2.0\"/>\n"
    ∷ "    <circle cx=\"" ++s fmt2 (xNAt 0.0) ++s "\" cy=\"704\" r=\"5.5\" fill=\"#451a03\" stroke=\"#fbbf24\" stroke-width=\"2.0\"/>\n"
    ∷ "    <rect x=\"546\" y=\"722\" width=\"412\" height=\"46\" rx=\"6\" fill=\"#041f24\" stroke=\"#2dd4bf\" stroke-width=\"1.1\" stroke-opacity=\"0.85\"/>\n"
    ∷ "    <text x=\"560\" y=\"741\" fill=\"#5eead4\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11.5\" font-weight=\"700\">CRITICAL POINT SHIELD :: κ = 16 (freeze_below)</text>\n"
    ∷ "    <text x=\"560\" y=\"759\" fill=\"#99f6e4\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.5\">Immutable Ground Strata: ∀ α &lt; 16, j(α) = α  |  Ticks ≤ 1000</text>\n"
    -- Rogue sub-critical branch (crit = 8 < κ = 16) hitting shield and flashing/dissolving
    ∷ "    <g id=\"rogue-subcritical-branch\" filter=\"url(#glow-crimson)\">\n"
    ∷ "      <path d=\"M 218 832 C 258 808 320 762 368 709\" fill=\"none\" stroke=\"#f43f5e\" stroke-width=\"3.2\" stroke-dasharray=\"7 5\" stroke-linecap=\"round\">\n"
    ∷ "        <animate attributeName=\"stroke-dashoffset\" values=\"24;0\" dur=\"0.9s\" repeatCount=\"indefinite\"/>\n"
    ∷ "        <animate attributeName=\"opacity\" values=\"0.20;0.96;0.30;0.90;0.08;0.20\" dur=\"3.0s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      </path>\n"
    ∷ "      <circle cx=\"218\" cy=\"832\" r=\"4.2\" fill=\"#fb7185\"/>\n"
    ∷ "      <circle cx=\"368\" cy=\"707\" r=\"7\" fill=\"none\" stroke=\"#fda4af\" stroke-width=\"2.0\">\n"
    ∷ "        <animate attributeName=\"r\" values=\"4;20;24\" dur=\"1.5s\" repeatCount=\"indefinite\"/>\n"
    ∷ "        <animate attributeName=\"opacity\" values=\"0.95;0.35;0.0\" dur=\"1.5s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      </circle>\n"
    ∷ "      <path d=\"M 361 700 L 375 714 M 375 700 L 361 714\" stroke=\"#fecdd3\" stroke-width=\"2.4\" stroke-linecap=\"round\">\n"
    ∷ "        <animate attributeName=\"opacity\" values=\"0.15;1.0;0.25;0.95;0.10\" dur=\"1.5s\" repeatCount=\"indefinite\"/>\n"
    ∷ "      </path>\n"
    ∷ "    </g>\n"
    ∷ "    <rect x=\"84\" y=\"774\" width=\"446\" height=\"58\" rx=\"6\" fill=\"#230712\" fill-opacity=\"0.88\" stroke=\"#fb7185\" stroke-width=\"1.1\" stroke-opacity=\"0.85\"/>\n"
    ∷ "    <text x=\"98\" y=\"795\" fill=\"#fda4af\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"11.2\" font-weight=\"700\">ROGUE SUB-CRITICAL PROPOSAL :: crit = 8 &lt; κ = 16</text>\n"
    ∷ "    <text x=\"98\" y=\"813\" fill=\"#fecdd3\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"10.3\">Deterministically Pruned at Shield  ·  step M E = none</text>\n"
    ∷ "    <text x=\"98\" y=\"827\" fill=\"#f43f5e\" font-family=\"'JetBrains Mono', Consolas, monospace\" font-size=\"9.8\">Verified Theorem: sub_critical_proposal_pruned (0 sorry)</text>\n"
    ∷ "  </g>\n"
    ∷ "</svg>\n"
    ∷ [] )

--------------------------------------------------------------------------------
-- Executable Entry Point (`agda --js` -> Node.js)
--------------------------------------------------------------------------------

main : IO ⊤
main = writeSvgFile "assets/woodin-mouse-dna-braiding.svg" svgDocument

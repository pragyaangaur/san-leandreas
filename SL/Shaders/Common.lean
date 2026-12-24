import SL.Engine.Shade
/-! # Shared shader code: frame data, noise, packing, sky -/
set_option linter.constructorNameAsVariable false
namespace Sh

/-- Everything that stays the same during one frame. The order here is the memory layout that `SL.Render` writes. -/
def frameFields : List (Ty × String) :=
  [(.m4, "uVP"), (.m4, "uVPn"), (.m4, "uPrevVP"), (.m4, "uInvVP"), (.m4, "uView"), (.m4, "uSM0"), (.m4, "uSM1"), (.m4, "uSM2"), (.m4, "uSM3"),
   (.v4, "uCam"), (.v4, "uSun"), (.v4, "uSunCol"), (.v4, "uRes"), (.v4, "uMisc"), (.v4, "uWx"), (.v4, "uSplit"), (.v4, "uJit"), (.v4, "uAmb"), (.v4, "uPlayer")]
def frameBlock : Def := .mk "Frame" ("layout(std140) uniform Frame {\n" ++ String.join (frameFields.map fun (t, n) => s!"  {t.glsl} {n};\n") ++ "};\n") #[]
def fr {t : Ty} (n : String) : E t := { s := n, d := #[frameBlock] }

def uVP : E .m4 := fr "uVP"
def uVPn : E .m4 := fr "uVPn"
def uPrevVP : E .m4 := fr "uPrevVP"
def uInvVP : E .m4 := fr "uInvVP"
def uView : E .m4 := fr "uView"
def camPos : E .v3 := (fr "uCam" : E .v4).xyz
def time : E .f := (fr "uCam" : E .v4).w
def sunDir : E .v3 := (fr "uSun" : E .v4).xyz
/-- 1 at night and 0 by day -/
def night : E .f := (fr "uSun" : E .v4).w
def sunCol : E .v3 := (fr "uSunCol" : E .v4).xyz
def res : E .v4 := fr "uRes"
def frameNo : E .f := (fr "uMisc" : E .v4).z
def rain : E .f := (fr "uWx" : E .v4).x
def wet : E .f := (fr "uWx" : E .v4).y
def cover : E .f := (fr "uWx" : E .v4).z
def wind : E .f := (fr "uWx" : E .v4).w
def uSplit : E .v4 := fr "uSplit"
def ambCol : E .v3 := (fr "uAmb" : E .v4).xyz
def PI : E .f := 3.14159265

def hash11 : Fn1 .f .f := fn1 "hash11" fun p => do
  let q ← v <| fract (p * 0.1031)
  q *≔ q + 33.33
  q *≔ q + q
  return fract q
def hash21 : Fn1 .v2 .f := fn1 "hash21" fun p => do
  let q ← v <| fract (p.xyx * 0.1031)
  q +≔ dot q (q.yzx + 33.33)
  return fract ((q.x + q.y) * q.z)
def hash31 : Fn1 .v3 .f := fn1 "hash31" fun p => do
  let q ← v <| fract (p * 0.1031)
  q +≔ dot q (q.zxy + 31.32)
  return fract ((q.x + q.y) * q.z)
def hash22 : Fn1 .v2 .v2 := fn1 "hash22" fun p => do
  let q ← v <| fract (p.xyx * vec3 0.1031 0.1030 0.0973)
  q +≔ dot q (q.yzx + 33.33)
  return fract ((q.xx + q.yz) * (sw "zy" q))
/-- Interleaved gradient noise that moves every frame, so that temporal filtering can average it. -/
def ign : Fn1 .v2 .f := fn1 "ign" fun p => do
  let q ← v <| p + 5.588238 * mod frameNo 64
  return fract (52.9829189 * fract (dot q (vec2 0.06711056 0.00583715)))

def noise2 : Fn1 .v2 .f := fn1 "noise2" fun p => do
  let i ← v <| floor p
  let f ← v <| fract p
  f ≔ f * f * (3.0 - 2.0 * f)
  return mix (mix (hash21 i) (hash21 (i + vec2 1 0)) f.x) (mix (hash21 (i + vec2 0 1)) (hash21 (i + vec2 1 1)) f.x) f.y
def fbm2 : Fn1 .v2 .f := fn1 "fbm2" fun p => do
  return 0.5 * noise2 p + 0.25 * noise2 (p * 2.03 + 17.1) + 0.125 * noise2 (p * 4.11 + 3.7) + 0.0625 * noise2 (p * 8.17 + 9.2)
def noise3 : Fn1 .v3 .f := fn1 "noise3" fun p => do
  let i ← v <| floor p
  let f ← v <| fract p
  f ≔ f * f * (3.0 - 2.0 * f)
  let a ← v <| mix (mix (hash31 i) (hash31 (i + vec3 1 0 0)) f.x) (mix (hash31 (i + vec3 0 1 0)) (hash31 (i + vec3 1 1 0)) f.x) f.y
  let b ← v <| mix (mix (hash31 (i + vec3 0 0 1)) (hash31 (i + vec3 1 0 1)) f.x) (mix (hash31 (i + vec3 0 1 1)) (hash31 (i + vec3 1 1 1)) f.x) f.y
  return mix a b f.z

/-! Unit vectors on an octahedron use two numbers. -/
def octE : Fn1 .v3 .v2 := fn1 "octE" fun n => do
  let p ← v <| n.xy / (abs n.x + abs n.y + abs n.z)
  return sel (n.z <. 0) ((1.0 - abs p.yx) * (sel (p.x <. 0) (vec2 (-1) 0) (vec2 1 0) + sel (p.y <. 0) (vec2 0 (-1)) (vec2 0 1))) p
def octD : Fn1 .v2 .v3 := fn1 "octD" fun p => do
  let n ← v <| vec3 p.x p.y (1.0 - abs p.x - abs p.y)
  let t ← v <| max (-n.z) 0
  n ≔ vec3 (n.x + sel (n.x <. 0) t (-t)) (n.y + sel (n.y <. 0) t (-t)) n.z
  return normalize n

def lum : Fn1 .v3 .f := fn1 "lum" fun c => return dot c (vec3 0.2126 0.7152 0.0722)

/-- World position from screen coordinates and depth. -/
def worldAt : Fn2 .v2 .f .v3 := fn2 "worldAt" fun uv d => do
  let p ← v <| uInvVP * v3w (v2z uv d * 2.0 - 1.0) 1
  return p.xyz / p.w

/-! ## The sky dome: an equal area map of all directions down to a little below the horizon -/
def domeUV : Fn1 .v3 .v2 := fn1 "domeUV" fun d => do
  let q ← v <| normalize (vec3 d.x (max d.y (-0.02)) d.z)
  return q.xz / sqrt (1.0 + q.y) * 0.47 + 0.5
def domeDir : Fn1 .v2 .v3 := fn1 "domeDir" fun uv => do
  let p ← v <| (uv - 0.5) / 0.47
  let r2 ← v <| min (dot p p) 1.9
  let y ← v <| 1.0 - r2
  return vec3 (p.x * sqrt (2.0 - r2)) y (p.y * sqrt (2.0 - r2))

def tDome : E .s2 := samp "tDome"
def dome : Fn2 .v3 .f .v4 := fn2 "dome" fun d l => do
  return texL tDome (domeUV d) l

/-- Light that reaches a surface from the reflected direction, with a rough skyline in front of the horizon. -/
def envSpec : Fn3 .v3 .f .f .v3 := fn3 "envSpec" fun r rough h => do
  let c ← v <| (dome r (rough * 7.0)).xyz
  let g ← v <| ambCol * vec3 0.2 0.19 0.18
  let up ← v <| smooth (-0.12 - rough * 0.4) (0.1 + rough * 0.4) r.y
  let block ← v <| mix 0.38 1 (smooth 0 0.42 (r.y + h / 160.0))
  return mix g (c * block) up

/-! ## Reflection model -/
def dGGX : Fn2 .f .f .f := fn2 "dGGX" fun nh a => do
  let a2 ← v <| a * a
  let d ← v <| nh * nh * (a2 - 1.0) + 1.0
  return a2 / (3.14159 * d * d + 0.0000001)
def vSmith : Fn3 .f .f .f .f := fn3 "vSmith" fun nv nl a => do
  let k ← v <| a * 0.5
  return 0.25 / ((nv * (1.0 - k) + k) * (nl * (1.0 - k) + k))
/-- Split sum fit after Karis for environment light. -/
def envBRDF : Fn3 .v3 .f .f .v3 := fn3 "envBRDF" fun f0 rough nv => do
  let r ← v <| rough * vec4 (-1.0) (-0.0275) (-0.572) 0.022 + vec4 1.0 0.0425 1.04 (-0.04)
  let a4 ← v <| min (r.x * r.x) (exp2 ((-9.28) * nv)) * r.x + r.y
  let ab ← v <| vec2 (-1.04) 1.04 * a4 + r.zw
  return f0 * ab.x + ab.y

/-- A triangle that covers the screen. -/
def vsFull : Sh Unit := do
  let p ← v <| vec2 (toF (sel (vertexID ==. 1) (3 : E .f) (-1))) (toF (sel (vertexID ==. 2) (3 : E .f) (-1)))
  vOut .v2 "uv" ≔ p * 0.5 + 0.5
  glPosition ≔ v3w (v2z p 0) 1
def uv : E .v2 := vIn .v2 "uv"
def o0 : E .v4 := outp 0 .v4 "o0"
end Sh

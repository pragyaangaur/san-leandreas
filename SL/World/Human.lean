import SL.World.Mesh
/-!
# People

A body is a smooth union of capsules and ellipsoids, given as a signed distance function. Surface nets turn it into a mesh, and each vertex follows its two nearest bones.
-/
namespace Human
open Mem
open B

structure Prim where
  a : V3
  b : V3
  ra : Float
  rb : Float
  bone : UInt32
  region : UInt32
  k : Float
  deriving Inhabited

/-- bones: 0 hips, 1 chest, 2 head, 3 and 4 left arm, 5 and 6 right arm, 7 8 9 left leg and foot, 10 11 12 right leg and foot -/
def joints : Array V3 := #[
  ⟨0, 0.95, 0⟩, ⟨0, 1.08, 0⟩, ⟨0, 1.50, 0⟩,
  ⟨0.195, 1.415, 0⟩, ⟨0.265, 1.13, 0⟩, ⟨-0.195, 1.415, 0⟩, ⟨-0.265, 1.13, 0⟩,
  ⟨0.095, 0.91, 0⟩, ⟨0.105, 0.49, 0⟩, ⟨0.11, 0.09, 0⟩, ⟨-0.095, 0.91, 0⟩, ⟨-0.105, 0.49, 0⟩, ⟨-0.11, 0.09, 0⟩]
def parents : Array Nat := #[0, 0, 1, 1, 3, 1, 5, 0, 7, 8, 0, 10, 11]

/-- styles: 0 man with a T-shirt, 1 woman with long hair, 2 man in a suit, 3 woman with a bun, 4 cap and hooded jacket, 5 older woman in a dress, 6 heavy man with a beard, 7 officer -/
def styles : Nat := 8
def woman (style : Nat) : Bool := style == 1 || style == 3 || style == 5

/-- Regions: 0 skin of a man, 1 shirt, 2 trousers, 3 hair, 4 shoes, 5 dark gear, 7 suit jacket, 8 skin of a woman, 9 dress, 10 long sleeves. The shader draws the exact edges between them. -/
def prims (style : Nat) : Array Prim :=
  let f := woman style
  let big := style == 6
  let sh := if f then 0.88 else if big then 1.06 else 1.0
  let hip := if f then 1.08 else if big then 1.10 else 0.98
  let wide := if f then 0.93 else if big then 1.14 else 1.0
  let skin : UInt32 := if f then 8 else 0
  let top : UInt32 := if style == 2 then 7 else if style == 5 then 9 else 1
  let arm : UInt32 := if style == 2 || style == 3 || style == 4 || style == 7 then 10 else skin
  let long := arm == 10
  let base : Array Prim := #[
    ⟨⟨-0.055 * hip, 0.950, -0.008⟩, ⟨0.055 * hip, 0.950, -0.008⟩, 0.116 * hip, 0.116 * hip, 0, 2, 0.05⟩,
    ⟨⟨-0.052 * wide, 1.05, 0.004⟩, ⟨0.052 * wide, 1.05, 0.004⟩, 0.110 * wide, 0.110 * wide, 1, top, 0.07⟩,
    ⟨⟨-0.066 * sh, 1.17, 0.002⟩, ⟨0.066 * sh, 1.17, 0.002⟩, 0.107 * wide, 0.107 * wide, 1, top, 0.07⟩,
    ⟨⟨-0.086 * sh, 1.30, -0.004⟩, ⟨0.086 * sh, 1.30, -0.004⟩, 0.110, 0.110, 1, top, 0.07⟩,
    -- shoulders and the slope up to the neck
    ⟨⟨-0.148 * sh, 1.402, -0.010⟩, ⟨0.148 * sh, 1.402, -0.010⟩, 0.062, 0.062, 1, top, 0.06⟩,
    ⟨⟨0.150 * sh, 1.428, -0.014⟩, ⟨0.034, 1.508, -0.020⟩, 0.037, 0.035, 1, top, 0.05⟩,
    ⟨⟨-0.150 * sh, 1.428, -0.014⟩, ⟨-0.034, 1.508, -0.020⟩, 0.037, 0.035, 1, top, 0.05⟩,
    -- neck
    ⟨⟨0, 1.45, -0.016⟩, ⟨0, 1.585, 0.000⟩, if f then 0.047 else 0.056, if f then 0.043 else 0.052, 2, skin, 0.03⟩,
    -- skull, forehead, cheeks, jaw
    ⟨⟨0, 1.698, -0.034⟩, ⟨0, 1.690, -0.020⟩, 0.084, 0.084, 2, skin, 0.03⟩,
    ⟨⟨-0.018, 1.700, 0.012⟩, ⟨0.018, 1.700, 0.012⟩, 0.068, 0.068, 2, skin, 0.03⟩,
    ⟨⟨0.036, 1.655, 0.042⟩, ⟨-0.036, 1.655, 0.042⟩, 0.036, 0.036, 2, skin, 0.03⟩,
    ⟨⟨if f then 0.044 else 0.050, 1.622, 0.004⟩, ⟨0.010, if f then 1.595 else 1.588, 0.052⟩, 0.030, 0.024, 2, skin, 0.024⟩,
    ⟨⟨if f then -0.044 else -0.050, 1.622, 0.004⟩, ⟨-0.010, if f then 1.595 else 1.588, 0.052⟩, 0.030, 0.024, 2, skin, 0.024⟩,
    ⟨⟨-0.012, 1.612, 0.054⟩, ⟨0.012, 1.612, 0.054⟩, 0.032, 0.032, 2, skin, 0.03⟩,
    -- Mandible and masseters. The jaw tapers towards a broad chin.
    ⟨⟨0.049,1.628,0.003⟩, ⟨0.021,1.598,0.049⟩, if f then 0.023 else 0.031, if f then 0.020 else 0.025, 2, skin, 0.021⟩,
    ⟨⟨-0.049,1.628,0.003⟩, ⟨-0.021,1.598,0.049⟩, if f then 0.023 else 0.031, if f then 0.020 else 0.025, 2, skin, 0.021⟩,
    ⟨⟨-0.013,1.591,0.059⟩, ⟨0.013,1.591,0.059⟩, if f then 0.017 else 0.021, if f then 0.017 else 0.021, 2, skin, 0.014⟩,
    -- The orbital rims and cheek bones catch the side light.
    ⟨⟨0.030, 1.675, 0.064⟩, ⟨0.037, 1.675, 0.061⟩, 0.017, 0.015, 2, skin, 0.009⟩,
    ⟨⟨-0.030, 1.675, 0.064⟩, ⟨-0.037, 1.675, 0.061⟩, 0.017, 0.015, 2, skin, 0.009⟩,
    ⟨⟨0.041, 1.657, 0.054⟩, ⟨0.055, 1.659, 0.038⟩, 0.022, 0.02, 2, skin, 0.016⟩,
    ⟨⟨-0.041, 1.657, 0.054⟩, ⟨-0.055, 1.659, 0.038⟩, 0.022, 0.02, 2, skin, 0.016⟩,
    -- brow, nose, lips, ears
    ⟨⟨0.014, 1.697, 0.071⟩, ⟨0.044, 1.695, 0.057⟩, 0.011, 0.010, 2, skin, 0.018⟩,
    ⟨⟨-0.014, 1.697, 0.071⟩, ⟨-0.044, 1.695, 0.057⟩, 0.011, 0.010, 2, skin, 0.018⟩,
    ⟨⟨0, 1.684, 0.077⟩, ⟨0, 1.647, 0.096⟩, 0.0085, if f then 0.0105 else 0.0125, 2, skin, 0.014⟩,
    ⟨⟨-0.010, 1.641, 0.083⟩, ⟨0.010, 1.641, 0.083⟩, 0.0095, 0.0095, 2, skin, 0.010⟩,
    ⟨⟨-0.014, 1.610, 0.082⟩, ⟨0.014, 1.610, 0.082⟩, 0.0095, 0.0095, 2, skin, 0.010⟩,
    ⟨⟨0.080, 1.648, -0.016⟩, ⟨0.085, 1.682, -0.022⟩, 0.012, 0.016, 2, skin, 0.008⟩,
    ⟨⟨-0.080, 1.648, -0.016⟩, ⟨-0.085, 1.682, -0.022⟩, 0.012, 0.016, 2, skin, 0.008⟩]
  let short : Array Prim := #[⟨⟨0, 1.712, -0.040⟩, ⟨0, 1.722, 0.004⟩, 0.090, 0.078, 2, 3, 0.012⟩, ⟨⟨0, 1.66, -0.052⟩, ⟨0, 1.69, -0.050⟩, 0.074, 0.084, 2, 3, 0.015⟩]
  let extra : Array Prim := match style with
    | 1 => #[⟨⟨0, 1.715, -0.036⟩, ⟨0, 1.722, -0.002⟩, 0.098, 0.084, 2, 3, 0.02⟩, ⟨⟨0, 1.66, -0.070⟩, ⟨0, 1.40, -0.110⟩, 0.078, 0.050, 2, 3, 0.03⟩,
             ⟨⟨0.074, 1.70, -0.012⟩, ⟨0.082, 1.52, -0.030⟩, 0.026, 0.022, 2, 3, 0.02⟩, ⟨⟨-0.074, 1.70, -0.012⟩, ⟨-0.082, 1.52, -0.030⟩, 0.026, 0.022, 2, 3, 0.02⟩]
    | 3 => #[⟨⟨0, 1.712, -0.038⟩, ⟨0, 1.720, 0.000⟩, 0.092, 0.080, 2, 3, 0.015⟩, ⟨⟨0, 1.745, -0.118⟩, ⟨0, 1.752, -0.122⟩, 0.044, 0.044, 2, 3, 0.02⟩]
    | 5 => #[⟨⟨0, 1.712, -0.034⟩, ⟨0, 1.722, 0.000⟩, 0.099, 0.084, 2, 3, 0.02⟩, ⟨⟨0.066, 1.69, -0.030⟩, ⟨0.064, 1.595, -0.032⟩, 0.036, 0.034, 2, 3, 0.02⟩,
             ⟨⟨-0.066, 1.69, -0.030⟩, ⟨-0.064, 1.595, -0.032⟩, 0.036, 0.034, 2, 3, 0.02⟩, ⟨⟨0, 1.68, -0.070⟩, ⟨0, 1.59, -0.066⟩, 0.066, 0.056, 2, 3, 0.02⟩,
             -- the skirt hangs from both legs
             ⟨⟨0.070, 0.92, -0.004⟩, ⟨0.085, 0.50, 0.0⟩, 0.105, 0.135, 7, 9, 0.09⟩, ⟨⟨-0.070, 0.92, -0.004⟩, ⟨-0.085, 0.50, 0.0⟩, 0.105, 0.135, 10, 9, 0.09⟩]
    | 4 => short ++ #[⟨⟨0, 1.742, -0.034⟩, ⟨0, 1.746, 0.004⟩, 0.090, 0.084, 2, 5, 0.01⟩, ⟨⟨-0.030, 1.735, 0.094⟩, ⟨0.030, 1.735, 0.094⟩, 0.020, 0.020, 2, 5, 0.03⟩,
             ⟨⟨-0.03, 1.735, 0.125⟩, ⟨0.03, 1.735, 0.125⟩, 0.014, 0.014, 2, 5, 0.03⟩,
             -- hood and the pocket in front
             ⟨⟨-0.055, 1.475, -0.075⟩, ⟨0.055, 1.475, -0.075⟩, 0.050, 0.050, 1, 1, 0.04⟩]
    | 6 => short ++ #[⟨⟨-0.045, 1.10, 0.055⟩, ⟨0.045, 1.10, 0.055⟩, 0.105, 0.105, 1, 1, 0.07⟩, ⟨⟨0.048, 1.622, 0.020⟩, ⟨0.012, 1.572, 0.062⟩, 0.030, 0.034, 2, 3, 0.02⟩, ⟨⟨-0.048, 1.622, 0.020⟩, ⟨-0.012, 1.572, 0.062⟩, 0.030, 0.034, 2, 3, 0.02⟩]
    | 7 => short ++ #[⟨⟨0, 1.748, -0.034⟩, ⟨0, 1.752, 0.002⟩, 0.092, 0.086, 2, 5, 0.01⟩, ⟨⟨0, 1.788, -0.030⟩, ⟨0, 1.788, 0.012⟩, 0.092, 0.092, 2, 5, 0.03⟩, ⟨⟨-0.030, 1.728, 0.092⟩, ⟨0.030, 1.728, 0.092⟩, 0.018, 0.018, 2, 5, 0.03⟩,
             -- vest and belt
             ⟨⟨-0.080, 1.20, 0.004⟩, ⟨0.080, 1.20, 0.004⟩, 0.120, 0.120, 1, 5, 0.03⟩, ⟨⟨-0.088, 1.31, 0.002⟩, ⟨0.088, 1.31, 0.002⟩, 0.121, 0.121, 1, 5, 0.03⟩,
             ⟨⟨0.155, 0.955, 0.0⟩, ⟨0.160, 0.90, 0.0⟩, 0.030, 0.026, 0, 5, 0.02⟩]
    | _ => short
  let limb := fun (s : Float) (ua fa th : UInt32) =>
    let el : V3 := ⟨s * 0.262 * sh, 1.14, 0⟩
    let wr : V3 := ⟨s * 0.302 * sh, 0.90, 0.02⟩
    (#[
    -- upper arm with its sleeve, lower arm
    ⟨⟨s * 0.190 * sh, 1.408, -0.004⟩, ⟨s * 0.236 * sh, 1.25, -0.002⟩, 0.060, if long then 0.052 else 0.056, ua, if long then 10 else top, 0.04⟩,
    ⟨⟨s * 0.215 * sh, 1.32, 0⟩, el, 0.045, if long then 0.047 else 0.040, ua, arm, 0.02⟩,
    ⟨el, (0.62 : Float) • el + (0.38 : Float) • wr, 0.041, if long then 0.046 else 0.041, fa, arm, 0.02⟩,
    ⟨(0.62 : Float) • el + (0.38 : Float) • wr, wr, if long then 0.045 else 0.040, if long then 0.037 else 0.027, fa, arm, 0.015⟩,
    -- hand: palm, fingers, thumb
    ⟨⟨s * 0.305 * sh, 0.885, 0.022⟩, ⟨s * 0.310 * sh, 0.835, 0.030⟩, 0.026, 0.025, fa, skin, 0.018⟩,
    ⟨⟨s * 0.310 * sh, 0.835, 0.046⟩, ⟨s * 0.300 * sh, 0.765, 0.056⟩, 0.0135, 0.0105, fa, skin, 0.010⟩,
    ⟨⟨s * 0.312 * sh, 0.832, 0.022⟩, ⟨s * 0.302 * sh, 0.758, 0.032⟩, 0.0140, 0.0110, fa, skin, 0.010⟩,
    ⟨⟨s * 0.300 * sh, 0.870, 0.046⟩, ⟨s * 0.282 * sh, 0.822, 0.070⟩, 0.0140, 0.0110, fa, skin, 0.012⟩,
    ⟨⟨s * 0.307 * sh, 0.867, 0.008⟩, ⟨s * 0.310 * sh, 0.831, -0.004⟩, 0.021, 0.018, fa, skin, 0.014⟩,
    ⟨⟨s * 0.313 * sh, 0.832, 0.003⟩, ⟨s * 0.299 * sh, 0.766, 0.013⟩, 0.012, 0.009, fa, skin, 0.005⟩,
    ⟨⟨s * 0.312 * sh, 0.833, -0.013⟩, ⟨s * 0.297 * sh, 0.781, -0.006⟩, 0.010, 0.008, fa, skin, 0.005⟩,
    -- thigh, knee, calf, shoe
    ⟨⟨s * 0.090 * hip, 0.90, -0.004⟩, ⟨s * 0.102, 0.52, 0.010⟩, 0.090 * hip, 0.062, th, if style == 5 then skin else 2, 0.035⟩,
    ⟨⟨s * 0.104, 0.50, 0.008⟩, ⟨s * 0.107, 0.36, -0.016⟩, 0.058, 0.060, th + 1, if style == 5 then skin else 2, 0.025⟩,
    ⟨⟨s * 0.107, 0.36, -0.016⟩, ⟨s * 0.109, 0.10, -0.018⟩, 0.060, if style == 5 then 0.034 else 0.052, th + 1, if style == 5 then skin else 2, 0.02⟩,
    ⟨⟨s * 0.109, 0.060, -0.052⟩, ⟨s * 0.113, 0.062, 0.030⟩, 0.046, 0.046, th + 2, 4, 0.02⟩,
    ⟨⟨s * 0.113, 0.050, 0.030⟩, ⟨s * 0.120, 0.036, 0.145⟩, 0.044, 0.034, th + 2, 4, 0.03⟩] : Array Prim)
  base ++ extra ++ limb 1 3 4 7 ++ limb (-1) 5 6 10

/-- distance to a tapered capsule -/
@[inline] def capD (p : V3) (q : Prim) : Float :=
  let ba := q.b - q.a
  let pa := p - q.a
  let t := sat (pa.dot ba / fmax (ba.dot ba) 1e-9)
  let dx := pa.x - ba.x * t; let dy := pa.y - ba.y * t; let dz := pa.z - ba.z * t
  (dx * dx + dy * dy + dz * dz).sqrt - (q.ra + (q.rb - q.ra) * t)

def sdf (ps : Array Prim) (p : V3) : Float :=
  ps.foldl (init := 10.0) fun d q =>
    let e := capD p q
    let h := fmax (q.k - (d - e).abs) 0.0 / q.k
    fmin d e - h * h * q.k * 0.25

/-- Rigid details use the same bone atlas as the surface net. Region 11 is cloth,
12 metal, 13 light piping, 14 hair, 15 lenses, 16 outerwear and 17 denim. -/
def part (region bone : UInt32) : UInt32 := Mat.mk region bone bone 0

/-- A tailored shell with elliptical sections. Each row gives height, half-width,
depth and the displacement along the spine. -/
def shell (rows : Array (Float × Float × Float × Float)) (bone col region : UInt32) : BaseIO Unit := do
  let pos := fun (i j : Nat) =>
    let (y, w, d, z) := rows[i]!
    let a := j.toFloat * pi / 16.0
    let ripple := 1.0 + 0.012 * (a * 9.0 + y * 11.0).sin + 0.009 * (a * 17.0 - y * 6.0).sin
    (⟨a.sin * w * ripple, y, z + a.cos * d * ripple⟩ : V3)
  grid (rows.size - 1) 32 pos (fun i _ =>
    let hem := smoothF 1.28 0.98 rows[i]!.1
    (col, Mat.mk region bone 0 (hem * 210).toUInt32, 0.0)) true

/-- Mechanic's bib, formalwear and the asymmetric optical rig share the
skeleton of the base mesh. Details stay rigid around the head and sternum. -/
def accessories (style : Nat) : BaseIO Unit := do
  let black := rgb 26 27 36
  let gold := rgb 241 172 88
  let silver := rgb 184 197 206
  let linen := rgb 232 223 202
  let violet := rgb 184 83 251
  let weld := rgb 249 93 28
  let hardware := part 12 2
  let strap := part 11 1
  let cloth := part 11 2
  if style == 6 then
    -- Welding goggles pushed up over the brow, with concentric rims.
    let denim := rgb 35 55 71
    let trim := rgb 125 82 56
    beam ⟨-0.046,1.735,0.085⟩ ⟨0.046,1.735,0.085⟩ 0.009 6 silver hardware
    for side in [-1.0,1.0] do
      let x := side * 0.045
      let lens := fun (z : Float) => (⟨x,1.735,z⟩ : V3)
      beam (lens 0.041) (lens 0.098) 0.041 14 black cloth
      beam (lens 0.088) (lens 0.101) 0.038 16 trim hardware
      ball (lens 0.101) ⟨0.033,0.033,0.009⟩ 7 black (part 15 2)
      beam ⟨side * 0.078,1.737,0.073⟩ ⟨side * 0.095,1.728,-0.058⟩ 0.012 7 trim cloth
      -- Split moustache merging into the beard, cut short at the upper lip.
      for i in [0:8] do
        let t := i.toFloat / 7.0
        let p : V3 := ⟨side * (0.003 + 0.023*t),1.624 - 0.005*t,0.09 - 0.014*t*t⟩
        beam p (p + ⟨side * 0.009,-0.009 - 0.017*t*t,0.001⟩) 0.0045 5 linen (part 14 2)
      -- Webbing follows chest curvature. A clasp secures each strap to the bib.
      let path : Array V3 := #[⟨side*0.13,1.378,-0.099⟩,⟨side*0.122,1.461,-0.069⟩,
        ⟨side*0.121,1.497,-0.008⟩,⟨side*0.119,1.47,0.075⟩,⟨side*0.12,1.392,0.106⟩,
        ⟨side*0.104,1.327,0.125⟩,⟨side*0.094,1.239,0.134⟩]
      let w : V3 := ⟨0.024,0,0⟩
      for i in [0:path.size-1] do
        let a := path[i]!; let b := path[i+1]!
        quad (a-w) (b-w) (b+w) (a+w) denim strap
        beam (a+w) (b+w) 0.0024 5 trim strap
        beam (a-w) (b-w) 0.0024 5 trim strap
      bx (side*0.106) 1.321 0.126 0.028 0.025 0.007 silver (part 12 1)
      bx (side*0.106) 1.326 0.133 0.021 0.015 0.005 black strap
    shell #[(0.965,0.194,0.14,0),(1.08,0.207,0.168,0.007),(1.16,0.206,0.164,0.008),
      (1.24,0.193,0.141,0),(1.302,0.19,0.136,0)] 1 denim 11
    bx 0 1.198 0.152 0.076 0.068 0.009 black strap
    bx 0 1.25 0.163 0.076 0.012 0.003 weld strap
  if style == 2 then
    -- Swept silver hair, folded collar, lapel pin and a pocket square.
    for i in [0:19] do
      let t := (i.toFloat - 9.0) / 9.0
      let x := 0.072 * t
      let y := 1.787 - 0.047*t*t
      let tone := shade linen (rndR 88 i.toUInt32 0.77 1)
      ball ⟨x,y,-0.023⟩ ⟨0.019,0.031,0.075⟩ 6 tone (part 14 2)
      beam ⟨x,y-0.024,0.053-0.038*t*t⟩ ⟨x-0.007,y+0.018,-0.022⟩ 0.015 7 tone (part 14 2)
    shell #[(1.449,0.107,0.094,-0.012),(1.488,0.08,0.082,-0.012),(1.519,0.068,0.066,-0.012)] 1 linen 11
    for side in [-1.0,1.0] do
      beam ⟨side*0.083,1.462,0.059⟩ ⟨side*0.025,1.39,0.104⟩ 0.013 6 linen strap
      beam ⟨side*0.129,1.39,0.106⟩ ⟨side*0.024,1.169,0.139⟩ 0.003 5 gold (part 12 1)
    ball ⟨0,1.449,0.086⟩ ⟨0.024,0.031,0.018⟩ 6 (rgb 102 14 39) strap
    bx 0 1.378 0.114 0.024 0.009 0.006 gold (part 12 1)
    ball ⟨0.102,1.365,0.101⟩ ⟨0.012,0.012,0.006⟩ 6 gold (part 12 1)
    bx 0.134 1.31 0.118 0.034 0.019 0.004 (rgb 114 22 42) strap
  if style == 1 then
    -- An optical reader and a fine chain that runs to the earpiece.
    let arc := fun (i : Nat) =>
      let a := i.toFloat * pi / 12
      (⟨0.034 + 0.029*a.cos,1.677 + 0.024*a.sin,0.091 - 0.008*a.cos⟩ : V3)
    for i in [0:24] do
      beam (arc i) (arc (i+1)) 0.0026 5 (if i < 8 then violet else silver) (if i < 8 then part 13 2 else hardware)
    beam (arc 0) ⟨0.098,1.674,-0.014⟩ 0.006 6 black hardware
    ball ⟨0.097,1.659,-0.011⟩ ⟨0.012,0.024,0.016⟩ 7 violet (part 13 2)
    shell #[(1.453,0.13,0.099,-0.013),(1.508,0.086,0.078,-0.01),(1.537,0.063,0.069,-0.009)] 1 black 11
    shell #[(1.517,0.083,0.079,-0.01),(1.522,0.079,0.078,-0.01)] 1 violet 13
    for j in [0:3] do
      let x := 0.078 + 0.015 * j.toFloat
      beam ⟨x,1.312,0.115⟩ ⟨x+0.022,1.349,0.104⟩ 0.0045 6 violet (part 13 1)

def wardrobe (style : Nat) : BaseIO Unit := do
  accessories style
  let dark := rgb 27 33 45
  let leather := rgb 50 56 69
  let nickel := rgb 171 185 198
  let gold := rgb 255 178 68
  let orange := rgb 255 98 24
  let ice := rgb 60 234 242
  let white := rgb 245 246 242
  let f := woman style
  let sh := if f then 0.88 else if style == 6 then 1.06 else 1.0
  let metal := part 12 2
  let hair := part 14 2
  let jacket := style == 0 || style == 3 || style == 4 || style == 7
  let accent := if style == 0 then orange else if style == 4 then gold else ice
  -- Swept, overlapping locks. The tips leave the temples exposed.
  if style == 0 || style == 1 || style == 3 || style == 6 then
    for i in [0:23] do
      let u := (i.toFloat - 11.0) / 11.0
      let x := 0.074 * u
      let y := 1.781 - 0.046 * u * u
      let lean := if f then -0.016 * u else 0.014 - 0.008 * u
      let high := rndR 35 i.toUInt32 0.005 0.016 + (if style == 0 then 0.021 * (1 - u*u) else 0)
      let tone := shade white (rndR 36 i.toUInt32 0.64 1.0)
      ball ⟨x, y + high, -0.028⟩ ⟨0.018, 0.026, 0.061⟩ 5 tone hair
      beam ⟨x, y + high, -0.013⟩ ⟨x - lean, y - 0.017, 0.055 - 0.037 * u * u⟩ 0.011 6 tone hair
      ball ⟨x - lean, y - 0.017, 0.047 - 0.037 * u * u⟩ ⟨0.013, 0.017, 0.019⟩ 5 tone hair
    -- Tapered, side-parted locks over the hairline. The ends sit clear
    -- of the scalp so they cast shadows and can move independently.
    for i in [0:30] do
      let seed := i.toUInt32
      let u := (i.toFloat - 14.5) / 14.5
      let parting := if u > 0.48 then 1.0 else -1.0
      let sweep := (if f then 0.024 else 0.014) * parting
      let fall := rndR 67 seed 0.004 0.021 + (if f && u < -0.37 then 0.035 else 0)
      let radius := rndR 68 seed 0.002 0.0065
      let tone := shade white (rndR 69 seed 0.61 1.0)
      let pos := fun (j k : Nat) =>
        let t := j.toFloat / 9
        let a := 2 * pi * k.toFloat / 5
        let r := radius * (1.05 - 0.99*t*t)
        let x := u * 0.055 + sweep * t + 0.007 * (4.0*t + 2.0*u).sin
        let y := 1.788 - 0.031*u*u + 0.017*(pi*t).sin - t*t*(0.049 + fall)
        let z := -0.017 + (0.095 - 0.035*u*u) * (1.65*t).sin
        (⟨x + r*a.cos, y + r*a.sin*(1-t), z + r*a.sin*t⟩ : V3)
      grid 9 5 pos (fun _ _ => (tone, hair, 0.0)) true
  if style == 4 then
    -- Stitched brim, headband and a metallic badge over the peak.
    ball ⟨0,1.731,0.102⟩ ⟨0.095,0.013,0.084⟩ 10 dark (part 11 2)
    ball ⟨0,1.742,-0.013⟩ ⟨0.105,0.096,0.115⟩ 12 dark (part 11 2)
    ball ⟨0,1.778,0.094⟩ ⟨0.023,0.022,0.006⟩ 7 gold metal
    beam ⟨-0.078,1.734,0.146⟩ ⟨0.078,1.734,0.146⟩ 0.003 6 gold metal
    -- A single earpiece with a wraparound cable and a status light.
    for i in [0:13] do
      let a := (i.toFloat - 3.0) * 0.32
      let b := a + 0.32
      let atAngle := fun (t : Float) => (⟨0.093,1.662 + 0.032*t.sin,-0.014 + 0.021*t.cos⟩ : V3)
      beam (atAngle a) (atAngle b) 0.004 5 dark (part 11 2)
    ball ⟨0.097,1.667,-0.011⟩ ⟨0.013,0.022,0.017⟩ 6 nickel metal
    ball ⟨0.107,1.667,-0.011⟩ ⟨0.006,0.012,0.009⟩ 5 ice (part 13 2)
  if style == 3 then
    for i in [0:10] do
      let a := i.toFloat * pi / 5.0
      ball ⟨0.037 * a.cos, 1.769 + 0.032 * a.sin, -0.106⟩ ⟨0.027, 0.031, 0.056⟩ 5 white hair
    beam ⟨0,1.728,-0.10⟩ ⟨0,1.743,-0.115⟩ 0.057 16 gold metal
    beam ⟨-0.078,1.738,-0.127⟩ ⟨0.086,1.81,-0.121⟩ 0.003 6 gold metal
    ball ⟨0.086,1.81,-0.121⟩ ⟨0.009,0.009,0.009⟩ 5 ice (part 13 2)
  for side in [-1.0, 1.0] do
    if f then
      -- Pendant hoops and loose locks around the temples.
      let ring := fun (i : Nat) => let a := i.toFloat * pi / 8.0; (⟨side * (0.091 + 0.014 * a.cos), 1.621 + 0.023 * a.sin, -0.005 - 0.009 * a.cos⟩ : V3)
      for i in [0:16] do beam (ring i) (ring (i+1)) 0.0028 5 gold metal
      ball ⟨side * 0.09,1.644,-0.005⟩ ⟨0.008,0.008,0.008⟩ 5 gold metal
      if style != 5 then
        for i in [0:4] do
          let k := i.toFloat
          let x := side * (0.065 + k * 0.005)
          let lock := fun (t : Float) =>
            let curve := (t * 6.28 + k * 0.33).sin
            (⟨x + side * (0.006 * curve + 0.006 * t), 1.735 - t * (0.091 + 0.012*k),
              0.033 + 0.012 * (t * 3.14).sin - k * 0.008⟩ : V3)
          for j in [0:8] do
            let t := j.toFloat / 8
            beam (lock t) (lock (t + 0.125)) (0.009 * (1.0 - t)) 5 white hair
    if style == 0 then
      ball ⟨side * 0.088,1.643,-0.008⟩ ⟨0.006,0.006,0.006⟩ 5 nickel metal
    -- Wraparound lenses, bridge and arms. The lenses track the head bone.
    if style == 0 || style == 2 || style == 7 then
      let c := if style == 0 then gold else nickel
      let rim := fun (i : Nat) =>
        let a := i.toFloat * pi / 10.0
        let angular := fun (x : Float) => if style == 2 then x * (1.56 - 0.56 * x * x) else x
        let t := angular a.cos
        (⟨side * (0.041 + 0.034 * t), 1.674 + (if style == 2 then 0.016 else 0.022) * angular a.sin + 0.004 * t, 0.084 - 0.012 * t⟩ : V3)
      for i in [0:20] do
        let a := rim i; let b := rim (i+1)
        let o : V3 := ⟨side * 0.041,1.674,0.092⟩
        let m := part 15 2
        let k ← count
        for p in [o,a,b] do
          let n := (⟨side * 0.34 + (p.x - o.x) * 7, (p.y - o.y) * 13, 1⟩ : V3).norm
          vert p.x p.y p.z n.x n.y n.z 0 0 (rgb 48 79 92) m
        if side > 0 then tri k (k+1) (k+2) else tri k (k+2) (k+1)
        beam a b 0.0027 5 c metal
      beam (rim 0) ⟨side * 0.094,1.683,-0.026⟩ 0.005 6 dark metal
      beam (rim 10) ⟨0,1.685,0.095⟩ 0.0028 6 c metal
  if jacket then
    let w := if f then 0.194 else 0.215
    -- Separate hem, shell and turned-up collar.
    shell #[(0.962,0.154,0.113,0), (0.972,0.181,0.128,0), (1.018,0.18,0.132,0)] 1 dark 11
    shell #[(1.004,0.18,0.132,0), (1.027,0.193,0.144,0), (1.066,0.19,0.139,0),
      (1.141,0.184,0.133,0), (1.25,w,0.134,0), (1.325,w,0.135,0), (1.393,w,0.111,-0.006),
      (1.438,w * 0.94,0.092,-0.012), (1.461,w * 0.81,0.087,-0.012), (1.492,0.108,0.08,-0.012)] 1 white 16
    if style == 0 || style == 7 then
      shell #[(1.454,0.128,0.096,-0.012), (1.495,0.11,0.093,-0.012),
      (1.523,0.096,0.090,-0.014),(1.528,0.096,0.090,-0.014),(1.526,0.096,0.088,-0.014),
      (1.486,0.062,0.061,-0.014)] 1 dark 11
      shell #[(1.507,0.105,0.093,-0.014),(1.511,0.103,0.092,-0.014)] 1 accent 13
    else
      shell #[(1.449,0.139,0.097,-0.012),(1.482,0.118,0.096,-0.012),
        (1.507,0.074,0.069,-0.012),(1.50,0.046,0.048,-0.012)] 1 dark 11
      if style == 3 then
        for side in [-1.0,1.0] do
          beam ⟨side * 0.11,1.474,0.052⟩ ⟨0,1.37,0.127⟩ 0.004 6 gold (part 12 1)
        ball ⟨0,1.359,0.132⟩ ⟨0.018,0.023,0.009⟩ 7 gold (part 12 1)
        ball ⟨0,1.36,0.141⟩ ⟨0.01,0.014,0.005⟩ 6 ice (part 13 1)
    -- Hardware on the front, angled pockets and a pull tab.
    bx 0 1.267 0.141 0.011 0.047 0.006 nickel (part 12 1)
    for side in [-1.0, 1.0] do
      beam ⟨side * 0.075,1.045,0.135⟩ ⟨side * 0.173,1.153,0.056⟩ 0.009 6 dark (part 11 1)
      let arm : UInt32 := if side > 0 then 3 else 5
      let lower := arm + 1
      let sleeve := fun (t : Float) => (⟨side * sh * (0.19 + t * 0.073),1.404 - 0.265 * t,0⟩ : V3)
      -- Sew the sleeve into the chest along a sloping shoulder seam.
      -- The first rows follow the torso, the cuff follows the upper arm.
      let rows : Array (Float × Float × Float × UInt32) :=
        #[(-0.268,0.098,0.029,255),(-0.189,0.142,0.056,210),(-0.126,0.171,0.069,155),
          (-0.068,0.184,0.077,97),(0.018,0.194,0.081,65),(0.11,0.199,0.082,32),
          (0.22,0.206,0.071,0),(0.45,0.223,0.069,0),(0.67,0.239,0.072,0),(0.83,0.251,0.069,0)]
      let pos := fun (i j : Nat) =>
        let (t, x, r, _) := rows[i]!
        let a := j.toFloat * pi / 10
        (⟨side * sh * x + a.sin * r, 1.404 - 0.265 * t, a.cos * r⟩ : V3)
      grid (rows.size - 1) 20 pos (fun i _ => (white, Mat.mk 16 arm 1 rows[i]!.2.2.2, 0.0)) false
      for k in (if style == 0 then [0.22,0.32] else if style == 3 then [0.61] else []) do beam (sleeve k) (sleeve (k+0.056)) 0.073 12 accent (part 11 arm)
      ball (sleeve 0.83) ⟨0.071,0.047,0.071⟩ 6 dark (part 11 arm)
      let wrist := fun (t : Float) => (⟨side * sh * (0.262 + 0.04 * t),1.14 - 0.24 * t,0.02 * t⟩ : V3)
      beam (wrist 0.72) (wrist 0.95) 0.043 12 dark (part 11 lower)
      if side > 0 then
        bx (0.302 * sh + 0.037) 0.917 0.018 0.009 0.047 0.024 leather (part 12 lower)
        bx (0.302 * sh + 0.047) 0.926 0.018 0.002 0.028 0.018 ice (part 13 lower)
      let thigh : UInt32 := if side > 0 then 7 else 10
      let x := side * (if f then 0.181 else 0.17)
      bx x 0.681 0.002 0.024 0.134 0.063 leather (part 17 thigh)
      bx (x + side * 0.009) 0.785 0.002 0.022 0.042 0.068 dark (part 11 thigh)
      bx (x + side * 0.031) 0.788 0 0.003 0.02 0.013 nickel (part 12 thigh)
  if style != 5 then
    for side in [-1.0,1.0] do
      let foot : UInt32 := if side > 0 then 9 else 12
      let x := side * 0.112
      ball ⟨x,0.035,0.041⟩ ⟨0.061,0.032,0.147⟩ 7 white (part 11 foot)
      ball ⟨x,0.066,0.044⟩ ⟨0.059,0.041,0.136⟩ 7 dark (part 11 foot)
      for i in [0:4] do
        let z := 0.028 + 0.018 * i.toFloat
        beam ⟨x - 0.034,0.101,z⟩ ⟨x + 0.034,0.101,z + 0.008⟩ 0.004 5 accent (part 11 foot)

/-- Anatomical landmarks in metres in the unposed face. Compact cubic
profiles preserve the silhouette where the cheeks meet the temples. -/
def relief (style : Nat) (x y : Float) : Float :=
  let x := x.abs
  let patch := fun (cx cy w h : Float) =>
    let a := (x - cx) / w
    let b := (y - cy) / h
    let k := sat (1 - a*a - b*b)
    k*k
  let brow := if style == 4 || style == 2 then 0.004 else 0.002
  let cheek := if style == 3 || style == 6 then 0.0028 else 0.0018
  let chin := if style == 2 || style == 0 then 0.006 else 0.003
  let orbit := brow * patch 0.027 1.696 0.038 0.015
    - 0.0065 * patch 0.032 1.676 0.033 0.022
    + 0.004 * patch 0.031 1.676 0.018 0.011
    + cheek * patch 0.048 1.655 0.028 0.016
    - 0.0016 * patch 0.051 1.625 0.027 0.027
  let nose := 0.003 * patch 0 1.663 0.011 0.033
    - 0.0017 * patch 0.009 1.635 0.007 0.005
    - 0.002 * patch 0 1.626 0.006 0.011
    - 0.002 * patch (0.021 + (1.637-y)*0.39) 1.624 0.006 0.024
  let mouth := 0.002 * patch 0.007 1.616 0.016 0.006
    - 0.002 * patch 0 1.610 0.028 0.0045
    + 0.003 * patch 0 1.605 0.021 0.006
    - 0.003 * patch 0 1.598 0.023 0.006
    - 0.003 * patch 0.025 1.611 0.009 0.008
  orbit + nose + mouth + chin * patch 0 1.584 0.033 0.015

/-- Fit the lattice around the head above the shoulders. Carry the same
coordinate map through both sampling and vertex reconstruction so the neck
stays seamless. 62 × 188 × 32 samples of 8 bytes fit in Load’s 3 MB scratch. -/
def build (style : Nat) (work : UInt32) (distant : Bool) : BaseIO Unit := do
  let ps := prims style
  -- Distant pedestrians keep the same silhouette, pose and palette on a
  -- uniform 34 mm grid. Their accessories are subpixel at this distance.
  let nx : UInt32 := if distant then 24 else 62
  let ny : UInt32 := if distant then 57 else 188
  let nz : UInt32 := if distant then 14 else 32
  let height := fun (y : Float) => if distant then -0.034 + y * 0.034 else -0.022 + 0.0122 * fmin y 124 + 0.0055 * fmax 0 (y - 124)
  let xpos := fun (x t : Float) => if distant then (x - 11.5) * 0.034 else (x - 30.5) * (0.0122 - 0.0077 * t)
  let zpos := fun (z t : Float) =>
    let front := -0.201 + 0.0128 * fmin z 18 + 0.0076 * fmax 0 (z - 18)
    if distant then -0.22 + 0.034 * z else (-0.205 + z * 0.0122) * (1 - t) + t * front
  let at' := fun (x y z : UInt32) => work + (x + nx * (y + ny * z)) * 8
  -- sample the field; a coarse test skips cells far from the body
  for z in [0:nz.toNat] do for y in [0:ny.toNat] do
    let py := height y.toFloat
    let t := smoothF 1.49 1.56 py
    let pz := zpos z.toFloat t
    let near := ps.filter fun q => fmin q.a.y q.b.y - 0.2 < py && py < fmax q.a.y q.b.y + 0.2
    for x in [0:nx.toNat] do
      storeF32 (at' x.toUInt32 y.toUInt32 z.toUInt32) (sdf near ⟨xpos x.toFloat t, py, pz⟩)
      store32 (at' x.toUInt32 y.toUInt32 z.toUInt32 + 4) 0xFFFFFFFF
  -- one vertex in each cell that the surface crosses
  for z in [0:nz.toNat - 1] do for y in [0:ny.toNat - 1] do for x in [0:nx.toNat - 1] do
    let x := x.toUInt32; let y := y.toUInt32; let z := z.toUInt32
    let v := fun (i j k : UInt32) => loadF32 (at' (x + i) (y + j) (z + k))
    let a ← v 0 0 0; let b ← v 1 0 0; let c ← v 0 1 0; let d ← v 1 1 0
    let e ← v 0 0 1; let f ← v 1 0 1; let g ← v 0 1 1; let h ← v 1 1 1
    let lo := fmin (fmin (fmin a b) (fmin c d)) (fmin (fmin e f) (fmin g h))
    let hi := fmax (fmax (fmax a b) (fmax c d)) (fmax (fmax e f) (fmax g h))
    if lo < 0.0 && hi ≥ 0.0 then
      -- average of the crossings on the twelve edges
      let ed := fun (p q : Float) (bx by' bz dx dy dz : Float) (acc : V3 × Float) =>
        if (p < 0.0) != (q < 0.0) then
          let t := p / (p - q)
          ((⟨acc.1.x + bx + dx * t, acc.1.y + by' + dy * t, acc.1.z + bz + dz * t⟩ : V3), acc.2 + 1.0)
        else acc
      let r := (V3.zero, 0.0)
      let r := ed a b 0 0 0 1 0 0 r; let r := ed c d 0 1 0 1 0 0 r; let r := ed e f 0 0 1 1 0 0 r; let r := ed g h 0 1 1 1 0 0 r
      let r := ed a c 0 0 0 0 1 0 r; let r := ed b d 1 0 0 0 1 0 r; let r := ed e g 0 0 1 0 1 0 r; let r := ed f h 1 0 1 0 1 0 r
      let r := ed a e 0 0 0 0 0 1 r; let r := ed b f 1 0 0 0 0 1 r; let r := ed c g 0 1 0 0 0 1 r; let r := ed d h 1 1 0 0 0 1 r
      let q := r.1; let m := 1.0 / r.2
      let py := height (y.toFloat + q.y * m)
      let t := smoothF 1.49 1.56 py
      let p : V3 := ⟨xpos (x.toFloat + q.x * m) t, py, zpos (z.toFloat + q.z * m) t⟩
      let near := ps.filter fun q => fmin q.a.y q.b.y - 0.2 < p.y && p.y < fmax q.a.y q.b.y + 0.2
      let ep := 0.004 - 0.002 * t
      let n := (⟨sdf near ⟨p.x + ep, p.y, p.z⟩ - sdf near ⟨p.x - ep, p.y, p.z⟩, sdf near ⟨p.x, p.y + ep, p.z⟩ - sdf near ⟨p.x, p.y - ep, p.z⟩, sdf near ⟨p.x, p.y, p.z + ep⟩ - sdf near ⟨p.x, p.y, p.z - ep⟩⟩ : V3).norm
      -- nearest part gives region and bone, the nearest part on another bone gives the blend
      let (d1, i1) := near.foldl (init := (10.0, near[0]!)) fun acc q => let d := capD p q; if d < acc.1 then (d, q) else acc
      let (d2, b2) := near.foldl (init := (10.0, i1.bone)) fun acc q => if q.bone == i1.bone then acc else let d := capD p q; if d < acc.1 then (d, q.bone) else acc
      let w := 0.5 * smoothF 0.045 0.0 (d2 - d1)
      let reg := i1.region
      store32 (at' x y z + 4) (← count)
      -- A height displacement changes the two tangents by dz/dx and
      -- dz/dy. Transform the original normal by the inverse transpose.
      let (z, normal) := if !distant && (reg == 0 || reg == 8) && p.z > 0.032 && py > 1.56 && py < 1.72 then
          let face := relief style
          let gain := smoothF 0.032 0.061 p.z
          let dx := 0.73 * gain * (face (p.x+ep) py - face (p.x-ep) py) / (2*ep)
          let dy := 0.73 * gain * (face p.x (py+ep) - face p.x (py-ep)) / (2*ep)
          (p.z + gain * face p.x py, (⟨n.x - n.z*dx, n.y - n.z*dy, n.z⟩ : V3).norm)
        else (p.z, n)
      vert p.x p.y z normal.x normal.y normal.z 0 0 0 (Mat.mk reg i1.bone b2 (w * 255.0).toUInt32)
  -- a quad across each grid edge that changes sign
  for z in [1:nz.toNat - 1] do for y in [1:ny.toNat - 1] do for x in [1:nx.toNat - 1] do
    let x := x.toUInt32; let y := y.toUInt32; let z := z.toUInt32
    let a := (← loadF32 (at' x y z)) < 0.0
    let id := fun (i j k : UInt32) => load32 (at' (x - i) (y - j) (z - k) + 4)
    let q := fun (a b c d : UInt32) (fl : Bool) => do
      if a != 0xFFFFFFFF && b != 0xFFFFFFFF && c != 0xFFFFFFFF && d != 0xFFFFFFFF then
        if fl then tri a b c; tri a c d
        else tri a c b; tri a d c
    if a != ((← loadF32 (at' (x + 1) y z)) < 0.0) then q (← id 0 0 0) (← id 0 1 0) (← id 0 1 1) (← id 0 0 1) a
    if a != ((← loadF32 (at' x (y + 1) z)) < 0.0) then q (← id 0 0 0) (← id 0 0 1) (← id 1 0 1) (← id 1 0 0) a
    if a != ((← loadF32 (at' x y (z + 1))) < 0.0) then q (← id 0 0 0) (← id 1 0 0) (← id 1 1 0) (← id 0 1 0) a
  if !distant then wardrobe style
end Human

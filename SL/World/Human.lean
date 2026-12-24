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

/-- regions: 0 skin, 1 top, 2 trousers, 3 hair, 4 shoes -/
def prims (style : Nat) : Array Prim :=
  let f := style % 2 == 1
  let sh := if f then 0.89 else 1.0
  let hip := if f then 1.08 else 0.98
  let sleeves : UInt32 := if style ≥ 2 then 1 else 0
  let base : Array Prim := #[
    ⟨⟨-0.055 * hip, 0.955, -0.005⟩, ⟨0.055 * hip, 0.955, -0.005⟩, 0.118 * hip, 0.118 * hip, 0, 2, 0.05⟩,
    ⟨⟨-0.052, 1.06, 0.004⟩, ⟨0.052, 1.06, 0.004⟩, 0.106, 0.106, 1, 1, 0.07⟩,
    ⟨⟨-0.066 * sh, 1.18, 0.002⟩, ⟨0.066 * sh, 1.18, 0.002⟩, 0.108, 0.108, 1, 1, 0.07⟩,
    ⟨⟨-0.088 * sh, 1.31, -0.002⟩, ⟨0.088 * sh, 1.31, -0.002⟩, 0.112, 0.112, 1, 1, 0.07⟩,
    ⟨⟨-0.150 * sh, 1.405, -0.008⟩, ⟨0.150 * sh, 1.405, -0.008⟩, 0.068, 0.068, 1, 1, 0.06⟩,
    ⟨⟨-0.10 * sh, 1.445, -0.014⟩, ⟨0.10 * sh, 1.445, -0.014⟩, 0.040, 0.040, 1, 1, 0.05⟩,
    ⟨⟨0, 1.44, -0.010⟩, ⟨0, 1.57, 0.006⟩, 0.060, 0.055, 2, 0, 0.03⟩,
    -- skull, jaw, nose, ears
    ⟨⟨0, 1.685, -0.012⟩, ⟨0, 1.70, -0.018⟩, 0.092, 0.092, 2, 0, 0.03⟩,
    ⟨⟨0, 1.615, 0.035⟩, ⟨0, 1.66, 0.03⟩, 0.048, 0.062, 2, 0, 0.035⟩,
    ⟨⟨0, 1.638, 0.093⟩, ⟨0, 1.668, 0.082⟩, 0.013, 0.008, 2, 0, 0.012⟩,
    ⟨⟨0.086, 1.655, -0.012⟩, ⟨0.088, 1.68, -0.016⟩, 0.015, 0.018, 2, 0, 0.008⟩,
    ⟨⟨-0.086, 1.655, -0.012⟩, ⟨-0.088, 1.68, -0.016⟩, 0.015, 0.018, 2, 0, 0.008⟩]
  let hair : Array Prim := if f
    then #[⟨⟨0, 1.705, -0.032⟩, ⟨0, 1.715, -0.03⟩, 0.103, 0.10, 2, 3, 0.02⟩, ⟨⟨0, 1.66, -0.075⟩, ⟨0, 1.46, -0.085⟩, 0.072, 0.045, 2, 3, 0.03⟩]
    else #[⟨⟨0, 1.712, -0.03⟩, ⟨0, 1.722, -0.018⟩, 0.096, 0.092, 2, 3, 0.012⟩]
  let limb := fun (s : Float) (ua fa th : UInt32) => (#[
    ⟨⟨s * 0.195 * sh, 1.412, 0⟩, ⟨s * 0.262 * sh, 1.14, 0⟩, 0.056, 0.043, ua, 1, 0.04⟩,
    ⟨⟨s * 0.262 * sh, 1.14, 0⟩, ⟨s * 0.302 * sh, 0.90, 0.02⟩, 0.041, 0.029, fa, sleeves, 0.015⟩,
    ⟨⟨s * 0.306 * sh, 0.875, 0.024⟩, ⟨s * 0.312 * sh, 0.80, 0.036⟩, 0.030, 0.022, fa, 0, 0.018⟩,
    ⟨⟨s * 0.290 * sh, 0.865, 0.045⟩, ⟨s * 0.286 * sh, 0.815, 0.062⟩, 0.012, 0.010, fa, 0, 0.012⟩,
    ⟨⟨s * 0.092 * hip, 0.90, 0⟩, ⟨s * 0.104, 0.50, 0.008⟩, 0.088 * hip, 0.058, th, 2, 0.035⟩,
    ⟨⟨s * 0.104, 0.50, 0.002⟩, ⟨s * 0.108, 0.12, -0.012⟩, 0.057, 0.042, th + 1, 2, 0.02⟩,
    ⟨⟨s * 0.110, 0.055, -0.045⟩, ⟨s * 0.118, 0.043, 0.135⟩, 0.045, 0.036, th + 2, 4, 0.02⟩] : Array Prim)
  base ++ hair ++ limb 1 3 4 7 ++ limb (-1) 5 6 10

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

/-- Surface nets over a grid with cells of size `s`. `work` is scratch memory. -/
def build (style : Nat) (work : UInt32) : BaseIO Unit := do
  let ps := prims style
  let s := 0.0165
  let nx : UInt32 := 48; let ny : UInt32 := 116; let nz : UInt32 := 24
  let o : V3 := ⟨-0.39, -0.02, -0.18⟩
  let at' := fun (x y z : UInt32) => work + (x + nx * (y + ny * z)) * 8
  -- sample the field; a coarse test skips cells far from the body
  for z in [0:nz.toNat] do for y in [0:ny.toNat] do
    let py := o.y + y.toFloat * s
    let near := ps.filter fun q => fmin q.a.y q.b.y - 0.2 < py && py < fmax q.a.y q.b.y + 0.2
    for x in [0:nx.toNat] do
      storeF32 (at' x.toUInt32 y.toUInt32 z.toUInt32) (sdf near ⟨o.x + x.toFloat * s, py, o.z + z.toFloat * s⟩)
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
      let p : V3 := ⟨o.x + (x.toFloat + q.x * m) * s, o.y + (y.toFloat + q.y * m) * s, o.z + (z.toFloat + q.z * m) * s⟩
      let near := ps.filter fun q => fmin q.a.y q.b.y - 0.2 < p.y && p.y < fmax q.a.y q.b.y + 0.2
      let ep := 0.004
      let n := (⟨sdf near ⟨p.x + ep, p.y, p.z⟩ - sdf near ⟨p.x - ep, p.y, p.z⟩, sdf near ⟨p.x, p.y + ep, p.z⟩ - sdf near ⟨p.x, p.y - ep, p.z⟩, sdf near ⟨p.x, p.y, p.z + ep⟩ - sdf near ⟨p.x, p.y, p.z - ep⟩⟩ : V3).norm
      -- nearest part gives region and bone, the nearest part on another bone gives the blend
      let (d1, i1) := near.foldl (init := (10.0, near[0]!)) fun acc q => let d := capD p q; if d < acc.1 then (d, q) else acc
      let (d2, b2) := near.foldl (init := (10.0, i1.bone)) fun acc q => if q.bone == i1.bone then acc else let d := capD p q; if d < acc.1 then (d, q.bone) else acc
      let w := 0.5 * smoothF 0.045 0.0 (d2 - d1)
      -- hair stays off the face
      let reg := if i1.region == 3 && p.z > 0.045 && p.y < 1.735 then 0 else i1.region
      -- a straight hem between shirt and trousers
      let reg := if i1.bone ≤ 1 && (reg == 1 || reg == 2) then (if p.y > 0.985 then 1 else 2) else reg
      store32 (at' x y z + 4) (← count)
      vert p.x p.y p.z n.x n.y n.z 0 0 0 (Mat.mk reg i1.bone b2 (w * 255.0).toUInt32)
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
end Human

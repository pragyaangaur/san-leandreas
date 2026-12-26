import SL.Game.Phys
/-! # People: looks, poses and drawing -/
open Mem

namespace Person

@[inline] def rgb24 (r g b : UInt32) : UInt32 := r * 65536 + g * 256 + b
def skins : Array UInt32 := #[rgb24 236 192 164, rgb24 214 160 126, rgb24 176 122 88, rgb24 138 92 64, rgb24 98 64 46, rgb24 244 208 182]
def tops : Array UInt32 := #[rgb24 200 74 62, rgb24 58 96 142, rgb24 236 232 222, rgb24 64 66 72, rgb24 226 178 74, rgb24 84 136 104, rgb24 150 100 160, rgb24 224 132 96, rgb24 120 160 190, rgb24 40 44 60]
def legs : Array UInt32 := #[rgb24 52 64 92, rgb24 40 40 44, rgb24 150 130 104, rgb24 92 96 104, rgb24 70 84 112, rgb24 186 176 156]
def hairs : Array UInt32 := #[rgb24 38 28 22, rgb24 70 48 32, rgb24 120 84 50, rgb24 196 160 100, rgb24 24 22 24, rgb24 150 146 142]
def pick (a : Array UInt32) (s k : UInt32) : UInt32 := a.getD (rndI s k a.size.toUInt32).toNat 0

/-- a citizen with random looks -/
def make (seed : UInt32) (id : Nat) (p : V3) (yaw : Float) : Ped :=
  { p, yaw, id, ph := rnd seed 9 * 6.0, style := #[0, 0, 1, 1, 2, 3, 3, 4, 5, 6].getD (rndI seed 1 10).toNat 0, skin := pick skins seed 2, top := pick tops seed 3, leg := pick legs seed 4, hair := pick hairs seed 5,
    walkT := rnd seed 6 }
def cop (id : Nat) (p : V3) (yaw : Float) (gun : Nat) : Ped :=
  { make (id * 7 + 3).toUInt32 id p yaw with role := 1, act := .chase, style := 7, top := rgb24 36 46 78, leg := rgb24 26 30 44, gun, hp := 90 }
def thug (id : Nat) (p : V3) (yaw : Float) : Ped :=
  { make (id * 5 + 1).toUInt32 id p yaw with role := 2, act := .idle, style := if id % 3 == 0 then 6 else if id % 3 == 1 then 4 else 0, top := rgb24 120 40 140, leg := rgb24 34 32 40, gun := if id % 3 == 0 then 2 else 1, hp := 80 }
def hero : Ped := { style := 0, skin := rgb24 198 146 112, top := rgb24 226 112 62, leg := rgb24 44 54 82, hair := rgb24 30 24 22, role := 4, hp := 100 }

@[inline] def rx (a : Float) : Quat := ⟨(a * 0.5).sin, 0, 0, (a * 0.5).cos⟩
@[inline] def ry (a : Float) : Quat := ⟨0, (a * 0.5).sin, 0, (a * 0.5).cos⟩
@[inline] def rz (a : Float) : Quat := ⟨0, 0, (a * 0.5).sin, (a * 0.5).cos⟩

/-- Local bone rotations, the turn of the whole body and the height of the hips above their place in the rest pose. -/
def pose (p : Ped) (time : Float) : Array Quat × Quat × Float := Id.run do
  let sp := p.spd
  let run := smoothF 2.2 5.0 sp
  let k := sat (sp / 1.3)
  let s := p.ph.sin; let c := p.ph.cos
  let amp := k * (0.46 + 0.42 * run)
  let breath := (time * 1.7 + p.id.toFloat).sin * 0.012
  let armA := amp * (0.8 + 0.3 * run)
  let knee := fun (ph : Float) => k * (0.12 + (0.62 + 0.9 * run) * fmax 0.0 (-(ph + 0.55).sin * 0.5 + 0.35 + 0.35 * (ph + 2.2).cos))
  let mut hips := rx (0.05 * run)
  let mut chest := (rx (0.04 + 0.16 * run + breath)).mul (ry (-0.16 * amp * s))
  let mut head := (rx (-0.02 - 0.12 * run)).mul (ry (0.1 * amp * s))
  let mut la := (rx (armA * s + 0.066)).mul (rz 0.013)
  let mut le := rx (-(0.18 + 1.25 * run * k))
  let mut ra := (rx (-armA * s - 0.042)).mul (rz (-0.022))
  let mut re := rx (-(0.18 + 1.25 * run * k))
  let mut ll := rx (-amp * s - 0.10 * run)
  let mut lk := rx (knee p.ph)
  let mut lf := rx (0.18 * amp * c)
  let mut rl := rx (amp * s - 0.10 * run)
  let mut rk := rx (knee (p.ph + pi))
  let mut rf := rx (-0.18 * amp * c)
  let mut y := -0.02 * k + 0.035 * amp * (2.0 * p.ph).cos - 0.03 * run
  let mut root := Quat.one
  if p.crouch > 0.0 then
    let q := p.crouch
    y := y - 0.30 * q
    ll := (rx (-0.95 * q)).mul ll; rl := (rx (-0.55 * q)).mul rl
    lk := (rx (1.35 * q)).mul lk; rk := (rx (1.25 * q)).mul rk
    chest := (rx (0.22 * q)).mul chest
  if p.aim > 0.01 then
    let a := p.aim
    let up := -(pi * 0.5) - (p.walkT) -- walkT holds the pitch while aiming
    if p.gun == 1 then
      ra := ((rx (up * a)).mul (rz (-0.06))); re := rx (-0.04)
      la := ((rx (up * a * 0.94)).mul (rz (-0.40 * a))); le := rx (-0.35 * a)
    else
      ra := ((rx (up * a * 0.72)).mul (rz (0.10 * a))); re := rx (up * 0.24 * a - 0.1)
      la := ((rx (up * a * 0.95)).mul (rz (-0.52 * a))); le := rx (-0.22 * a)
    chest := (ry (0.12 * a)).mul (rx 0.04)
  if p.act == .idle && p.aim < 0.1 && sp < 0.2 && p.crouch < 0.1 then
    -- weight on one leg, and hands that move while the person speaks
    let q := (time * 0.45 + p.id.toFloat).sin
    hips := rz (0.035 * q)
    chest := (rx (0.02 + breath)).mul (rz (-0.05 * q))
    la := (rx 0.04).mul (rz 0.13); ra := (rx 0.02).mul (rz (-0.13)); le := rx (-0.28); re := rx (-0.24)
    ll := rz (0.05 + 0.02 * q); rl := rz (-0.07 + 0.02 * q); lk := rx 0.06; rk := rx 0.03
    if p.talk > 0.0 then
      let a := (time * 3.1).sin; let b := (time * 2.3 + 1.0).sin
      ra := (rx (-0.42 - 0.16 * a)).mul (rz (-0.20)); re := (rx (-1.35 - 0.30 * b)).mul (ry (-0.25 * a))
      if p.id % 2 == 1 then la := (rx (-0.30 + 0.12 * b)).mul (rz 0.18); le := rx (-1.25 + 0.25 * a)
      head := (rx (0.05 * b)).mul (ry (0.07 * a)); chest := (rx 0.05).mul (ry (0.06 * b))
  match p.act with
  | .sit =>
    y := -0.42
    ll := (rx (-1.42)).mul (rz 0.10); rl := (rx (-1.42)).mul (rz (-0.10)); lk := rx 1.15; rk := rx 1.15
    lf := rx 0.1; rf := rx 0.1
    la := (rx (-0.95)).mul (rz (-0.12)); ra := (rx (-0.95)).mul (rz 0.12); le := rx (-0.55); re := rx (-0.55)
    chest := rx (-0.18); head := rx 0.12; hips := rx (-0.08)
  | .cower =>
    y := -0.46
    ll := rx (-1.75); rl := rx (-1.6); lk := rx 2.1; rk := rx 2.0; lf := rx (-0.3); rf := rx (-0.3)
    chest := rx 0.75; head := rx 0.5; la := (rx (-2.3)).mul (rz (-0.4)); ra := (rx (-2.3)).mul (rz 0.4); le := rx (-1.5); re := rx (-1.5)
  | .hands =>
    let q := 0.05 * (time * 9.0 + p.id.toFloat).sin
    la := (rx (-2.55 + q)).mul (rz 0.35); ra := (rx (-2.55 - q)).mul (rz (-0.35)); le := rx (-0.75); re := rx (-0.75)
    chest := rx (-0.04); head := rx 0.10; ll := rz 0.05; rl := rz (-0.06); lk := rx 0.12; rk := rx 0.10
  | .phone =>
    ra := (rx (-0.75)).mul (rz (-0.30)); re := (rx (-2.35)).mul (ry 0.25); head := (rx 0.06).mul (rz (-0.10))
  | .down =>
    let f := p.fall
    root := rx (-f * pi * 0.5)
    y := -0.80 * f
    let u := 1.0 - f
    la := (rx (-2.4 * u - 0.3)).mul (rz (0.9)); ra := (rx (-2.0 * u)).mul (rz (-1.1)); le := rx (-0.5); re := rx (-0.8 * u - 0.2)
    ll := rx (-0.7 * u - 0.1); rl := rx (-0.25); lk := rx (0.9 * u + 0.25); rk := rx (0.5); chest := rx (-0.12 * u); head := rx (-0.3 * u)
  | _ => pure ()
  if p.load > 0.0 && p.act != .sit then
    -- the left hand goes down to the belt and comes back with a magazine
    let a := (p.load * pi).sin
    la := (rx (-0.75 + 0.55 * a)).mul (rz (-0.28 + 0.35 * a)); le := rx (-1.45 + 0.55 * a)
    ra := (rx (-0.70)).mul (rz 0.05); re := rx (-1.05); head := rx (0.22 * a)
  if p.punch > 0.0 then
    let a := (p.punch * pi).sin
    let e := rx (-1.45 * a - 0.5)
    if p.id % 2 == 0 || (time * 2.0).sin > 0.0 then ra := e; re := rx (-1.6 * (1.0 - a)) else la := e; le := rx (-1.6 * (1.0 - a))
    chest := ry (0.45 * a)
  if !p.ground && p.act != .sit && p.act != .down then
    ll := rx (-0.75); lk := rx 0.95; rl := rx (-0.1); rk := rx 0.55
    if p.aim < 0.1 then la := (rx (-0.4)).mul (rz 0.75); ra := (rx (-0.2)).mul (rz (-0.75))
  if p.swim then
    root := rx 1.2; y := -0.65
    la := (rx (-2.4 + 0.9 * s)).mul (rz (0.3)); ra := (rx (-2.4 - 0.9 * s)).mul (rz (-0.3)); le := rx (-0.3); re := rx (-0.3)
    ll := rx (0.3 * (3.0 * p.ph).sin); rl := rx (-0.3 * (3.0 * p.ph).sin); lk := rx 0.2; rk := rx 0.2; head := rx (-0.9)
  return (#[hips, chest, head, la, le, ra, re, ll, lk, lf, rl, rk, rf], root, y)

/-- Write the bones of a person and add the instance. `up` tilts the body with a vehicle. -/
def draw (s : R.Stage) (p : Ped) (base : Quat) (dt time : Float) (distant := false) : BaseIO Unit := do
  let row ← load32 s.bones
  if row ≥ 128 then return
  store32 s.bones (row + 1)
  let (loc, root, dy) := pose p time
  let q0 := base.mul root
  let mut rots : Array Quat := #[]
  let mut poss : Array V3 := #[]
  for k in [0:13] do
    let pa := Human.parents[k]!
    let j := Human.joints[k]!
    let (r, t) := if k == 0 then (q0.mul loc[0]!, p.p + base.rot ⟨0, dy, 0⟩ + q0.rot j)
      else (rots[pa]!.mul loc[k]!, poss[pa]! + rots[pa]!.rot (j - Human.joints[pa]!))
    rots := rots.push r; poss := poss.push t
    let o := t - r.rot j
    R.rows (s.bones + 16 + (row * 40 + k.toUInt32 * 3) * 16) (r.rot ⟨1, 0, 0⟩) (r.rot ⟨0, 1, 0⟩) (r.rot ⟨0, 0, 1⟩) o
  let d := dt * p.v
  -- The sign bit of the packed top colour selects Theo’s jacket.
  let top := if p.role == 4 then -p.top.toFloat else p.top.toFloat
  -- Skinned geometry uses the bone atlas instead of a model matrix. Its first column
  -- carries the speech envelope, blink offset and costume number.
  let phase := p.id.toFloat * 0.871
  let jaw := p.talk * sat (0.34 + 0.31 * (time * 24.0 + phase).sin + 0.31 * (time * 37.0).sin)
  R.add s (R.pedL + 2 * p.style.toUInt32 + (if distant then 1 else 0)) ⟨jaw, phase, p.style.toFloat⟩ V3.zero V3.zero p.p V3.zero p.skin.toFloat top p.leg.toFloat p.hair.toFloat row.toFloat d.x d.y d.z
  if p.gun > 0 && p.act != .hands && p.act != .phone && p.act != .sit && p.act != .down && p.act != .cower && !p.swim then
    let r := rots[6]!
    let hand := poss[6]! + r.rot (⟨-0.312, 0.835, 0.045⟩ - Human.joints[6]!)
    let w := r.mul (rx (pi * 0.5))
    let m := if p.gun == 1 then Props.pistol else if p.gun == 4 then Props.tube else Props.rifle
    if p.gun != 5 then R.add s m.toUInt32 (w.rot ⟨1, 0, 0⟩) (w.rot ⟨0, 1, 0⟩) (w.rot ⟨0, 0, 1⟩) hand d 1 1 1 0 0 0 1 0

end Person

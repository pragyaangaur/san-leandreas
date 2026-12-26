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

/-- Phase is distance in strides. A footfall occurs at each multiple of π. -/
def strideLength (p : Ped) (speed : Float) : Float :=
  (0.65 + 0.25 * smoothF 0.65 2.8 speed + 0.68 * smoothF 2.8 7.5 speed)
    * (1.0 - 0.31 * p.crouch)

def advance (p : Ped) (speed dt : Float) : Float :=
  let step := strideLength p speed
  p.ph + (if speed > 0.15 then pi * speed * dt / step else 0)

/-- Track the ground during stance. During swing use a Hermite curve with
matching endpoint velocities, first folding the knee and then reaching forward.
Return the ankle's reach, lift and foot pitch. -/
def ankle (phase stride run : Float) : Float × Float × Float :=
  let t := fractF (phase / (2*pi))
  let stance := 0.52 - 0.24 * run
  let swing := sat ((t - stance) / (1 - stance))
  let u := swing * swing * (3 - 2*swing)
  let wave := (pi * swing).sin
  let reach := stride * (stance - 2*t + 2*u)
  let lift := (0.092 + 0.295 * run) * wave * wave * (1.42 - 0.94 * swing)
  let toe := smoothF (stance * 0.61) stance t * smoothF 0.75 0.16 swing
  let pitch := (0.39 + 0.77*run) * toe - 0.19 * smoothF 0.55 0.92 swing * smoothF 1.0 0.9 swing
  (reach, lift + (0.093 * pitch.sin), pitch)

/-- Two-link solve with the lengths of the thigh and shin in Human.joints. -/
def legAngles (z down : Float) : Float × Float :=
  let d2 := clampF (down*down + z*z) 0.006 0.6718
  let c := clampF ((d2 - 0.42*0.42 - 0.4*0.4) / (2*0.42*0.4)) (-1) 1
  let s := (fmax 0 (1-c*c)).sqrt
  let bend := Float.atan2 s c
  (-(Float.atan2 z down) - Float.atan2 (0.4*s) (0.42 + 0.4*c), bend)


/-- Jaw opening and lip rounding for a letter. Lines are silent, so use the
subtitle clock to interpolate between mouth shapes, pausing on punctuation. -/
def mouth (text : String) (i : Nat) : BaseIO (Float × Float) := do
  if i ≥ text.length then return (0, 0)
  let c := (← Root.strByte text i.toUInt32) ||| 32
  if c == 111 || c == 117 || c == 119 then return (0.62, 1)
  if c == 97 then return (0.96, 0)
  if c == 101 || c == 105 then return (0.57, -0.38)
  if c == 109 || c == 98 || c == 112 || c < 97 || c > 122 then return (0, 0)
  return (0.22, 0.04)

def performance (p : Ped) (w : World) (speaks : Bool) : BaseIO Ped := do
  if !w.scene then return p
  let some (_, text) := w.lines[0]? | return p
  let t := w.lineT
  let len := text.length.toFloat
  let duration := lineTime text
  let env := smoothF 0 0.33 t * smoothF duration (duration - 0.42) t
  let accent := env * (0.45 + 0.55 * (t * 4.5 + p.style.toFloat * 1.7).sin)
  if !speaks then return { p with expression := -0.33 * accent }
  let x := sat ((t - 0.12) / (duration - 0.4)) * len
  let i := x.toUInt32.toNat
  let (a, b) ← mouth text i
  let (c, d) ← mouth text (i+1)
  let u := smoothF 0 1 (fractF x)
  return { p with talk := env, expression := accent, jaw := env * (a + (c-a)*u), roundLip := env * (b + (d-b)*u) }

/-- Local bone rotations, the turn of the whole body and the height of the hips above their place in the rest pose. -/
def pose (p : Ped) (time : Float) : Array Quat × Quat × Float := Id.run do
  let sp := p.spd
  let run := smoothF 2.6 6.4 sp
  let k := smoothF 0.1 1.1 sp
  let s := p.ph.sin; let c := p.ph.cos
  let stride := strideLength p sp
  let (lz, ly, lp) := ankle p.ph stride run
  let (rz', ry', rp) := ankle (p.ph + pi) stride run
  -- Lower the pelvis at contact so the supporting knee can yield.
  let reach := fun (z lift : Float) => (fmax 0.1 (0.815*0.815 - z*z)).sqrt + lift
  let bounce := 0.788 - 0.029 * run - (0.022 + 0.05 * run) * (2*p.ph - 0.46).cos
  let mut y := k * (fmin bounce (fmin (reach lz ly) (reach rz' ry')) - 0.82)
  let (lh, ln) := legAngles (k*lz) (0.82 + y - k*ly)
  let (rh, rn) := legAngles (k*rz') (0.82 + y - k*ry')
  let mut ll := rx lh; let mut lk := rx ln; let mut lf := rx (k*lp - lh - ln)
  let mut rl := rx rh; let mut rk := rx rn; let mut rf := rx (k*rp - rh - rn)
  let breath := (time * 1.7 + p.id.toFloat).sin * 0.014
  let twist := k * (0.085 + 0.052 * run) * c
  let bank := clampF (p.v.dot (dirY (p.yaw + pi*0.5)) * 0.052) (-0.27) 0.27
  let roll := k * (0.038 - 0.021*run) * s
  let mut hips := (ry (-twist)).mul (rz roll)
  let mut chest := ((rx (0.035 + 0.23 * run + breath)).mul (ry (2.1*twist))).mul (rz (-1.55*roll - bank))
  let mut head := ((rx (-0.02 - 0.17 * run - breath*0.6)).mul (ry (-twist + bank*0.55))).mul (rz (0.45*roll + bank*0.6))
  let arm := k * (0.31 + 0.49 * run) * (p.ph - 0.26).cos
  let elbow := 0.28 + 0.91 * run
  let lead := k * (0.145 + run*0.18) * (p.ph + 0.35).cos
  let mut la := (rx (arm + 0.09 + 0.13*run)).mul (rz 0.045)
  let mut le := (rx (-elbow + lead)).mul (rz (-0.14 - 0.23*run))
  let mut ra := (rx (-arm + 0.07 + 0.13*run)).mul (rz (-0.045))
  let mut re := (rx (-elbow - lead)).mul (rz (0.14 + 0.23*run))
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
    -- Offset the shoulders against the loaded hip. An emphasis travels
    -- from the chest through the elbow before the hand settles again.
    let seed := p.id.toFloat + 2.11*p.style.toFloat
    let q := (time * 0.91 + seed).sin
    let a := (time * 2.83 + seed).sin
    let b := (time * 3.77 + seed).cos
    let g := p.talk * (0.54 + 0.34*a + 0.12*b)
    let other := p.talk * (if p.style % 2 == 1 then 0.62 else 0.27) * (1 - 0.65*a)
    let beat := p.expression
    hips := rz (0.029 * q)
    chest := ((rx (0.024 + breath + 0.05*g)).mul (rz (-0.054 * q))).mul (ry (0.045*q + 0.13*(g-other)))
    head := ((rx (-0.046 - breath + 0.058*beat + 0.018*b)).mul (ry (-0.028*q - 0.087*(g-other) + 0.029*a))).mul (rz (0.055*q + 0.042*beat))
    la := (rx (0.08 - 0.45*other + breath)).mul (rz (0.06 + 0.21*other))
    ra := (rx (0.045 - 0.62*g - breath)).mul (rz (-0.072 - 0.29*g))
    le := (rx (-0.31 - 1.12*other + 0.07*q)).mul (rz (-0.16 - 0.42*other))
    re := ((rx (-0.29 - 1.21*g - 0.19*p.talk*b)).mul (rz (0.14 + 0.54*g))).mul (ry (-0.65*g))
    ll := rz (0.05 - 0.027*q); rl := rz (-0.07 - 0.027*q); lk := rx 0.06; rk := rx 0.03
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
  let sway := if p.act == .sit || !p.ground || p.swim || p.act == .down then 0.0
    else 0.025 * p.ph.sin * smoothF 0 1 p.spd * smoothF 7 2 p.spd
  let mut rots : Array Quat := #[]
  let mut poss : Array V3 := #[]
  for k in [0:13] do
    let pa := Human.parents[k]!
    let j := Human.joints[k]!
    let (r, t) := if k == 0 then (q0.mul loc[0]!, p.p + base.rot ⟨sway, dy, 0⟩ + q0.rot j)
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
  let grip := if p.act == .hands || p.act == .cower then 0.04 else
    0.36 + 0.53 * smoothF 0.5 6.0 p.spd + 0.07 * (phase + 1.82*time).sin - 0.26 * p.talk
  let fist := if p.punch > 0 then 1.0 else grip
  let hands : V3 := ⟨fist, if p.gun > 0 then 0.94 else fist, 0⟩
  R.add s (R.pedL + 2 * p.style.toUInt32 + (if distant then 1 else 0)) ⟨p.jaw, phase, p.style.toFloat⟩ ⟨p.roundLip, p.expression, p.talk⟩ hands p.p V3.zero p.skin.toFloat top p.leg.toFloat p.hair.toFloat row.toFloat d.x d.y d.z
  if p.gun > 0 && p.act != .hands && p.act != .phone && p.act != .sit && p.act != .down && p.act != .cower && !p.swim then
    let r := rots[6]!
    let hand := poss[6]! + r.rot (⟨-0.312, 0.835, 0.045⟩ - Human.joints[6]!)
    let w := r.mul (rx (pi * 0.5))
    let m := if p.gun == 1 then Props.pistol else if p.gun == 4 then Props.tube else Props.rifle
    if p.gun != 5 then R.add s m.toUInt32 (w.rot ⟨1, 0, 0⟩) (w.rot ⟨0, 1, 0⟩) (w.rot ⟨0, 0, 1⟩) hand d 1 1 1 0 0 0 1 0

end Person

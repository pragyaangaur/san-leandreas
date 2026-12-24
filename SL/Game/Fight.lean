import SL.Game.Person
/-! # Damage, shots, explosions and the police record -/
open Map World

namespace Fight

def smoke (p v : V3) (n : Nat) (r0 r1 life a : Float) (c : V3) : G Unit := do
  for _ in [0:n] do
    let w : V3 := ⟨← randR (-1) 1, ← randR (-0.3) 1, ← randR (-1) 1⟩
    puff { p := p + (r0 * 0.6) • w, v := v + 0.8 • w, life := life * (← randR 0.6 1.2), r0, r1, c, a, seed := ← rand }
def sparks (p n : V3) (k : Nat) : G Unit := do
  for _ in [0:k] do
    let w : V3 := ⟨← randR (-1) 1, ← randR (-0.4) 1, ← randR (-1) 1⟩
    puff { p, v := 3.0 • (n + w), life := ← randR 0.15 0.45, r0 := 0.05, r1 := 0.015, c := ⟨9, 5, 1.6⟩, a := 1, kind := 1, grav := 9 }

/-- Add to the police record of the player. `cap` is the highest level that this kind of crime can reach, so a stolen car never brings a helicopter. An officer who sees the crime counts double. Without one, a citizen has to phone the police first, and the player can stop that call. -/
def crime (k cap : Float) (loud : Bool := false) : G Unit := modify fun s =>
  if s.noHeat || s.over > 0.0 || k ≤ 0.0 then s else
  let me := s.me.p
  let officer := s.peds.any (fun p => p.role == 1 && p.act != .down && p.p.dist me < 60.0) || s.cars.any (fun c => c.role == 3 && !c.dead && c.b.p.dist me < 60.0)
  let h := s.heat
  let k := if officer then 2.0 * k else k
  let raised : World :=
    let to := if h < 1.0 then (if h + k ≥ 0.5 then 1.0 else h + k) else h + 0.8 * k / (1.0 + 0.35 * h)
    let to := fmax h (fmin to (fmin cap 5.0))
    { s with heat := to, seen := fmax s.seen (6.0 + 5.0 * to), lastSeen := if h < 1.0 || officer then me else s.lastSeen, known := if h < 1.0 || officer then s.inCar else s.known, copT := if h < 1.0 && to ≥ 1.0 then 4.0 else s.copT }
  let near := fun (r : Float) => s.peds.any (fun p => p.role == 0 && p.act != .down && p.p.dist me < r) || s.cars.any (fun c => c.role == 1 && c.b.p.dist me < r)
  if officer || loud then raised
  else if h ≥ 1.0 then (if near 45.0 then raised else s)
  else if s.tipId != 0 then { s with tipK := s.tipK + k, tipCap := fmax s.tipCap cap }
  else
    let (w, _) := s.peds.foldl (init := ((0, 45.0) : Nat × Float)) fun (b : Nat × Float) q =>
      let d := q.p.dist me
      if q.role == 0 && !q.robbed && (q.act == .walk || q.act == .idle || q.act == .flee || q.act == .cower) && d > 5.0 && d < b.2 then (q.id, d) else b
    if w != 0 then
      { s with tipId := w, tipK := k, tipCap := cap, tipAt := me, note := "A witness is calling the police", noteT := 4.0,
               peds := s.peds.map fun q => if q.id == w then { q with act := .phone, t := 0.0, goal := me } else q }
    else if near 40.0 then raised else s

/-- leave money or a weapon on the ground -/
def drop (p : V3) (kind n : Nat) : G Unit := modify fun s =>
  { s with drops := (if s.drops.size ≥ 40 then s.drops.eraseIdxIfInBounds 0 else s.drops).push { p, kind, n } }

/-- what a beaten person leaves behind -/
def loot (p : Ped) : G Unit := do
  if p.robbed || p.role == 3 then return
  let a ← randR (-0.7) 0.7
  drop (p.p + ⟨a, 0, 0.6⟩) 0 ((if p.role == 0 then 8 else 25) + (← randN 40))
  if p.gun != 0 then drop (p.p + ⟨-a, 0, -0.5⟩) (if p.role == 2 && p.gun == 2 then 6 else p.gun) (if p.gun == 1 then 14 else 32)

def addJunk (kind : UInt32) (p : V3) (yaw scale : Float) (v w col : V3) (keep : Bool) : G Unit := do
  -- half sizes and mass of each kind of object
  let (h, m) : V3 × Float := match kind.toNat with
    | 3 => (⟨0.10, 3.7, 0.12⟩, 160) | 4 => (⟨0.14, 3.0, 0.2⟩, 180) | 5 => (⟨0.15, 0.36, 0.15⟩, 60) | 6 => (⟨0.85, 0.45, 0.28⟩, 45) | 7 => (⟨0.30, 0.5, 0.30⟩, 25)
    | 8 => (⟨0.19, 0.30, 0.19⟩, 4) | 9 => (⟨0.5, 0.5, 0.5⟩, 40) | 10 => (⟨0.30, 0.45, 0.30⟩, 60) | 13 => (⟨0.5, 1.2, 0.5⟩, 12) | 16 => (⟨1.7, 1.2, 0.6⟩, 260) | _ => (⟨0.4, 0.4, 0.4⟩, 30)
  let centred := kind == 9 || kind == 10 || kind == 14
  let h := scale • h
  let b : Body := { p := if centred then p else p + ⟨0, h.y, 0⟩, q := Quat.yaw yaw, v, w, h, m := m }
  modify fun s =>
    let js := if s.junk.size ≥ 90 then (match s.junk.findIdx? (!·.keep) with | some i => s.junk.eraseIdxIfInBounds i | none => s.junk) else s.junk
    { s with junk := js.push { kind, b, scale, col, keep, off := if centred then 0.0 else h.y } }

/-- hurt a person; `mine` marks harm done by the player -/
def hurtPed (i : Nat) (dmg : Float) (push : V3) (mine : Bool) : G Unit := do
  let s ← get
  let some p := s.peds[i]? | return
  if p.act == .down && p.hp ≤ 0.0 then return
  let hp := p.hp - dmg
  let heavy := push.len > 2.6 || hp ≤ 0.0
  let p' := { p with hp, cool := fmax p.cool 0.45, v := if heavy then push else p.v, t := 0.0,
                     act := if heavy then .down else if p.role == 0 then .flee else .chase, fall := if heavy then 0.05 else p.fall }
  set { s with peds := s.peds.set! i p' }
  if mine then
    if p.role == 1 then (if hp ≤ 0.0 then crime 0.7 5.0 else crime 0.25 3.6) else if p.role == 0 then (if hp ≤ 0.0 then crime 0.6 3.5 else crime 0.25 2.4)
    if hp ≤ 0.0 then modify fun s => { s with hitmark := 0.36, hitKind := 2 }
  if hp ≤ 0.0 && p.hp > 0.0 then loot p

def hurtMe (dmg : Float) (push : V3) : G Unit := do
  let s ← get
  if s.noHurt || s.over > 0.0 then return
  let soak := fmin s.armour (dmg * 0.7)
  set { s with armour := s.armour - soak, hurt := fmin 1.0 (s.hurt + dmg * 0.035),
               me := { s.me with hp := s.me.hp - (dmg - soak), v := if s.inCar == 0 then s.me.v + push else s.me.v } }

def hurtCar (i : Nat) (dmg : Float) (mine : Bool) : G Unit := modify fun s =>
  match s.cars[i]? with
  | none => s
  | some c =>
    if c.dead then s else
    let dmg := if c.role == 2 && s.noHurt then 0.0 else if c.role == 2 then dmg * 0.55 else dmg
    let hp := c.hp - dmg
    { s with cars := s.cars.set! i { c with hp, asleep := false, role := if c.role == 1 && mine then 5 else c.role, fire := if hp ≤ 0.0 && c.fire ≤ 0.0 then 4.0 else c.fire } }

mutual
partial def explode (p : V3) (power : Float) (mine : Bool) : G Unit := do
  sound 1 (sat (1.6 - (p.dist (← get).me.p) / 160.0))
  let far := p.dist (← get).me.p
  modify fun s => { s with shake := fmin 1.6 (s.shake + power * 1.5 * sat (1.0 - far / 70.0)), flash := 0.12 }
  for _ in [0:16] do
    let w : V3 := ⟨← randR (-1) 1, ← randR (-0.2) 1.2, ← randR (-1) 1⟩
    puff { p := p + (0.9 * power) • w, v := (5.0 * power) • w, life := ← randR 0.35 0.9, r0 := 0.9 * power, r1 := 3.2 * power, a := 1, kind := 2, seed := ← rand }
  for _ in [0:14] do
    let w : V3 := ⟨← randR (-1) 1, ← randR 0 1.6, ← randR (-1) 1⟩
    puff { p := p + (1.2 * power) • w, v := 2.4 • w, t := -0.12, life := ← randR 2.0 4.2, r0 := 1.2 * power, r1 := 5.0 * power, c := ⟨0.10, 0.095, 0.09⟩, a := 0.75, seed := ← rand }
  sparks (p + ⟨0, 0.6, 0⟩) ⟨0, 1.8, 0⟩ 26
  puff { p, v := V3.zero, life := 0.22, r0 := 14.0 * power, r1 := 18.0 * power, c := ⟨7, 3.4, 1.2⟩, a := 1, kind := 1 }
  let R := 9.0 * power
  for i in [0:(← get).peds.size] do
    let q := (← get).peds[i]!
    let d := q.p + ⟨0, 0.9, 0⟩ - p
    let l := d.len
    if l < R then
      let k := 1.0 - l / R
      hurtPed i (150.0 * k * power) ((12.0 * k) • (d.norm + ⟨0, 0.7, 0⟩)) mine
  let s ← get
  let d := s.me.p + ⟨0, 0.9, 0⟩ - p
  if d.len < R then
    let k := 1.0 - d.len / R
    hurtMe ((if s.inCar == 0 then 95.0 else 25.0) * k * power) ((9.0 * k) • (d.norm + ⟨0, 0.6, 0⟩))
  for i in [0:(← get).cars.size] do
    let c := (← get).cars[i]!
    let d := c.b.p - p
    let l := d.len
    if l < R + 1.5 then
      let k := sat (1.15 - l / (R + 1.5))
      let j := (c.b.m * 11.0 * k * power) • (d.norm + ⟨0, 0.75, 0⟩).norm
      let r : V3 := (-(0.55 : Float)) • (d.norm.flat) + ⟨0, -0.25, 0⟩
      modify fun s => { s with cars := s.cars.set! i { c with b := c.b.hit r j, asleep := false } }
      hurtCar i (125.0 * k * power) mine
  for i in [0:(← get).junk.size] do
    let q := (← get).junk[i]!
    let d := q.b.p - p
    let l := d.len
    if l < R && l > 0.05 then
      let k := 1.0 - l / R
      let v := (15.0 * k * power) • (d.norm + ⟨0, 0.6, 0⟩)
      let w := (6.0 * k) • (⟨d.z, 0.3, -d.x⟩ : V3).norm
      modify fun s => { s with junk := s.junk.set! i { q with b := { q.b with v := q.b.v + v, w := q.b.w + w }, rest := 0, hp := q.hp - 50.0 * k * power } }
  if mine then crime 0.5 4.4 true

/-- barrels that took enough damage blow up -/
partial def barrels : G Unit := do
  match (← get).junk.findIdx? (fun j => j.kind == 10 && j.hp ≤ 0.0) with
  | none => return
  | some i =>
    let j := (← get).junk[i]!
    modify fun s => { s with junk := s.junk.eraseIdxIfInBounds i }
    explode j.b.p 0.9 true
    barrels
end

/-- first crossing of a ray with an oriented box, or a large number -/
def rayBody (b : Body) (hy up : Float) (o d : V3) : Float :=
  let c := b.p + up • b.up
  let l := b.q.conj.rot (o - c); let e := b.q.conj.rot d
  let inv := fun (v : Float) => 1.0 / (if v.abs < 1e-6 then 1e-6 else v)
  let ax := (-b.h.x - l.x) * inv e.x; let bx := (b.h.x - l.x) * inv e.x
  let ay := (-hy - l.y) * inv e.y; let yb := (hy - l.y) * inv e.y
  let az := (-b.h.z - l.z) * inv e.z; let bz := (b.h.z - l.z) * inv e.z
  let t0 := fmax (fmax (fmin ax bx) (fmin ay yb)) (fmin az bz)
  let t1 := fmin (fmin (fmax ax bx) (fmax ay yb)) (fmax az bz)
  if t0 < t1 && t1 > 0.0 then fmax t0 0.0 else 1e9
/-- upright capsule of a person -/
def rayPed (p : Ped) (o d : V3) : Float :=
  let hh := if p.act == .down then 0.25 else if p.act == .cower || p.crouch > 0.5 then 0.6 else 0.9
  let c := p.p + ⟨0, hh, 0⟩
  let t := (c - o).dot d
  if t < 0.0 then 1e9 else
  let e := o + t • d - c
  if e.x * e.x + e.z * e.z < 0.11 && e.y.abs < hh then t else 1e9

/-- let the air out of one tyre -/
def burst (i w : Nat) : G Unit := do
  let s ← get
  let some c := s.cars[i]? | return
  let bit := (1 : UInt32) <<< w.toUInt32
  if c.flats &&& bit != 0 || (c.role == 2 && s.noHurt) then return
  if c.b.p.dist s.me.p < 60.0 then sound 0 0.5
  set { s with cars := s.cars.set! i { c with flats := c.flats ||| bit, asleep := false }, note := if c.role == 2 then "Tyre burst. A blue paint shop fixes it." else s.note, noteT := if c.role == 2 then 4.0 else s.noteT }

inductive Hit | none | map | car (i : Nat) | ped (i : Nat) | me | junk (i : Nat)

/-- what a ray meets first; the car with id `skip` is ignored -/
def trace (o d : V3) (max : Float) (skip : Nat) (mine : Bool) : G (Float × Hit) := do
  let s ← get
  let mut t ← Map.ray o d max
  let mut h := if t < max then Hit.map else Hit.none
  for i in [0:s.cars.size] do
    let c := s.cars[i]!
    if c.id != skip then
      let e := c.b.p - o
      if e.dot d > -4.0 then
        let u := rayBody c.b (if c.shape == 8 then 1.3 else 0.62) (if c.shape == 8 then 0.0 else 0.12) o d
        if u < t then t := u; h := .car i
  for i in [0:s.peds.size] do
    let p := s.peds[i]!
    if p.act != .sit && !(p.act == .down && p.hp ≤ 0.0) then
      let u := rayPed p o d
      if u < t then t := u; h := .ped i
  for i in [0:s.junk.size] do
    let u := rayBody s.junk[i]!.b s.junk[i]!.b.h.y 0.0 o d
    if u < t then t := u; h := .junk i
  if !mine && s.inCar == 0 then
    let u := rayPed s.me o d
    if u < t then t := u; h := .me
  return (t, h)

/-- a single bullet -/
def bullet (o d : V3) (dmg max : Float) (skip : Nat) (mine : Bool) (from' : V3) : G Unit := do
  let (t, h) ← trace o d max skip mine
  let p := o + t • d
  modify fun s => { s with tracers := s.tracers.push { a := from', b := p } }
  match h with
  | .none => pure ()
  | .map =>
    sparks p (-d) 3
    smoke p ⟨0, 0.4, 0⟩ 2 0.08 0.5 0.7 0.5 ⟨0.6, 0.57, 0.52⟩
  | .car i =>
    sparks p (-d) 5
    let c := (← get).cars[i]!
    if c.role == 2 then hurtMe (dmg * 0.35) V3.zero
    hurtCar i (dmg * 0.55) mine
    if mine then modify fun s => { s with hitmark := 0.18, hitKind := 0 }
    if mine && c.role != 0 && c.role != 6 && c.role != 5 && c.role != 7 then crime (if c.role == 3 then 0.3 else 0.15) (if c.role == 3 then 3.6 else 2.2)
    -- a bullet near a wheel bursts the tyre
    if c.shape != 8 then
      let sh := Cars.shapes[c.shape]!
      let l := c.b.q.conj.rot (p - c.b.p)
      for w in [0:4] do
        let z := if w < 2 then sh.zf else sh.zr
        if l.y < 0.05 && (l.z - z).abs < 0.42 && (l.x > 0.0) == (w % 2 == 0) then Fight.burst i w
  | .ped i =>
    let q := (← get).peds[i]!
    let head := p.y > q.p.y + 1.5
    smoke p (0.5 • d) 3 0.05 0.32 0.45 0.6 ⟨0.35, 0.03, 0.03⟩
    if mine then modify fun s => { s with hitmark := 0.2, hitKind := if head then 1 else 0 }
    hurtPed i (if head then dmg * (if mine then 4.0 else 2.6) else dmg) ((dmg * 0.05) • d) mine
  | .me => hurtMe dmg ((dmg * 0.04) • d)
  | .junk i =>
    sparks p (-d) 3
    let j := (← get).junk[i]!
    modify fun s => { s with junk := s.junk.set! i { j with hp := j.hp - dmg, rest := 0, b := j.b.hit (p - j.b.p) ((dmg * 2.0) • d) } }

/-- damage, time between shots, spread, bullets, range -/
def guns : Array (Float × Float × Float × Nat × Float) := #[(18, 0.45, 0, 0, 1.6), (26, 0.24, 0.007, 1, 160), (19, 0.095, 0.017, 1, 190), (13, 0.78, 0.055, 9, 60), (0, 1.25, 0, 0, 400), (0, 0.3, 0, 0, 40), (13, 0.062, 0.028, 1, 110), (95, 1.05, 0.001, 1, 600)]
def gunNames : Array String := #["FISTS", "PISTOL", "RIFLE", "SCATTER", "ROCKET", "LEVER", "BUZZER", "LONGSHOT"]
/-- bullets in one magazine, seconds to change it, and how far a shot lifts the view -/
def magSize : Array Nat := #[0, 12, 30, 6, 1, 0, 32, 5]
def loadTime : Array Float := #[0, 1.1, 1.7, 2.1, 1.9, 0, 1.4, 2.3]
def kick : Array Float := #[0, 0.020, 0.011, 0.055, 0.05, 0, 0.008, 0.075]
/-- weapons that work from a car window -/
def oneHand (g : Nat) : Bool := g == 1 || g == 2 || g == 6

/-- people nearby run away from a loud noise -/
def scare (p : V3) (r : Float) : G Unit := modify fun s =>
  { s with
    -- drivers close to it step on the gas
    cars := s.cars.map fun c => if c.role == 1 && c.b.p.dist p < r * 0.8 then { c with panic := 7.0 } else c
    peds := s.peds.map fun q => if q.role == 0 && q.act != .down && q.act != .sit && q.act != .phone && q.p.dist p < r
      then { q with act := if q.id % 5 == 0 then .cower else .flee, t := 0, goal := p } else q }
end Fight

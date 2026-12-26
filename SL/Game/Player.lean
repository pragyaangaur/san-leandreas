import SL.Game.Crowd
/-! # The player, all vehicles and the camera -/
open Mem World Fight

structure Input where
  ptr : UInt32 := 0
  mdx : Float := 0
  mdy : Float := 0
  wheel : Float := 0
  btn : UInt32 := 0
  clicked : UInt32 := 0
  w : Float := 1280
  h : Float := 720
  pad : Bool := false
  /-- no key counts, for scenes -/
  mute : Bool := false
  mx : Float := 0
  my : Float := 0
  /-- movement from keys or a gamepad: right and forward -/
  sx : Float := 0
  sy : Float := 0
  gas : Float := 0
  brake : Float := 0
  deriving Inhabited

namespace Input
def key (i : Input) (k : UInt32) : BaseIO Bool := return !i.mute && (← load8 (i.ptr + k)) != 0
def hit (i : Input) (k : UInt32) : BaseIO Bool := return !i.mute && (← load8 (i.ptr + 256 + k)) != 0
def fl (p k : UInt32) : BaseIO Float := loadF32 (p + 512 + k * 4)
/-- the arrow keys belong to the sandbox menu while it is open -/
def read (p : UInt32) (arrows : Bool) : BaseIO Input := do
  GL.input p
  let i : Input := { ptr := p, mdx := ← fl p 0, mdy := ← fl p 1, wheel := ← fl p 2, btn := (← fl p 3).toUInt32, clicked := (← fl p 4).toUInt32, w := ← fl p 5, h := ← fl p 6,
                     mx := ← fl p 7, my := ← fl p 8, pad := (← fl p 10) > 0.5 }
  let ax := fun (a b : Bool) => (if a then 1.0 else 0.0) - (if b then 1.0 else 0.0)
  let ar := fun (k : UInt32) => (do return arrows && (← i.key k) : BaseIO Bool)
  let kx := ax ((← i.key 68) || (← ar 39)) ((← i.key 65) || (← ar 37))
  let ky := ax ((← i.key 87) || (← ar 38)) ((← i.key 83) || (← ar 40))
  if !i.pad then return { i with sx := kx, sy := ky, gas := fmax ky 0.0, brake := fmax (-ky) 0.0 }
  -- a standard gamepad: sticks at 11 to 14 and buttons from 15
  let lt ← fl p 21; let rt ← fl p 22
  let b := fun (k : UInt32) => (do return decide ((← fl p (15 + k)) > 0.5) : BaseIO Bool)
  let btn := i.btn ||| (if ← b 7 then (1 : UInt32) else 0) ||| (if ← b 6 then (4 : UInt32) else 0)
  return { i with sx := clampF (kx + (← fl p 11)) (-1) 1, sy := clampF (ky - (← fl p 12)) (-1) 1, mdx := i.mdx + 16.0 * (← fl p 13), mdy := i.mdy + 11.0 * (← fl p 14),
                  gas := fmax (fmax ky 0.0) rt, brake := fmax (fmax (-ky) 0.0) lt, btn }
end Input

namespace Player

/-- objects of the city that break when a car hits them -/
def breaks (k : UInt32) : Bool := k == 3 || k == 4 || k == 5 || k == 6 || k == 7 || k == 8 || k == 13 || k == 16
def isTree (k : UInt32) : Bool := k ≤ 2
/-- radius of the post or trunk that stops somebody on foot, and its height -/
def post (k : UInt32) : Float × Float := match k with
  | 0 => (0.26, 9) | 1 => (0.20, 9) | 2 => (0.22, 9) | 3 => (0.13, 9) | 4 => (0.11, 9) | 5 => (0.17, 0.75) | 6 => (0.24, 0.5) | 7 => (0.31, 1.0) | _ => (0, 0)

/-- Height of the body of a car at the point p, and whether p is above the body. The line runs over the nose, the bonnet, the windscreen, the roof and the tail. -/
def carTop (c : Car) (p : V3) : Float × Bool :=
  let sh := Cars.shapes[min c.shape 7]!
  let l := c.b.q.conj.rot (p - c.b.p)
  let e := sh.len * 0.5; let w := sh.wid * 0.5
  let z := clampF l.z (-e) e
  let mix := fun (z0 h0 z1 h1 : Float) => h0 + (h1 - h0) * sat ((z - z0) / (z1 - z0))
  let h := if z > sh.za then mix e sh.nose sh.za sh.cowl else if z > sh.zb then mix sh.za sh.cowl sh.zb sh.roof
    else if z > sh.zc then sh.roof else if z > sh.zd then mix sh.zc sh.roof sh.zd sh.deck else mix sh.zd sh.deck (-e) sh.tail
  (c.b.p.y + (h - Phys.comY) * c.b.up.y + z * c.b.fwd.y + clampF l.x (-w) w * c.b.left.y, l.x.abs < w + 0.06 && l.z.abs < e + 0.06)

def initCells : G Unit := do
  let s ← get
  let mut a : Array (Array UInt32) := Array.replicate (128 * 128) #[]
  let sp := s.l.plan.spots
  for h : i in [0:sp.size] do
    let q := sp[i]
    if breaks q.kind || isTree q.kind then
      let c := Map.cellIdx q.pos.x q.pos.z
      let mut seen := #[c]
      a := a.modify c.toNat (·.push i.toUInt32)
      for (dx, dz) in [(2.5, 0.0), (-2.5, 0.0), (0.0, 2.5), (0.0, -2.5)] do
        let e := Map.cellIdx (q.pos.x + dx) (q.pos.z + dz)
        if !seen.contains e then
          seen := seen.push e
          a := a.modify e.toNat (·.push i.toUInt32)
  set { s with cells := a, gone := Array.replicate sp.size 0.0, parkGone := Array.replicate s.l.plan.parked.size 0.0 }

/-- cars against trees and street furniture -/
def furniture (c : Car) : G (Car × Float) := do
  let s ← get
  let mut c := c
  let mut hard := 0.0
  let v := c.b.v
  let sp := v.len
  if sp < 0.4 then return (c, 0.0)
  let f := c.b.fwd
  let probe := c.b.p + ((if v.dot f > 0.0 then 1.0 else -1.0) * c.b.h.z * 0.8) • f
  for i in s.cells.getD (Map.cellIdx probe.x probe.z).toNat #[] do
    let k := i.toNat
    if s.gone.getD k 1.0 ≤ 0.0 then
      let q := s.l.plan.spots[k]!
      let e := q.pos - c.b.p
      if e.y.abs < 3.0 then
        let l := c.b.q.conj.rot e
        let r := if isTree q.kind then 0.22 * q.scale else 0.12
        if l.x.abs < c.b.h.x + r && l.z.abs < c.b.h.z + r then
          if isTree q.kind then
            -- a trunk stops the car: push out along the shallow side
            let px := c.b.h.x + r - l.x.abs; let pz := c.b.h.z + r - l.z.abs
            let n := if px < pz then c.b.q.rot ⟨-signF l.x, 0, 0⟩ else c.b.q.rot ⟨0, 0, -signF l.z⟩
            let (b, h) := Phys.wallHit c.b (e.flat) ((fmin px pz) • n.flat.norm) 0.18 0.2
            c := { c with b }
            hard := fmax hard h
          else if sp > 1.6 then
            modify fun s => { s with gone := s.gone.set! k s.time }
            addJunk q.kind q.pos q.yaw q.scale ((0.75 : Float) • v + ⟨0, 0.8 + sp * 0.07, 0⟩) (((if q.kind == 3 || q.kind == 4 then 0.09 else 0.5) * sp) • (V3.up.cross v.norm)) ⟨1, 1, 1⟩ false
            let heavy := q.kind == 3 || q.kind == 4 || q.kind == 16
            c := { c with b := { c.b with v := (if heavy then 0.86 else 0.97 : Float) • v } }
            sparks (q.pos + ⟨0, 0.6, 0⟩) (0.4 • v.norm) (if heavy then 14 else 4)
            sound 2 (sat (sp / 30.0))
            if c.role == 2 then
              modify fun s => { s with shake := fmin 1.0 (s.shake + 0.12) }
              if heavy then hard := fmax hard 5.0
  return (c, hard)

/-- damage and noise after a crash -/
def crash (i : Nat) (h : Float) (at_ : V3) (mine : Bool) : G Unit := do
  if h > 2.2 then
    let s ← get
    let c := s.cars[i]!
    let near := sat (1.2 - at_.dist s.me.p / 60.0)
    sound 2 (near * sat (h / 14.0))
    if h > 4.0 then
      sparks at_ ⟨0, 0.6, 0⟩ (h * 1.2).toUInt32.toNat
      hurtCar i ((h - 4.0) * 1.8) mine
      if h > 13.0 && (← rand) < 0.35 then burst i (← randN 4)
    if c.role == 2 then
      modify fun s => { s with shake := fmin 1.2 (s.shake + h * 0.03) }
      if h > 14.0 then hurtMe ((h - 14.0) * 1.1) V3.zero

/-- drivers think, then all vehicles move in small steps -/
def vehicles (dt : Float) (course : Array V3) : G Unit := do
  let s ← get
  let me := s.me.p
  for i in [0:s.cars.size] do
    let c := (← get).cars[i]!
    if !c.dead && !c.asleep then
      let c' ← match c.role with
        | 1 => if (i + s.tick) % 2 == 0 then Crowd.roadAI i c (dt * 2.0) else pure c
        | 7 => if s.sub == 0 then pure { c with d := { brake := 1.0, hand := true } } else Crowd.roadAI i c dt
        | 5 => Crowd.roadAI i c dt
        | 3 => if s.heat ≥ 1.0 then (if c.crew > 0 then Crowd.copAI i c dt else pure { c with d := { brake := 1.0, hand := true } })
               else pure { c with role := 1, c := Crowd.nextNode c.a c.bn 0.5 none }
        | 4 => if s.count > 0.0 then pure { c with d := { brake := 1.0, hand := true } } else pure (Crowd.raceAI c dt course (clampF (1.0 + 0.012 * ((me - c.b.p).dot c.b.fwd)) 0.82 1.28))
        | 2 => pure c
        | _ => pure { c with d := { brake := 0.35, hand := c.role == 0 } }
      modify fun s => { s with cars := s.cars.set! i c' }
  let sub := if dt > 0.02 then 3 else 2
  let h := dt / sub.toFloat
  for _ in [0:sub] do
    let n := (← get).cars.size
    for i in [0:n] do
      let c := (← get).cars[i]!
      if !c.asleep then
        let c := if c.dead then { c with d := { brake := 0.3 } } else c
        let (c, hard) ← if c.shape == 8 then Phys.heliStep c h s.grav else Phys.carStep c h s.grav s.wet
        let (c, h2) ← if c.shape == 8 then pure (c, 0.0) else furniture c
        -- a car at rest without a driver goes to sleep
        let c := if (c.role == 6 || c.role == 0 || c.dead) && c.ground && c.b.v.len < 0.12 && c.b.w.len < 0.1 then { c with asleep := true, b := { c.b with v := V3.zero, w := V3.zero } } else c
        modify fun s => { s with cars := s.cars.set! i c }
        crash i (fmax hard h2) (c.b.p + (signF (c.b.v.dot c.b.fwd) * c.b.h.z) • c.b.fwd) (c.role == 2)
    -- pairs
    for i in [0:n] do
      for j in [i + 1:n] do
        let s ← get
        let a := s.cars[i]!; let b := s.cars[j]!
        if !(a.asleep && b.asleep) then
          let d := a.b.p - b.b.p
          if d.x.abs < 6.5 && d.z.abs < 6.5 then
            let (a', b', hard, p) := Phys.carCar a b
            if p.y != 0.0 || hard > 0.0 then
              set { s with cars := (s.cars.set! i { a' with asleep := false }).set! j { b' with asleep := false } }
              crash i hard p (a.role == 2 || b.role == 2)
              crash j hard p (a.role == 2 || b.role == 2)
              if hard > 5.0 && (a.role == 3 && b.role == 2 || a.role == 2 && b.role == 3) && s.heat < 2.0 then crime 0.3 2.6
  -- fire, smoke, tyre marks
  for i in [0:(← get).cars.size] do
    let s ← get
    let c := s.cars[i]!
    let near := c.b.p.dist me < 130.0
    let hood := c.b.p + (0.35 : Float) • c.b.up + ((if c.shape == 8 then -0.5 else 1.5) : Float) • c.b.fwd
    if c.hp < 45.0 && near && !c.dead && s.tick % 5 == 0 then smoke hood (0.3 • c.b.v + ⟨0, 1.8, 0⟩) 1 0.25 1.3 1.6 (0.6 - c.hp * 0.008) (if c.hp < 20.0 then ⟨0.08, 0.08, 0.08⟩ else ⟨0.6, 0.6, 0.62⟩)
    if c.fire > 0.0 && !c.dead then
      if near then for _ in [0:2] do puff { p := hood + (⟨← randR (-0.5) 0.5, 0, ← randR (-0.5) 0.5⟩ : V3), v := 0.5 • c.b.v + ⟨0, 2.2, 0⟩, life := 0.5, r0 := 0.4, r1 := 0.8, a := 0.9, kind := 2, seed := ← rand }
      let f := c.fire - dt
      modify fun s => { s with cars := s.cars.set! i { c with fire := f } }
      if f ≤ 0.0 then
        modify fun s => { s with cars := s.cars.set! i { c with dead := true, fire := -0.01, col := ⟨0.04, 0.035, 0.03⟩, hp := 0, b := { c.b with v := c.b.v + ⟨0, 6.5, 0⟩, w := c.b.w + ⟨1.6, 0.8, 1.3⟩ } } }
        if c.role == 2 then
          modify fun s => { s with me := { s.me with hp := if s.noHurt then s.me.hp else 0.0 } }
        explode (c.b.p + ⟨0, 0.3, 0⟩) 1.0 (c.role == 2 || c.role == 5 || c.role == 3)
    else if c.dead then
      modify fun s => { s with cars := s.cars.modify i fun c => { c with fire := c.fire - dt } }
      if near && c.fire > -14.0 && s.tick % 4 == 0 then
        smoke (c.b.p + ⟨0, 0.7, 0⟩) ⟨0.4, 2.0, 0⟩ 1 0.6 2.6 2.6 0.6 ⟨0.07, 0.07, 0.07⟩
        puff { p := c.b.p + (⟨← randR (-0.8) 0.8, 0.5, ← randR (-0.8) 0.8⟩ : V3), v := ⟨0, 1.8, 0⟩, life := 0.6, r0 := 0.6, r1 := 0.7, a := 0.7, kind := 2, seed := ← rand }
    -- cars drown
    if c.shape != 8 && c.b.p.y < -0.7 && !c.dead then
      modify fun s => { s with cars := s.cars.modify i fun c => { c with hp := c.hp - 40.0 * dt, b := { c.b with v := (1.0 - 1.8 * dt) • c.b.v + ⟨0, 7.6 * dt, 0⟩ } } }
      if c.hp < 5.0 then modify fun s => { s with cars := s.cars.modify i fun c => { c with dead := true, hp := 0, fire := -20.0 } }
    if near && c.slip > 0.3 && c.ground && c.shape != 8 then
      let sh := Cars.shapes[c.shape]!
      for x in [1.0, -1.0] do
        let p := c.b.p + (x * (sh.wid * 0.5 - 0.14)) • c.b.left + (-Phys.comY + 0.03) • c.b.up + sh.zr • c.b.fwd
        if s.tick % 2 == 0 && s.wet < 0.5 then smoke p (0.15 • c.b.v + ⟨0, 0.5, 0⟩) 1 0.3 1.7 1.3 (0.34 * c.slip) ⟨0.85, 0.85, 0.87⟩
        let v := dt • c.b.v
        if v.len > 0.05 then
          let m : Mark := { a := p - 1.1 • v, b := p, w := 0.11 • (v.norm.cross V3.up), k := sat (c.slip * 0.8) }
          modify fun s => { s with marks := if s.marks.size < 900 then s.marks.push m else s.marks.set! (s.markAt % 900) m, markAt := s.markAt + 1 }
    -- flames from the exhaust while the turbo burns, and a pop when the gear changes
    if near && c.shape != 8 && !c.dead && (c.burn || c.shift > 0.17 && c.role == 2 && c.rpm > 0.6) then
      let sh := Cars.shapes[c.shape]!
      for x in [0.57, -0.57] do
        let p := c.b.p + x • c.b.left + (sh.sill + 0.055 - Phys.comY) • c.b.up - (sh.len * 0.5 + 0.11) • c.b.fwd
        puff { p, v := c.b.v - (3.0 : Float) • c.b.fwd, life := 0.08, r0 := if c.burn then 0.22 else 0.13, r1 := 0.05, c := if c.burn then ⟨1.6, 3.4, 9⟩ else ⟨9, 4.5, 1.2⟩, kind := 1 }
    -- spray on wet roads
    if near && s.wet > 0.5 && c.ground && c.b.v.len > 9.0 && s.tick % 3 == 0 then
      smoke (c.b.p - c.b.h.z • c.b.fwd + ⟨0, -0.3, 0⟩) (0.4 • c.b.v + ⟨0, 0.8, 0⟩) 1 0.4 1.6 0.6 0.16 ⟨0.75, 0.8, 0.85⟩

/-- put the driver of a taken car on the street -/
def eject (c : Car) : G Unit := do
  if c.role == 1 || c.role == 3 && c.crew > 0 || c.role == 5 then
    let id ← freshId
    let p := c.b.p + (1.7 : Float) • c.b.left
    let y ← Map.floorY p.x p.z (p.y + 0.5)
    let p : V3 := ⟨p.x, y, p.z⟩
    let q := if c.role == 3 then Person.cop id p 0 1 else { Person.make (id * 11).toUInt32 id p 0 with act := .down, fall := 0.6, hp := 60, goal := p }
    -- one owner in four wants the car back
    let q := if c.role == 1 && id % 4 == 0 && (← get).job == 0 then { q with role := 2, gun := 0, robbed := false, hp := 70 } else q
    modify fun s => { s with peds := s.peds.push q }

def getIn (i : Nat) : G Unit := do
  let c := (← get).cars[i]!
  eject c
  if c.role == 1 then crime 0.3 1.6
  if c.role == 6 then crime 0.2 1.4
  if c.role == 3 then crime 0.8 3.0
  sound 5 0.8
  modify fun s => { s with cars := s.cars.set! i { c with role := 2, asleep := false, crew := 0, d := {}, parkIdx := 0, stuck := 0, back := 0 }, inCar := c.id, idle := 9.0, aiming := 0,
                           me := { s.me with act := .sit, v := V3.zero, spd := 0, aim := 0 }, note := s!"{Phys.carNames[c.shape]!}", noteT := 2.5 }

def getOut : G Unit := do
  let s ← get
  let some i := s.carIdx s.inCar | modify fun s => { s with inCar := 0, me := { s.me with act := .idle } }
  let c := s.cars[i]!
  let mut p := c.b.p + (c.b.h.x + 0.55) • c.b.left
  -- use the other door when a wall is in the way
  let o ← Map.pushOut p.x p.z 0.35 (p.y - 0.2) (p.y + 1.2)
  if o.y > 0.5 then p := c.b.p - (c.b.h.x + 0.55) • c.b.left
  let y ← Map.floorY p.x p.z (p.y + 0.4)
  sound 5 0.8
  let fast := c.b.v.len > 7.0
  set { s with inCar := 0, cars := s.cars.set! i { c with role := if c.dead then c.role else 0, d := { hand := true } },
               me := { s.me with p := ⟨p.x, fmax y (p.y - 0.6), p.z⟩, v := (0.8 : Float) • c.b.v, act := if fast then .down else .idle, t := 0, fall := if fast then 0.1 else 0, yaw := yawOf c.b.fwd } }
  if fast then hurtMe ((c.b.v.len - 7.0) * 1.8) V3.zero

/-- shots and punches of the player -/
def shooting (i : Input) (dt : Float) : G Unit := do
  let s ← get
  let mut s := { s with cool := fmax 0.0 (s.cool - dt), recoil := damp s.recoil 0.0 7.0 dt, hitmark := fmax 0.0 (s.hitmark - dt) }
  let old := s.gun
  for k in [0:8] do if ← i.hit (49 + k.toUInt32) then s := { s with gun := k, gunShow := 2.0 }
  if i.wheel != 0.0 then s := { s with gun := (s.gun + (if i.wheel > 0.0 then 1 else 7)) % 8, gunShow := 2.0 }
  s := { s with gunShow := s.gunShow - dt }
  if s.gun != old then s := { s with reload := 0.0 }
  -- change the magazine
  let full := min magSize[s.gun]! s.ammo[s.gun]!
  if s.reload > 0.0 then
    let left := s.reload - dt
    s := { s with reload := fmax 0.0 left }
    if left ≤ 0.0 then s := { s with mag := s.mag.set! s.gun full }
  else if s.mag[s.gun]! < full && s.cool ≤ 0.0 && (s.mag[s.gun]! == 0 || (← i.hit 82) && s.inCar == 0) then
    s := { s with reload := loadTime[s.gun]! }
    set s
    sound 5 0.35
    s ← get
  s := { s with me := { s.me with load := if s.reload > 0.0 then sat (1.0 - s.reload / loadTime[s.gun]!) else 0.0 } }
  set s
  let f := -s.v.back
  let trigger := i.btn &&& 1 != 0
  let auto := s.gun == 2 || s.gun == 5 || s.gun == 6
  let press := i.clicked &&& 1 != 0 || (trigger && auto)
  let me := s.me
  if me.act == .down || s.over > 0.0 || me.swim then return
  let inCar := s.inCar != 0
  -- what is in the middle of the picture? A citizen who looks into a gun raises the hands.
  if s.gun != 0 && s.gun != 5 && s.aiming > 0.4 then
    let (t, h) ← trace (s.ceye + (if inCar then 0.0 else 1.0 : Float) • f) f 120 s.inCar true
    let mut a := 0
    if let .ped j := h then
      let q := s.peds[j]!
      a := if q.role == 1 || q.role == 2 then 1 else if q.role == 0 then 2 else 0
      if q.role == 0 && t < 13.0 && !inCar && !q.robbed && q.act != .down && q.act != .sit then
        -- some people run instead
        if q.id % 5 != 0 || q.act == .phone then
          modify fun s => { s with peds := s.peds.set! j { q with act := .hands, t := 0.0, held := if q.act == .hands then q.held + dt else 0.0 } }
        else if q.act != .flee then modify fun s => { s with peds := s.peds.set! j { q with act := .flee, t := 0.0, goal := me.p } }
    if let .car j := h then a := if s.cars[j]!.role == 3 then 1 else 0
    modify fun s => { s with aimAt := a }
  else modify fun s => { s with aimAt := 0 }
  -- grenades fly in an arc
  if (← i.hit 71) && !inCar && (s.nades > 0 || s.freeAmmo) && s.cool ≤ 0.0 then
    let d := (f + ⟨0, 0.28, 0⟩).norm
    sound 7 0.3
    modify fun s => { s with nades := if s.freeAmmo then s.nades else s.nades - 1, cool := 0.6, me := { s.me with punch := 0.02, yaw := s.cyaw }, shotT := s.time,
                             rockets := s.rockets.push { p := me.p + ⟨0, 1.6, 0⟩ + (0.7 : Float) • f, v := (17.0 : Float) • d + (0.6 : Float) • me.v, fuse := 2.4 } }
    return
  if s.gun == 5 && !inCar then
    -- the lever pulls things to a point in front of the player and throws them
    let hold := me.p + ⟨0, 1.7, 0⟩ + (4.8 : Float) • f
    if i.btn &&& 4 != 0 then
      let throw := i.clicked &&& 1 != 0
      if throw then sound 0 0.5
      let pull := fun (b : Body) (r : Float) =>
        let e := hold - b.p
        if throw then { b with v := (30.0 : Float) • f + ⟨0, 2, 0⟩, w := ⟨1.5, 0.4, 0.8⟩ }
        else { b with v := dampV b.v ((if e.len > r then 7.0 else 5.0 : Float) • e |> fun u => if u.len > 24.0 then (24.0 / u.len) • u else u) 9.0 dt, w := (1.0 - 2.0 * dt) • b.w }
      let (_, h) ← trace s.ceye f 30 0 true
      let hi := match h with | .junk j => j + 1 | _ => 0
      let hc := match h with | .car j => j + 1 | _ => 0
      modify fun s => { s with
        junk := s.junk.mapIdx fun j q => if j + 1 == hi || q.b.p.dist hold < 1.7 then { q with b := pull q.b 1.0, rest := 0 } else q
        cars := s.cars.mapIdx fun j c => if j + 1 == hc || c.b.p.dist hold < 2.6 then { c with b := pull c.b 2.0, asleep := false, role := if c.role == 1 then 5 else c.role } else c }
      modify fun s => { s with aiming := 1.0 }
      if s.tick % 3 == 0 then puff { p := hold, v := V3.zero, life := 0.2, r0 := 0.6, r1 := 1.4, c := ⟨0.3, 1.8, 2.4⟩, kind := 1, a := 0.5 }
    return
  if !press || s.cool > 0.0 then return
  if s.gun == 0 || s.gun == 5 then
    if inCar then return
    modify fun s => { s with cool := 0.42, me := { s.me with punch := 0.02, yaw := s.cyaw } }
    let o := me.p + ⟨0, 0.8, 0⟩
    let fw := dirY s.cyaw
    let mut done := false
    for k in [0:s.peds.size] do
      let q := s.peds[k]!
      let e := q.p - me.p
      if !done && q.act != .down && q.act != .sit && e.len < 1.9 && e.flat.norm.dot fw > 0.3 then
        done := true
        sound 7 0.8
        hurtPed k 24 ((if q.hp < 50.0 then 4.0 else 2.0 : Float) • fw + ⟨0, 1.0, 0⟩) true
    if !done then
      let (t, h) ← trace o fw 1.7 0 true
      match h with
      | .car k => hurtCar k 2.5 true; sound 2 0.25; sparks (o + t • fw) (-fw) 2
      | .junk k => modify fun s => { s with junk := s.junk.modify k fun j => { j with rest := 0, b := { j.b with v := j.b.v + (5.0 : Float) • fw + ⟨0, 2, 0⟩ } } }
      | _ => pure ()
    return
  if (s.ammo[s.gun]!) == 0 && !s.freeAmmo then
    sound 11 0.5
    modify fun s => { s with cool := 0.3 }
    return
  if inCar && !oneHand s.gun || s.reload > 0.0 || s.mag[s.gun]! == 0 then return
  let (dmg, wait, spread, n, range) := guns[s.gun]!
  modify fun s => { s with cool := wait, ammo := if s.freeAmmo then s.ammo else s.ammo.set! s.gun (s.ammo[s.gun]! - 1), mag := s.mag.set! s.gun (s.mag[s.gun]! - 1), recoil := fmin 0.16 (s.recoil + kick[s.gun]! * (if s.me.crouch > 0.5 then 0.7 else 1.0)),
                           shake := fmin 1.0 (s.shake + (if s.gun == 2 || s.gun == 6 then 0.03 else if s.gun == 7 then 0.16 else 0.07)), me := { s.me with yaw := if inCar then s.me.yaw else s.cyaw }, aiming := fmax s.aiming 0.6 }
  -- aim from the camera, then shoot from the hand towards that point
  let muzzle := if inCar then me.p + ⟨0, 0.9, 0⟩ + (1.2 : Float) • f else me.p + ⟨0, 1.45, 0⟩ + (0.75 : Float) • f + (-0.18 : Float) • (V3.up.cross f)
  let start := s.ceye + ((muzzle - s.ceye).dot f) • f
  let (t, _) ← trace start f range s.inCar true
  let d := (start + t • f - muzzle).norm
  -- the empty case flies out to the right
  puff { p := muzzle - (0.45 : Float) • d, v := (2.2 : Float) • (d.cross V3.up) + ⟨0, 2.0, 0⟩, life := 0.55, r0 := 0.022, r1 := 0.018, c := ⟨2.4, 1.5, 0.4⟩, kind := 1, grav := 9 }
  puff { p := muzzle + 0.25 • d, v := V3.zero, life := 0.05, r0 := 0.4, r1 := 0.25, c := ⟨10, 6.5, 2.6⟩, kind := 1 }
  if s.gun == 4 then
    sound 0 1.0
    modify fun s => { s with rockets := s.rockets.push { p := muzzle, v := (34.0 : Float) • d } }
  else
    sound 0 (if s.gun == 3 || s.gun == 7 then 1.0 else if s.gun == 6 then 0.55 else 0.8)
    let aimK := (if s.aiming > 0.7 then 0.5 else 1.5) * (if s.me.crouch > 0.5 then 0.7 else 1.0) * (1.0 + 0.10 * (if inCar then 0.0 else s.me.spd))
    for _ in [0:n] do
      let e := d + (spread * aimK) • (⟨← randR (-1) 1, ← randR (-1) 1, ← randR (-1) 1⟩ : V3)
      bullet muzzle e.norm dmg range s.inCar true muzzle
  scare me.p (if s.gun == 7 then 70.0 else 45.0)
  modify fun s => { s with shotT := s.time }
  if s.heat < 1.0 then crime 0.08 1.4

/-- walking, jumping and swimming -/
def onFoot (i : Input) (dt : Float) : G Unit := do
  let s ← get
  let mut p := { s.me with t := s.me.t + dt, gun := s.gun }
  let down := p.act == .down
  if down then
    p := { p with fall := fmin 1.0 (p.fall + dt * 2.6) }
    if p.t > 1.5 && p.hp > 0.0 then p := { p with act := .idle, fall := 0 }
  let fw := dirY s.cyaw
  let rt := fw.cross V3.up
  let mv := i.sy • fw + i.sx • rt
  let l := mv.len
  let run ← i.key 16
  let aim := s.aiming > 0.5
  let sp := if l < 0.1 then 0.0 else if p.swim then (if run then 3.6 else 2.2) else if aim then 2.0 else if run then 7.2 else 3.4
  let want := if l < 0.1 || down then V3.zero else (sp * fmin 1.0 l / l) • mv
  let step : Float := 0.42
  let mut gy ← Map.stepY p.p.x p.p.z p.p.y step
  -- cars and crates can be stood on
  let mut ride := V3.zero
  for c in s.cars do
    if (c.b.p - p.p).flat.len < 3.6 && c.b.up.y > 0.8 && c.shape != 8 then
      let (h, on) := carTop c p.p
      if on && h > gy && h < p.p.y + step then gy := h; ride := c.b.v
  for j in s.junk do
    let e := p.p - j.b.p
    if e.x.abs < 2.5 && e.z.abs < 2.5 && j.b.up.y > 0.9 then
      let l := j.b.q.conj.rot e
      let h := j.b.p.y + j.b.h.y
      if l.x.abs < j.b.h.x + 0.08 && l.z.abs < j.b.h.z + 0.08 && h > gy && h < p.p.y + step then gy := h; ride := j.b.v
  let onG := p.p.y ≤ gy + 0.05 && p.v.y ≤ ride.y + 0.1
  -- a jump still counts just after an edge, and just before the ground
  let air := if onG then 0.0 else s.offG + dt
  let u := dampV p.v want (if down then (if onG then 3.0 else 0.0) else if onG || p.swim then 10.0 else 4.0) dt
  -- the way down is a little faster than the way up, because an even arc feels like floating
  let mut vy := if onG then 0.0 else p.v.y - 9.81 * s.grav * (if p.v.y > 0.0 then 1.3 else 1.75) * dt
  let want' := if ← i.hit 32 then 0.13 else s.jumpT - dt
  let leap := want' > 0.0 && air < 0.11 && !down && !s.jumped
  if leap then
    vy := 5.35
    sound 6 0.35
  modify fun s => { s with offG := air, jumpT := if leap then 0.0 else want', jumped := if leap then true else if onG then false else s.jumped }
  let swim := gy < -0.75 && p.p.y < -0.55
  if swim then vy := damp p.v.y ((-0.85 - p.p.y) * 4.0) 6.0 dt
  -- a fall of five metres hurts, and one of seven knocks the player over; the speed goes to zero so that it counts once
  if onG && p.v.y < -13.0 then
    hurtMe ((-p.v.y - 13.0) * 7.0) V3.zero
    let hard := p.v.y < -15.5
    p := { p with act := if hard then .down else p.act, t := if hard then 0 else p.t, fall := if hard then 0.2 else p.fall, v := p.v.flat, hp := (← get).me.hp }
  let v : V3 := ⟨u.x, vy, u.z⟩
  let mut q := p.p + dt • (v + (if onG && !leap then ride.flat else V3.zero))
  if q.y < gy && !swim then q := ⟨q.x, gy, q.z⟩ else if onG && !leap && vy ≤ 0.0 && q.y < gy + 0.42 then q := ⟨q.x, gy, q.z⟩
  let o ← Map.pushOut q.x q.z 0.28 (q.y + step) (q.y + 1.65)
  if o.y > 0.5 then q := ⟨o.x, q.y, o.z⟩
  -- trunks and posts
  for k in s.cells.getD (Map.cellIdx q.x q.z).toNat #[] do
    let t := s.l.plan.spots[k.toNat]!
    let (r, h) := post t.kind
    if r > 0.0 && s.gone.getD k.toNat 1.0 ≤ 0.0 && q.y + step < t.pos.y + h && q.y + 1.7 > t.pos.y then
      let r := r * (if isTree t.kind then t.scale else 1.0) + 0.24
      let e := (q - t.pos).flat
      -- a bench is long, so the closest point on its seat counts
      let along : V3 := ⟨t.yaw.cos, 0, -t.yaw.sin⟩
      let e := if t.kind == 6 then e - (clampF (e.dot along) (-0.62) 0.62) • along else e
      let d := e.len
      if d < r && d > 1e-4 then q := q + (((r - d) / d) : Float) • e
  -- cars are solid for the player as well
  for c in s.cars do
    let e := q + ⟨0, 0.6, 0⟩ - c.b.p
    if e.x.abs < 5.0 && e.z.abs < 5.0 then
      let l := c.b.q.conj.rot e
      -- on top of the car there is nothing to push against
      let over := c.b.up.y > 0.8 && c.shape != 8 && q.y + step ≥ (carTop c q).1
      if l.x.abs < c.b.h.x + 0.26 && l.z.abs < c.b.h.z + 0.26 && l.y > -1.9 && l.y < 1.9 && !over then
        let cv := c.b.v.len
        if cv > 4.5 && !down then
          hurtMe ((cv - 3.0) * 3.4) V3.zero
          sound 7 0.9
          p := { p with act := .down, t := 0, fall := 0.05, hp := (← get).me.hp }
          q := q + ⟨0, 0.15, 0⟩
          p := { p with v := 0.8 • c.b.v + ⟨0, 3.0, 0⟩ }
        else
          let px := c.b.h.x + 0.26 - l.x.abs; let pz := c.b.h.z + 0.26 - l.z.abs
          let n := if px < pz then c.b.q.rot ⟨signF l.x, 0, 0⟩ else c.b.q.rot ⟨0, 0, signF l.z⟩
          q := q + (fmin px pz) • n.flat
  -- loose things give way
  for j in [0:s.junk.size] do
    let b := s.junk[j]!.b
    let e := (b.p - q).flat
    let r := 0.3 + fmax b.h.x b.h.z * 0.9
    if (b.p.y - q.y - 0.7).abs < 0.9 && q.y + step < b.p.y + b.h.y && e.len < r && b.h.y < 1.0 then
      let n := e.norm
      if b.m > 30.0 then q := q - ((r - e.len) * 0.6) • n
      modify fun s => { s with junk := s.junk.modify j fun j => { j with rest := 0, b := { j.b with v := dampV j.b.v ((2.4 : Float) • n + ⟨0, j.b.v.y, 0⟩) 8.0 dt } } }
  let spd := v.flat.len
  let v := if p.act == .down && p.t < dt * 0.5 then p.v else v
  -- in the air and against an edge at chest height: pull up while the direction key is held
  let mut lift := false
  if !onG && !swim && l > 0.1 && p.act != .down && vy < 2.6 && vy > -7.0 then
    let a := q + (0.62 : Float) • want.norm
    let mut h ← Map.stepY a.x a.z q.y 1.3
    for c in s.cars do
      if c.b.up.y > 0.8 && c.shape != 8 && c.b.v.len < 4.0 && (c.b.p - a).flat.len < 3.6 then
        let (t, on) := carTop c a
        if on && t > h && t < q.y + 1.3 then h := t
    if h > q.y + step then
      -- the place on top has to be free
      let o ← Map.pushOut a.x a.z 0.2 (h + step) (h + 1.65)
      lift := o.y < 0.5
  let v := if lift then ⟨v.x, 2.8, v.z⟩ else v
  let aimA := approach p.aim (if (aim || s.cool > 0.0 && s.gun != 0 && s.gun != 5) && s.gun != 0 && !down then 1.0 else 0.0) (dt * 6.0)
  let yaw := if aim || p.punch > 0.0 then dampA p.yaw s.cyaw 16.0 dt else if spd > 0.4 && !down then dampA p.yaw (yawOf v) 11.0 dt else p.yaw
  let ph := p.ph + dt * (if spd > 0.2 then 2.6 + 1.75 * spd else 0.0)
  if onG && spd > 1.0 && (ph / pi).floor != (p.ph / pi).floor then sound 6 (0.12 + spd * 0.03)
  let cr ← i.key 88
  p := { p with p := q, v, spd, yaw, ph, ground := onG || p.p.y < gy + 0.3, swim, aim := aimA, walkT := s.cpitch, punch := if p.punch > 1.0 then 0.0 else if p.punch > 0.0 then p.punch + dt * 3.0 else 0.0,
                crouch := approach p.crouch (if cr && !run then 1.0 else 0.0) (dt * 5.0), act := if p.act == .down then .down else if spd > 0.2 then .walk else .idle }
  modify fun s => { s with me := { p with hp := s.me.hp } }

def driving (i : Input) (dt : Float) : G Unit := do
  let s ← get
  let some k := s.carIdx s.inCar | modify fun s => { s with inCar := 0, me := { s.me with act := .idle } }
  let c := s.cars[k]!
  let hand := (← i.key 32) || (← Input.fl i.ptr 15) > 0.5
  let boost := (← i.key 16) || (← Input.fl i.ptr 17) > 0.5
  let c : Car := if c.shape == 8 then
      -- W and S tilt, A and D turn, space climbs and shift sinks
      let up := if hand then 1.0 else 0.0
      let dn := if i.btn &&& 0 != 0 then 1.0 else 0.0
      { c with d := { gas := up - dn, steer := -i.sx }, aim := ⟨i.sx * 0.45, 0, i.sy⟩ }
    else if s.count > 0.0 then { c with d := { brake := 1.0, hand := true } } else { c with d := { gas := i.gas - i.brake, steer := -i.sx, hand, boost } }
  let c : Car := if c.shape == 8 && (← i.key 16) then { c with d := { c.d with gas := -1.0 } } else c
  -- a car that lies on its roof is put back on its wheels after a moment
  let c : Car := if c.shape != 8 && !c.dead && c.b.up.y < 0.35 && c.b.v.len < 2.5 then
      if c.stuck > 1.4 then { c with stuck := 0.0, b := { c.b with p := c.b.p + ⟨0, 0.7, 0⟩, q := Quat.yaw (yawOf c.b.fwd), v := V3.zero, w := V3.zero } } else { c with stuck := c.stuck + dt }
    else { c with stuck := 0.0 }
  if ← i.hit 72 then
    sound 8 0.9
    scare c.b.p 10.0
  -- jumps
  let mut s : World := { s with cars := s.cars.set! k c, me := { s.me with p := c.b.p - (0.52 : Float) • c.b.up, v := c.b.v, yaw := yawOf c.b.fwd, act := .sit } }
  if c.shape != 8 then
    if c.air > 0.0 then
      if s.airT ≤ 0.0 then s := { s with airFrom := c.b.p }
      s := { s with airT := s.airT + dt }
    else if s.airT > 0.0 then
      let d := s.airFrom.distF c.b.p
      if s.airT > 0.8 && d > 12.0 then
        s := { s with bestJump := fmax s.bestJump d, lastJump := d, cash := s.cash + (d * 3.0).toUInt32.toNat, cashShow := 3.0, note := s!"Jump: {d.toUInt32} m in {(s.airT * 10.0).toUInt32.toNat / 10}.{(s.airT * 10.0).toUInt32.toNat % 10} s", noteT := 3.0 }
      s := { s with airT := 0.0 }
  set s

/-- F gets in and out -/
def doors (i : Input) : G Unit := do
  let s ← get
  if s.over > 0.0 || s.me.hp ≤ 0.0 then return
  if ← i.hit 70 then
    if s.inCar != 0 then getOut else
      let mut best := 3.0; let mut k := 0
      for j in [0:s.cars.size] do
        let c := s.cars[j]!
        let e := c.b.q.conj.rot (s.me.p - c.b.p)
        let d := (⟨fmax (e.x.abs - c.b.h.x) 0, e.y * 0.6, fmax (e.z.abs - c.b.h.z) 0⟩ : V3).len
        if !c.dead && d < best && c.b.v.len < 12.0 then best := d; k := j + 1
      if k > 0 then getIn (k - 1)

def camera (i : Input) (dt : Float) : G Unit := do
  let s ← get
  let mut s := s
  let k := 0.0021 * s.zoom
  -- in a vehicle a hand that only rests on the mouse must not stop the camera from following
  let moved := i.mdx.abs + i.mdy.abs > (if s.inCar != 0 then 3.0 else 0.4)
  s := { s with cyaw := wrapA (s.cyaw - i.mdx * k), cpitch := clampF (s.cpitch - i.mdy * k) (-1.25) 1.15, idle := if moved then 0.0 else s.idle + dt }
  if ← i.hit 67 then s := { s with camMode := (s.camMode + 1) % 3 }
  let ci := s.carIdx s.inCar
  let aimHeld := i.btn &&& 4 != 0 && s.over ≤ 0.0
  s := { s with aiming := approach s.aiming (if aimHeld then 1.0 else 0.0) (dt * (if aimHeld then 7.0 else 3.0)), zoom := damp s.zoom (if aimHeld then (if s.gun == 7 && s.inCar == 0 then 0.2 else 0.62) else 1.0) 10.0 dt }
  let mut pivot := s.me.p + ⟨0, 1.56 - 0.4 * s.me.crouch, 0⟩
  let mut dist := #[3.3, 4.8, 2.4][s.camMode]!
  let mut sideO := lerpF 0.32 0.62 s.aiming
  let mut fov := 1.02
  if let some ci := ci then
    let c := s.cars[ci]!
    let v := c.b.v.len
    let fw := c.b.fwd
    let h := if v > 3.0 && c.shape != 8 then yawOf ((0.55 : Float) • fw + (0.45 / v) • (if c.b.v.dot fw < -1.0 then -1.0 • c.b.v else c.b.v)) else yawOf fw
    -- the view turns together with the car, and then it slides back behind it
    let yawNow := yawOf fw
    let turn := wrapA (yawNow - s.carYaw)
    if !aimHeld && c.b.up.y > 0.4 && turn.abs < 0.3 && s.idle < 8.9 then s := { s with cyaw := wrapA (s.cyaw + (if c.shape == 8 then 0.72 else 0.91) * turn) }
    s := { s with carYaw := yawNow }
    if !aimHeld then
      let ease := smoothF 0.4 1.6 s.idle
      s := { s with cyaw := dampA s.cyaw h ((2.4 + v * 0.05) * ease) dt, cpitch := damp s.cpitch (if c.shape == 8 then -0.22 else -0.15) (1.8 * ease) dt }
    pivot := c.b.p + ⟨0, if c.shape == 8 then 1.2 else 0.95, 0⟩
    let big := if c.shape == 8 then 11.0 else c.b.h.z * 2.0 + 1.35
    dist := #[big, big + 4.0, 0.0][s.camMode]! + v * 0.018
    if aimHeld then dist := dist * 0.75
    sideO := 0.0
    fov := 1.02 + 0.26 * smoothF 12.0 60.0 v + (if c.burn then 0.12 else 0.0)
    if s.camMode == 2 then pivot := c.b.p + (if c.shape == 8 then (⟨0, 0.4, 0⟩ : V3) else ⟨0, 0, 0⟩) + (0.62 : Float) • c.b.up + ((if c.shape == 8 then 2.0 else 0.75) : Float) • fw
  let sh := s.shake * s.shake
  let sx := sh * 0.05 * (s.time * 47.0).sin; let sy := sh * 0.05 * (s.time * 39.0 + 1.0).sin
  let cp := s.cpitch + s.recoil + sy; let cy := s.cyaw + sx
  let f : V3 := ⟨cy.sin * cp.cos, cp.sin, cy.cos * cp.cos⟩
  let r := (f.cross V3.up).norm
  let u := r.cross f
  let pv := pivot + sideO • r
  let back := -f
  let mut d := dist
  if d > 0.1 then
    let t ← Map.rayBoxes pv back (d + 0.4)
    d := fmax 0.35 (fmin d (t - 0.35))
  let mut eye := pv + d • back
  let g ← Map.groundY eye.x eye.z (eye.y + 0.6)
  let floor := fmax (g + 0.3) 0.45
  if eye.y < floor then eye := ⟨eye.x, floor, eye.z⟩
  -- a car behind the player must not fill the picture, so the camera rises over it
  let mut lift := 0.0
  if s.camMode != 2 then
    for c in s.cars do
      if c.id != s.inCar then
        let l := c.b.q.conj.rot (eye - c.b.p)
        if l.x.abs < c.b.h.x + 0.8 && l.z.abs < c.b.h.z + 0.8 && l.y.abs < 1.9 then lift := fmax lift (1.9 - l.y)
  s := { s with cdist := damp s.cdist lift 6.0 dt }
  eye := eye + ⟨0, s.cdist, 0⟩
  set { s with ceye := eye, shake := fmax 0.0 (s.shake - dt * 1.5),
               v := { s.v with eye, right := r, up := u, back, fov := damp s.v.fov (fov * s.zoom) 9.0 dt, player := s.me.p } }

/-- rockets, puffs, tracers, debris -/
def effects (dt : Float) : G Unit := do
  let s ← get
  let mut left := #[]
  for r in s.rockets do
    if r.fuse > 0.0 then
      let v := r.v + ⟨0, -9.81 * s.grav * dt, 0⟩
      let l := v.len * dt
      let (t, _) ← trace r.p v.norm (l + 0.12) 0 true
      let g ← Map.floorY r.p.x r.p.z (r.p.y + 0.3)
      let v := if t < l + 0.1 then (-0.32 : Float) • v else if r.p.y < g + 0.12 && v.y < 0.0 then (⟨v.x * 0.55, -0.38 * v.y, v.z * 0.55⟩ : V3) else v
      let q := r.p + dt • v
      if r.t > r.fuse then explode (r.p + ⟨0, 0.2, 0⟩) 0.9 true
      else left := left.push { r with p := ⟨q.x, fmax q.y (g + 0.08), q.z⟩, v, t := r.t + dt }
      continue
    let stepL := r.v.len * dt
    let d := r.v.norm
    let (t, _) ← trace r.p d (stepL + 0.3) (if r.t < 0.3 then s.inCar else 0) true
    smoke r.p ((-1.5 : Float) • d) 1 0.18 0.9 1.3 0.6 ⟨0.8, 0.8, 0.8⟩
    puff { p := r.p, v := V3.zero, life := 0.07, r0 := 0.5, r1 := 0.3, c := ⟨8, 4, 1.2⟩, kind := 1 }
    if t < stepL + 0.3 || r.t > 9.0 then explode (r.p + (fmax 0.0 (t - 0.3)) • d) 1.0 true
    else left := left.push { r with p := r.p + dt • r.v, v := r.v + (14.0 * dt) • d, t := r.t + dt }
  modify fun s => { s with
    rockets := left, flash := fmax 0.0 (s.flash - dt),
    tracers := (s.tracers.map fun t => { t with t := t.t + dt }).filter (·.t < 0.09),
    puffs := (s.puffs.map fun p => { p with t := p.t + dt, p := p.p + dt • p.v, v := ⟨p.v.x * (1.0 - 1.1 * dt), p.v.y - p.grav * dt, p.v.z * (1.0 - 1.1 * dt)⟩ }).filter fun p => p.t < p.life }
  barrels
  -- money and weapons on the ground
  let s ← get
  let near := fun (d : Drop) => s.inCar == 0 && s.over ≤ 0.0 && d.p.dist s.me.p < 1.5
  for d in s.drops do
    if near d then
      sound 3 0.45
      if d.kind == 0 then modify fun s => { s with cash := s.cash + d.n, cashShow := 3.0 }
      else
        modify fun s => { s with ammo := s.ammo.modify d.kind (· + d.n) }
        say s!"{gunNames[d.kind]!}: +{d.n} bullets" 2
  modify fun s => { s with drops := (s.drops.filter fun d => !near d && d.t < 70.0).map fun d => { d with t := d.t + dt } }
  for i in [0:(← get).junk.size] do
    let s ← get
    let j := s.junk[i]!
    let (j, h) ← Phys.junkStep { j with t := j.t + dt } dt s.grav
    -- cars push loose things
    let mut j := j
    for c in s.cars do
      let e := j.b.p - c.b.p
      if e.x.abs < 4.5 && e.z.abs < 4.5 && e.y.abs < 1.8 && c.b.v.len > 0.5 then
        let l := c.b.q.conj.rot e
        let rr := fmin j.b.h.x j.b.h.z + 0.05
        if l.x.abs < c.b.h.x + rr && l.z.abs < c.b.h.z + rr then
          let k := c.b.m / (c.b.m + j.b.m)
          let n := (e.flat.norm + c.b.v.norm).norm
          j := { j with rest := 0, b := { j.b with v := (k * 1.05) • c.b.v + (1.2 : Float) • n + ⟨0, fmin 2.5 (c.b.v.len * 0.1), 0⟩, w := j.b.w + (0.1 : Float) • (V3.up.cross c.b.v), p := j.b.p + (0.05 : Float) • n } }
    if h > 3.0 then sound 2 (0.25 * sat (1.0 - j.b.p.dist s.me.p / 30.0))
    modify fun s => { s with junk := s.junk.set! i j }
  -- loose things against each other
  let n := (← get).junk.size
  for i in [0:n] do
    for k in [i + 1:n] do
      let s ← get
      let a := s.junk[i]!; let b := s.junk[k]!
      if a.rest ≤ 1.2 || b.rest ≤ 1.2 then
        let d := a.b.p - b.b.p
        if d.x.abs < 4.0 && d.z.abs < 4.0 && d.y.abs < 4.0 then
          -- something that moves away takes the rest from its neighbours
          let near := d.x.abs < 1.6 && d.z.abs < 1.6 && d.y.abs < 1.6
          let a := if near && b.b.v.len > 1.5 && a.rest > 0.0 then { a with rest := 0.0 } else a
          let b := if near && a.b.v.len > 1.5 && b.rest > 0.0 then { b with rest := 0.0 } else b
          match Phys.junkPair a b with
          | some (a, b) => set { s with junk := (s.junk.set! i a).set! k b }
          | none => set { s with junk := (s.junk.set! i a).set! k b }
end Player

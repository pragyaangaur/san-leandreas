import SL.Game.Fight
/-! # Traffic, pedestrians and police -/
open Map World Fight

namespace Crowd

def paints : Array V3 := #[⟨0.78, 0.80, 0.82⟩, ⟨0.12, 0.13, 0.15⟩, ⟨0.62, 0.12, 0.10⟩, ⟨0.14, 0.28, 0.52⟩, ⟨0.86, 0.84, 0.78⟩, ⟨0.42, 0.45, 0.47⟩, ⟨0.16, 0.38, 0.32⟩, ⟨0.88, 0.62, 0.18⟩, ⟨0.45, 0.18, 0.34⟩, ⟨0.35, 0.58, 0.66⟩, ⟨0.80, 0.40, 0.22⟩]
def paintOf (shape : Nat) (r : Float) : V3 :=
  if shape == 5 then ⟨0.10, 0.12, 0.17⟩ else if shape == 6 then ⟨0.20, 0.66, 0.60⟩ else paints[(r * paints.size.toFloat).toUInt32.toNat]!
def pickShape (r : Float) : Nat := if r < 0.27 then 0 else if r < 0.34 then 1 else if r < 0.50 then 2 else if r < 0.64 then 3 else if r < 0.76 then 4 else if r < 0.89 then 6 else if r < 0.91 then 5 else 7

def spawnCar (shape : Nat) (p : V3) (yaw : Float) (role : Nat) : G Nat := do
  let id ← freshId
  let r ← rand
  let c : Car := { shape, b := Phys.newBody shape p yaw, col := paintOf shape r, role, id, old := p, crew := if role == 3 then 2 else 0 }
  modify fun s => { s with cars := s.cars.push c }
  return id

/-- half of the junction at a node -/
def halfJ (n : Nat) : Float := if n < nGrid then hw else 1.0
def kindOf (a b : Nat) : UInt32 := ((adj.getD a #[]).find? (·.to.toNat == b)).elim 0 (·.kind)
/-- where to go after driving from `a` to `b` -/
def nextNode (a b : Nat) (r : Float) (goal : Option V3) : Nat := Id.run do
  let es := adj.getD b #[]
  let pb := nodes[b]!
  let d := (pb - nodes[a]!).flat.norm
  let mut best := a; let mut bs := -1e9
  for h : i in [0:es.size] do
    let e := es[i]
    let k := e.to.toNat
    if k != a || es.size == 1 then
      let pk := nodes[k]!
      let s := match goal with
        | some g => -(pk.distF g) + (if k == a then -200.0 else 0.0)
        | none => (rnd (k * 31 + b).toUInt32 (r * 1000.0).toUInt32) + 0.5 * (pk - pb).flat.norm.dot d - (if e.kind == 0 then 0.0 else 0.35)
      if s > bs then bs := s; best := k
  return best

/-- drive towards a point at a speed -/
def steerTo (c : Car) (goal : V3) (speed : Float) : Drive :=
  let e := goal - c.b.p
  let f := c.b.fwd
  let v := c.b.v.dot f
  let a := wrapA (yawOf e - yawOf f)
  if c.back > 0.0 then { gas := -0.8, steer := if a > 0 then -1.0 else 1.0 } else
  let speed := speed * (1.0 - 0.55 * smoothF 0.35 1.2 a.abs)
  let dv := speed - v
  { gas := if dv > 0.0 then clampF (dv * 0.35 + 0.12) 0.0 1.0 else 0.0, brake := if dv < -1.2 then clampF (-dv * 0.22) 0.0 1.0 else 0.0, steer := clampF (a * 2.1) (-1.0) 1.0 }

/-- free distance in front of a car, looking at cars and people -/
def clearAhead (s : World) (i : Nat) (c : Car) (reach : Float) : Float := Id.run do
  let f := c.b.fwd; let l := c.b.left
  let mut best := reach
  let half := c.b.h.z
  for h : j in [0:s.cars.size] do
    if j != i then
      let o := s.cars[j]
      let e := o.b.p - c.b.p
      let a := e.dot f
      if a > 0.0 && a < reach + 6.0 && e.y.abs < 3.0 then
        let of := o.b.fwd
        let ext := (of.dot f).abs * o.b.h.z + (of.dot l).abs * o.b.h.x
        let wid := (of.dot l).abs * o.b.h.z + (of.dot f).abs * o.b.h.x
        if (e.dot l).abs < wid + c.b.h.x + 0.25 then best := fmin best (a - ext - half)
  let look := fun (p : V3) (best : Float) =>
    let e := p - c.b.p
    let a := e.dot f
    if a > 0.0 && a < best + half && (e.dot l).abs < 1.5 && e.y.abs < 2.5 then fmin best (a - half - 0.6) else best
  for p in s.peds do if p.act != .sit then best := look p.p best
  if s.inCar == 0 then best := look s.me.p best
  return best

/-- a citizen on the road graph -/
def roadAI (i : Nat) (c : Car) (dt : Float) : G Car := do
  let s ← get
  let pa := nodes[c.a]!; let pb := nodes[c.bn]!
  let d := (pb - pa).flat; let len := d.len; let d := d.norm
  let r := d.cross V3.up
  let along := (c.b.p - pa).dot d
  let endS := len - halfJ c.bn
  let kind := kindOf c.a c.bn
  let v := c.b.v.dot c.b.fwd
  let calm := (c.role == 1 || c.role == 7) && c.panic ≤ 0.0
  -- change to the next road once the junction is reached
  if along > endS + 1.0 then
    let n := nextNode c.bn c.c (← rand) none
    return { c with a := c.bn, bn := c.c, c := n }
  let look := 5.0 + v.abs * 0.42
  let lane := if kind == 1 then 2.5 else c.lane
  let t := fmax along (-halfJ c.a) + look
  -- past the end of this road the aim moves on to the next one
  let aim := if t < endS + 2.0 then pa + t • d + lane • r else
    let pc := nodes[c.c]!
    let e := (pc - pb).flat.norm
    pb + (halfJ c.bn + (t - endS - 2.0) * 0.5) • e + lane • (e.cross V3.up)
  let base := (if kind == 0 then 12.5 else if kind == 1 then 13.0 else 21.0) * (if calm then 1.0 else 1.9) * (0.88 + 0.24 * rnd c.id.toUInt32 3)
  let e2 := (nodes[c.c]! - pb).flat.norm
  let bend := d.dot e2
  let toEnd := endS - along
  let turnV := if bend > 0.9 then base else if bend > 0.5 then 10.0 else 6.2
  let mut want := fmin base ((turnV * turnV + 2.0 * 3.2 * fmax (toEnd - 1.0) 0.0).sqrt)
  let mut hold := false
  if calm && c.bn < nGrid && (adj[c.bn]!).size > 2 then
    let (ph, amber) := phase c.bn.toUInt32 s.time
    let mine := if d.z.abs > d.x.abs then 0 else 1
    let stop := toEnd - 6.4 - c.b.h.z
    if (ph != mine || (amber && stop > 6.0)) && stop > -2.2 then
      want := fmin want (2.0 * 3.4 * fmax (stop) 0.0).sqrt
      if stop < 1.0 then want := 0.0
      hold := true
  let reach := 7.0 + v.abs * 1.5
  let gap := clearAhead s i c reach
  if gap < reach then want := fmin want (2.0 * 4.0 * fmax (gap - 1.8) 0.0).sqrt
  let mut c := c
  let stuck := v.abs < 0.6 && !hold && want > 0.0 || (v.abs < 0.6 && gap < 3.0 && !hold)
  c := { c with stuck := if stuck then c.stuck + dt else 0.0, back := fmax 0.0 (c.back - dt), honk := fmax 0.0 (c.honk - dt), panic := fmax 0.0 (c.panic - dt) }
  if c.stuck > 3.5 && c.honk ≤ 0.0 && c.b.p.dist s.me.p < 40.0 then
    c := { c with honk := 4.0 + 5.0 * rnd s.seed 4 }
    sound 8 0.4
  if c.stuck > 7.0 then c := { c with back := 1.3, stuck := 3.0 }
  return { c with d := steerTo c aim want }

/-- A patrol car. It chases what it sees and otherwise searches around the place where the player was seen last. Low levels follow and block, and from level three the cars ram. -/
def copAI (i : Nat) (c : Car) (dt : Float) : G Car := do
  let s ← get
  let ram := s.heat ≥ 3.0
  let mv := s.me.v.len
  -- cars of a group come from both sides instead of queueing behind the player
  let flank := if mv > 6.0 && c.b.p.distF s.me.p > 7.0 then ((c.id % 3).toFloat - 1.0) * 2.7 else 0.0
  let goal := s.me.p + (if ram then 0.6 else 0.25 : Float) • s.me.v + flank • s.me.v.flat.norm.cross V3.up
  let dist := c.b.p.distF s.me.p
  let v := c.b.v.dot c.b.fwd
  let e := (s.me.p - c.b.p)
  let direct : Bool ← if dist < 90.0 then do
      let t ← Map.rayBoxes (c.b.p + ⟨0, 0.8, 0⟩) e.norm e.len
      pure (decide (t ≥ e.len - 0.5))
    else pure false
  let mut c := { c with back := fmax 0.0 (c.back - dt), stuck := if v.abs < 1.0 && dist > 14.0 then c.stuck + dt else 0.0 }
  if c.stuck > 1.6 then c := { c with back := 1.2, stuck := 0.0 }
  if direct then
    -- from level four the second officer shoots out of the window
    if s.heat ≥ 4.0 && s.inCar != 0 && c.crew > 0 && dist < 34.0 && (← rand) < dt * 1.3 then
      let o := c.b.p + (0.75 : Float) • c.b.up + (1.2 : Float) • c.b.fwd
      let d := (s.me.p + ⟨0, 0.6, 0⟩ - o).norm + (0.05 : Float) • (⟨← randR (-1) 1, ← randR (-0.5) 0.5, ← randR (-1) 1⟩ : V3)
      sound 0 (0.5 * sat (1.2 - dist / 60.0))
      puff { p := o + 0.4 • d, v := c.b.v, life := 0.05, r0 := 0.35, r1 := 0.2, c := ⟨9, 6, 2.4⟩, kind := 1 }
      bullet o d.norm 5.0 70 c.id false o
    let stop := s.inCar == 0 && dist < 13.0
    let chase := if ram then 10.0 + dist * 0.7 + mv else if dist < 11.0 then fmax 0.0 (mv - 1.0) else 5.0 + dist * 0.5 + mv
    let speed := if stop then 0.0 else if s.inCar != 0 && mv < 3.0 && dist < 12.0 then 0.0 else fmin chase (26.0 + 4.5 * s.heat)
    let g := clearAhead s i c 6.0
    let speed := if g < 4.0 && dist > 16.0 then fmin speed 7.0 else speed
    return { c with d := { steerTo c goal speed with hand := stop && v > 4.0 } }
  let there := if s.spot then s.me.p else s.lastSeen
  -- walk on the road graph towards that place, and wander once it is reached
  let search := !s.spot && c.b.p.distF there < 45.0
  let pb := nodes[c.bn]!
  if c.b.p.distF pb < 11.0 then
    let n := nextNode c.a c.bn (← rand) (if search then none else some there)
    c := { c with a := c.bn, bn := n }
  let pb := nodes[c.bn]!
  let l := c.b.p.distF pb
  return { c with d := steerTo c pb (fmin (if search then 13.0 else 24.0 + 2.0 * s.heat) (8.0 + l * 0.55)) }

/-- a rival on the race course; `rub` makes the leaders wait and the last ones hurry -/
def raceAI (c0 : Car) (dt : Float) (ps : Array V3) (rub : Float) : Car := Id.run do
  let mut c := c0
  let last := ps.size - 1
  if c.b.p.distF ps[min c.cp last]! < 13.0 && c.cp < ps.size then c := { c with cp := c.cp + 1 }
  let g := ps[min c.cp last]!
  let n := ps[min (c.cp + 1) last]!
  let l := c.b.p.distF g
  let bend := ((g - c.b.p).flat.norm).dot (n - g).flat.norm
  let v := c.b.v.dot c.b.fwd
  let corner := if c.cp ≥ last || bend > 0.8 then 50.0 else 10.5
  let want := fmin (32.0 * rub) ((corner * corner + 2.0 * 7.0 * fmax (l - 9.0) 0.0).sqrt)
  c := { c with back := fmax 0.0 (c.back - dt), stuck := if v.abs < 1.0 then c.stuck + dt else 0.0 }
  if c.stuck > 1.8 then c := { c with back := 1.1, stuck := 0.0 }
  let d := if c.cp ≥ ps.size then { brake := 1.0 } else steerTo c g want
  return { c with d }

/-! ## People on the pavements -/

/-- corner `c` of the pavement around block (i, j) -/
def corner (i j c : Nat) (o : Float) : V3 :=
  let e := hw + 1.6 + o
  ⟨if c == 0 || c == 3 then xs[i]! + e else xs[i + 1]! - e, Map.G + 0.15, if c < 2 then zs[j]! + e else zs[j + 1]! - e⟩

def stepPed (i : Nat) (dt : Float) : G Unit := do
  let s ← get
  let p := s.peds[i]!
  let me := s.me.p
  let off := 1.6 * rnd p.id.toUInt32 8
  let mut p := { p with t := p.t + dt, cool := p.cool - dt }
  let mut want := V3.zero
  let mut fire := false
  match p.act with
  | .sit | .ride => pure ()
  | .walk =>
    let g := corner p.bi p.bj p.bc off
    let e := (g - p.p).flat
    if e.len < 1.0 then
      -- next corner of the block, or across the street
      let r ← rand
      let turn := if p.id % 2 == 0 then 1 else 3
      if r < 0.3 then
        let (ni, nj, nc) := match p.bc with
          | 0 => if r < 0.15 && p.bi > 0 then (p.bi - 1, p.bj, 1) else if p.bj > 0 then (p.bi, p.bj - 1, 3) else (p.bi, p.bj, 1)
          | 1 => if r < 0.15 && p.bi + 2 < nx then (p.bi + 1, p.bj, 0) else if p.bj > 0 then (p.bi, p.bj - 1, 2) else (p.bi, p.bj, 2)
          | 2 => if r < 0.15 && p.bi + 2 < nx then (p.bi + 1, p.bj, 3) else if p.bj + 2 < nz then (p.bi, p.bj + 1, 1) else (p.bi, p.bj, 3)
          | _ => if r < 0.15 && p.bi > 0 then (p.bi - 1, p.bj, 2) else if p.bj + 2 < nz then (p.bi, p.bj + 1, 0) else (p.bi, p.bj, 0)
        p := { p with bi := ni, bj := nj, bc := nc }
      else p := { p with bc := (p.bc + turn) % 4 }
    want := (1.15 + 0.5 * rnd p.id.toUInt32 11) • e.norm
    -- step aside when a car comes close
    for c in s.cars do
      let q := p.p - c.b.p
      let v := c.b.v
      if q.x.abs < 9.0 && q.z.abs < 9.0 && v.len > 6.0 && q.dot v > 0.0 && (q.flat - (q.dot v / v.dot v) • v.flat).len < 2.0 then
        p := { p with act := .flee, t := 0.0, goal := c.b.p }
  | .idle =>
    if p.role == 2 && p.p.dist me < 34.0 then p := { p with act := .chase, t := 0.0 }
    if p.role == 0 && p.t > 4.0 then p := { p with act := .walk }
  | .hands =>
    -- the gun of the player keeps this person here, and `held` counts the time
    p := { p with yaw := dampA p.yaw (yawOf (me - p.p)) 8.0 dt }
    if p.held > 1.5 && !p.robbed then
      drop (p.p + (0.8 : Float) • (me - p.p).flat.norm) 0 (30 + (← randN 90))
      sound 3 0.4
      p := { p with robbed := true, act := .flee, t := 0.0, goal := me }
      modify fun s => { s with peds := s.peds.set! i p }
      crime 0.5 2.4
    else if p.t > 0.35 then p := { p with act := .flee, t := 0.0, goal := me }
  | .phone =>
    -- first some distance, then the call
    if p.t < 1.4 then want := (4.4 : Float) • (p.p - p.goal).flat.norm
    else p := { p with yaw := dampA p.yaw (yawOf (p.goal - p.p)) 6.0 dt }
    if s.tipId != p.id then p := { p with act := .flee, t := 0.0 }
  | .cower => if p.t > 9.0 then p := { p with act := .flee, t := 0.0 }
  | .flee =>
    let e := (p.p - p.goal).flat.norm
    want := (4.6 + rnd p.id.toUInt32 12) • e
    if p.t > 7.0 then p := { p with act := .walk, t := 0.0 }
  | .down =>
    p := { p with fall := fmin 1.0 (p.fall + dt * 2.6) }
    if p.hp > 0.0 && p.t > 3.2 then p := { p with act := if p.role == 0 then .flee else if p.role == 3 then .idle else .chase, fall := 0, t := 0.0, goal := me }
  | .chase | .shoot | .punch =>
    -- officers who lost sight walk to the place where they saw the player last
    let lost := p.role == 1 && !s.spot && s.heat ≥ 0.5
    let e := (if lost then s.lastSeen + ⟨6.0 * (p.id.toFloat * 2.4).sin, 0, 6.0 * (p.id.toFloat * 2.4).cos⟩ else me) - p.p
    let l := e.len
    let calm := p.role == 1 && s.heat < 0.5
    if calm then
      want := V3.zero
      if p.t > 6.0 then p := { p with act := .walk, role := 0, gun := 0 }
    else
      let armed := p.gun > 0 && (p.role == 2 || s.heat ≥ 3.0 || s.heat ≥ 2.0 && s.time - s.shotT < 10.0)
      let reach := if armed then (if p.gun == 1 then 17.0 else 24.0) else 1.3
      let see : Bool ← if l < 60.0 then do
          let t ← Map.rayBoxes (p.p + ⟨0, 1.5, 0⟩) e.norm (fmax (l - 0.6) 0.1)
          pure (decide (t ≥ l - 0.7))
        else pure false
      if l > reach || !see then want := (if l > 9.0 then 4.7 else 3.0) • e.flat.norm
      else if armed then
        -- strafe a little while shooting
        let sd := e.flat.norm.cross V3.up
        want := (0.9 * (s.time * 0.8 + p.id.toFloat * 2.0).sin) • sd
      if armed && !lost && see && l < reach + 14.0 then
        p := { p with aim := approach p.aim 1.0 (dt * 4.0), yaw := dampA p.yaw (yawOf e) 9.0 dt, walkT := Float.atan2 (me.y - p.p.y) l }
        if p.cool ≤ 0.0 && p.aim > 0.95 then
          fire := true
          p := { p with cool := if p.gun == 2 then 0.16 + (if p.id % 7 == (s.time * 1.3).toUInt32.toNat % 7 then 0.9 else 0.0) else 0.8 }
      else
        -- at low levels the officers only point their guns
        let warn := p.role == 1 && p.gun > 0 && !lost && see && l < 13.0
        p := { p with aim := approach p.aim (if warn then 1.0 else 0.0) (dt * 3.0), walkT := if warn then Float.atan2 (me.y - p.p.y) l else p.walkT, yaw := if warn then dampA p.yaw (yawOf e) 9.0 dt else p.yaw }
      if !armed && l < 1.5 && s.inCar == 0 && p.role == 2 && p.cool ≤ 0.0 then
        p := { p with cool := 1.0, punch := 0.01 }
        hurtMe 8.0 (2.0 • e.norm)
        sound 7 0.6
      if l > 190.0 && p.role != 2 then p := { p with t := 1e6 }
  if p.punch > 0.0 then p := { p with punch := if p.punch > 1.0 then 0.0 else p.punch + dt * 3.0 }
  if p.act != .sit then
    -- motion: people on their feet steer, falling people fly
    let gy ← floorY p.p.x p.p.z (p.p.y + 0.3)
    let onG := p.p.y ≤ gy + 0.04
    let v := if p.act == .down then (if onG then dampV p.v ⟨0, p.v.y, 0⟩ 3.5 dt else p.v) else let u := dampV p.v want 7.0 dt; ⟨u.x, p.v.y, u.z⟩
    let v : V3 := ⟨v.x, if onG && v.y ≤ 0.0 then 0.0 else v.y - 9.81 * dt, v.z⟩
    let q := p.p + dt • v
    let q : V3 := if q.y < gy then ⟨q.x, gy, q.z⟩ else if onG && q.y < gy + 0.3 && v.y ≤ 0.0 then ⟨q.x, gy, q.z⟩ else q
    let o ← pushOut q.x q.z 0.32 (q.y + 0.3) (q.y + 1.6)
    let q := if o.y > 0.5 then ⟨o.x, q.y, o.z⟩ else q
    let sp := v.flat.len
    let yaw := if p.act != .down && p.aim < 0.3 && sp > 0.4 then dampA p.yaw (yawOf v) 8.0 dt else p.yaw
    p := { p with p := q, v, spd := if p.act == .down then 0.0 else sp, yaw, ph := p.ph + dt * (2.6 + 1.75 * sp) * (if sp > 0.15 then 1.0 else 0.0), ground := onG }
    if q.y < -0.6 then p := { p with t := 1e6 }
  -- cars hit people
  if p.act != .sit then
    for c in s.cars do
      let v := c.b.v.len
      if v > 2.4 then
        let e := p.p + ⟨0, 0.5, 0⟩ - c.b.p
        if e.x.abs < 4.0 && e.z.abs < 4.0 && e.y.abs < 1.6 then
          let l := c.b.q.conj.rot e
          if l.x.abs < c.b.h.x + 0.25 && l.z.abs < c.b.h.z + 0.25 && !(p.act == .down && p.t < 0.5) then
            let mine := c.role == 2
            let dmg := (v - 2.0) * 7.5
            sound 7 0.8
            let was := p.act == .down
            p := { p with p := p.p + ⟨0, 0.1, 0⟩, v := 0.85 • c.b.v + ⟨0, 1.6 + v * 0.16, 0⟩, act := .down, fall := if was then p.fall else 0.05, t := 0.0, hp := p.hp - dmg }
            modify fun s => { s with peds := s.peds.set! i p }
            if p.hp ≤ 0.0 && !was then loot p
            if mine && !was then
              if p.role == 1 then (if p.hp ≤ 0.0 then crime 0.7 5.0 else crime 0.4 3.6) else if p.role == 0 then (if p.hp ≤ 0.0 then crime 0.55 3.4 else crime 0.25 2.4)
  modify fun s => { s with peds := s.peds.set! i p }
  if fire then
    let o := p.p + ⟨0, 1.42, 0⟩ + 0.6 • dirY p.yaw
    let tgt := me + ⟨0, if s.inCar != 0 then 0.7 else 1.0, 0⟩
    let spread := (if p.role == 1 then 0.05 else 0.06) + 0.004 * s.me.v.len
    let d := (tgt - o).norm + spread • (⟨← randR (-1) 1, ← randR (-0.6) 0.6, ← randR (-1) 1⟩ : V3)
    sound 0 (0.7 * sat (1.2 - p.p.dist me / 70.0))
    puff { p := o + 0.35 • d, v := V3.zero, life := 0.05, r0 := 0.35, r1 := 0.2, c := ⟨9, 6, 2.4⟩, kind := 1 }
    bullet o d.norm (if p.gun == 2 then 4.5 else 7.0) 70 p.car false o

/-! ## Filling the streets around the player -/

def farFromView (s : World) (p : V3) : Bool :=
  let e := p - s.ceye
  let f := -s.v.back
  let l := e.len
  l > 170.0 || e.dot f < l * 0.35

def spawnTraffic : G Unit := do
  let s ← get
  let me := s.me.p
  -- a random road near the player
  let k ← randN nodes.size
  let a := nodes[k]!
  let da := a.distF me
  if da > 260.0 || (adj[k]!).isEmpty then return
  let es := adj[k]!
  let e := es[(← randN es.size)]!
  let b := nodes[e.to.toNat]!
  let d := (b - a).flat.norm
  let t ← randR 0.15 0.75
  let r ← rand
  let lane := if e.kind == 1 then 2.5 else if e.kind == 2 && r < 0.5 then 5.6 else 1.9
  let p := a.lerp b t + lane • d.cross V3.up
  let dm := p.distF me
  if dm < 45.0 || dm > 250.0 || !farFromView s p then return
  if s.cars.any fun c => c.b.p.distF p < 11.0 then return
  let shape := pickShape (← rand)
  let y ← groundY p.x p.z (p.y + 1.0)
  let id ← spawnCar shape ⟨p.x, y, p.z⟩ (yawOf d) 1
  let n := nextNode k e.to.toNat (← rand) none
  modify fun s => { s with cars := s.cars.modify (s.cars.size - 1) fun c => if c.id == id then { c with a := k, bn := e.to.toNat, c := n, lane, b := { c.b with v := (8.0 : Float) • d } } else c }

def spawnPed : G Unit := do
  let s ← get
  let me := s.me.p
  -- Sample a block near the player. Keep the normal visibility and
  -- distance checks so nobody materialises on the pavement in front.
  let nearby := fun (roads : Array Float) (coord : Float) => do
    let x := coord + ((← rand) - 0.5) * 284.0
    let mut k := 0
    for i in [1:roads.size - 1] do
      if roads[i]! ≤ x then k := i
    pure k
  let i ← nearby xs me.x
  let j ← nearby zs me.z
  let c ← randN 4
  let a := corner i j c 0.8; let b := corner i j ((c + 1) % 4) 0.8
  let r ← rand
  let p := a.lerp b r
  let d := p.distF me
  if d < 24.0 || d > 130.0 || (d < 90.0 && !farFromView s p) then return
  if s.peds.any (fun q => q.p.distF p < 1.35) then return
  let id ← freshId
  let ped := Person.make s.seed id p (yawOf (b - a))
  set { ← get with peds := (← get).peds.push { ped with bi := i, bj := j, bc := if id % 2 == 0 then (c + 1) % 4 else c } }

/-- Is this place on the run-up of a ramp? No car may park there, because it would block the jump. -/
def runUp (s : World) (p : V3) : Bool := s.ramps.any fun (r : V3 × Float × UInt32) =>
  let e := p - r.1
  let f := dirY r.2.1
  (e.dot f).abs < 150.0 && (e.dot (f.cross V3.up)).abs < 3.4

/-- parked cars wait asleep at the kerb -/
def spawnParked : G Unit := do
  let s ← get
  let me := s.me.p
  let n := s.l.plan.parked.size
  if n == 0 then return
  for q in [0:16] do
    let i := (s.tick * 16 + q) % n
    if s.parkGone.getD i 0.0 ≤ 0.0 then
      let (p, yaw) := s.l.plan.parked[i]!
      let d := p.distF me
      if d < 150.0 && (d > 60.0 || s.tick < 200) && !runUp s p && !(s.cars.any fun c => c.b.p.distF p < 6.0) then
        let id ← spawnCar (pickShape (rnd i.toUInt32 5)) p yaw 6
        modify fun s => { s with parkGone := s.parkGone.set! i 1.0, cars := s.cars.modify (s.cars.size - 1) fun c => if c.id == id then { c with asleep := true, parkIdx := i + 1 } else c }

/-- remove what is far away and top the streets up -/
def populate : G Unit := do
  let s ← get
  let me := s.me.p
  let keep := fun (c : Car) =>
    let d := c.b.p.distF me
    c.role == 2 || c.id == s.jobCar || c.role == 4 || c.role == 5 && s.job > 0 || c.id == s.inCar
      || !(c.role == 6 && d > 12.0 && runUp s c.b.p) && (d < (if c.role == 6 || c.role == 0 then 175.0 else 290.0) && c.b.p.y > -8.0 && !(c.dead && c.fire < -25.0 && d > 40.0) && !(c.stuck > 14.0 && farFromView s c.b.p))
  let freed := s.cars.filter fun c => c.parkIdx > 0 && !keep c
  let pg := freed.foldl (init := s.parkGone) fun g c => g.set! (c.parkIdx - 1) 0.0
  let cars := s.cars.filter keep
  let peds := s.peds.filter fun p => p.act == .sit || p.role == 3 || p.role == 2 && s.job > 0 || (p.p.distF me < 170.0 && p.t < 1e5 && !(p.act == .down && p.t > 22.0))
  let junk := s.junk.filter fun j => j.keep || (j.b.p.distF me < 190.0 && j.b.p.y > -6.0)
  set { s with cars, peds, junk, parkGone := pg }
  let busy := 1.0 - 0.45 * smoothF 22.0 24.0 s.hour - 0.45 * smoothF 5.5 3.0 s.hour * (if s.hour < 6.0 then 1.0 else 0.0)
  let nT := (cars.filter fun c => c.role == 1).size
  let nP := (cars.filter fun c => c.role == 6).size
  let want := (22.0 * busy).toUInt32.toNat
  if nT < want then for _ in [0:4] do spawnTraffic
  if nP < 20 then spawnParked
  let city := inCity me.x me.z || me.z > 600.0 && me.z < 700.0
  let capacity := (34.0 * busy).toUInt32.toNat
  if city && peds.size < capacity then
    for _ in [0:min 5 (capacity - peds.size)] do spawnPed

/-! ## Police -/

/-- patrol units on the road at each level, and the pause before the next one arrives -/
def units : Array Nat := #[0, 1, 2, 3, 5, 6]
def pause : Array Float := #[6.0, 10.0, 8.0, 6.0, 4.5, 3.5]

/-- close the road at p for somebody who drives in direction d: spikes and a patrol car, and from level four a full roadblock -/
def block (p d : V3) : G Unit := do
  let s ← get
  let y ← groundY p.x p.z 60.0
  -- the strip closes the lanes of the player, and the other side stays open
  let q : V3 := (⟨p.x, y, p.z⟩ : V3) + (2.4 : Float) • d.cross V3.up
  let id ← spawnCar 5 ((⟨p.x, y, p.z⟩ : V3) + (5.6 : Float) • d.cross V3.up + (4.0 : Float) • d) (yawOf (d.cross V3.up)) 3
  -- from level four a second car and two officers close the other side
  if s.heat ≥ 4.0 then
    let r := d.cross V3.up
    let id2 ← spawnCar 5 ((⟨p.x, y, p.z⟩ : V3) - (3.6 : Float) • r + (5.0 : Float) • d) (yawOf (-r)) 3
    modify fun s => { s with cars := s.cars.map fun c => if c.id == id2 then { c with crew := 0, d := { hand := true, brake := 1.0 } } else c }
    for x in [-6.4, 2.0] do
      let q := (⟨p.x, y, p.z⟩ : V3) + (x : Float) • r + (7.0 : Float) • d
      let pid ← freshId
      modify fun s => { s with peds := s.peds.push (Person.cop pid q (yawOf (-d)) 2) }
  modify fun s => { s with spikeT := 24.0 - 2.0 * s.heat, spikes := s.spikes.push (q, d, 0.0), cars := s.cars.map fun c => if c.id == id then { c with crew := 2, stuck := 0.0 } else c }

/-- a strip of spikes across the road in front of a fast player -/
def spikes (dt : Float) : G Unit := do
  let s ← get
  let s : World := { s with spikeT := s.spikeT - dt, spikes := (s.spikes.map fun (q : V3 × V3 × Float) => (q.1, q.2.1, q.2.2 + dt)).filter fun q => q.2.2 < 40.0 && q.1.distF s.me.p < 260.0 }
  set s
  if s.heat ≥ 3.0 && s.spot && s.inCar != 0 && s.spikeT ≤ 0.0 && s.me.v.flat.len > 13.0 && inCity s.me.p.x s.me.p.z then
    -- the road under the player and the way they drive on it
    let v := s.me.v
    let alongZ := v.z.abs > v.x.abs
    let near := fun (a : Array Float) (x : Float) => a.foldl (init := 1e9) fun b y => if (y - x).abs < (b - x).abs then y else b
    let d : V3 := if alongZ then ⟨0, 0, signF v.z⟩ else ⟨signF v.x, 0, 0⟩
    let p := s.me.p + (95.0 : Float) • d
    let p : V3 := if alongZ then ⟨near xs p.x, 0, p.z⟩ else ⟨p.x, 0, near zs p.z⟩
    let off := if alongZ then (p.x - s.me.p.x).abs else (p.z - s.me.p.z).abs
    if off < hw && inCity p.x p.z then
      block p d
  for (p, d, _) in (← get).spikes do
    for i in [0:(← get).cars.size] do
      let c := (← get).cars[i]!
      if c.role != 3 && c.shape != 8 && !c.dead then
        let e := c.b.p - p
        if (e.dot d).abs < 1.6 && (e.dot (d.cross V3.up)).abs < 3.4 && e.y.abs < 1.2 && c.b.v.len > 2.0 then
          for w in [0:4] do burst i w

def police (dt : Float) : G Unit := do
  let s ← get
  let n := s.heat.floor
  -- seen by an officer or a patrol car?
  let me := s.me.p
  let mut see := false
  -- While they search, they only see what is in front of them. A car that they do not look for and a crouching person are harder to notice.
  let hidden := !s.spot && s.inCar != 0 && s.inCar != s.known
  let sight := if s.spot then 1.0 else if hidden then 0.32 else if s.inCar == 0 && s.me.crouch > 0.5 then 0.55 else 0.85
  let faces := fun (e : V3) (f : V3) => s.spot || e.len < 7.0 || e.flat.norm.dot f.flat.norm > 0.45
  for p in s.peds do
    if p.role == 1 && p.act != .down && p.act != .sit && p.p.dist me < 60.0 * sight && !see then
      let e := me - p.p
      if faces e (dirY p.yaw) then
        let t ← Map.rayBoxes (p.p + ⟨0, 1.5, 0⟩) e.norm e.len
        if t ≥ e.len - 0.8 then see := true
  for c in s.cars do
    if c.role == 3 && !c.dead && c.b.p.dist me < 75.0 * sight && !see then
      let e := me - c.b.p
      if faces e c.b.fwd then
        let t ← Map.rayBoxes (c.b.p + ⟨0, 0.9, 0⟩) e.norm e.len
        if t ≥ e.len - 0.6 then see := true
  if let some (p, _, _) := s.chop then
    if p.distF me < 60.0 && n ≥ 4.0 then see := true
  modify fun s => { s with spot := see && n ≥ 1.0, known := if see then s.inCar else s.known }
  -- a call to the police takes a few seconds and ends when somebody stops the witness
  if s.tipId != 0 then
    match s.peds.find? (·.id == s.tipId) with
    | some w =>
      if w.act != .phone then
        modify fun s => { s with tipId := 0 }
        World.say "The witness dropped the phone." 3
      else if w.t > 6.0 || n ≥ 1.0 then
        let to := fmin s.tipCap (if s.tipK ≥ 1.1 then 2.0 else 1.0)
        modify fun s => { s with tipId := 0, heat := fmax s.heat to, seen := fmax s.seen (7.0 + 5.0 * to), lastSeen := s.tipAt, copT := if n ≥ 1.0 then s.copT else 3.0,
                                 peds := s.peds.map fun q => if q.id == w.id then { q with act := .flee, t := 0.0, robbed := true } else q }
        if n < 1.0 then World.say "The police know about it. They are on their way." 4
    | none => modify fun s => { s with tipId := 0 }
  if n ≥ 1.0 then
    if see then modify fun s => { s with seen := 7.0 + 5.0 * n, lastSeen := me }
    else
      -- The search only counts once patrol cars are in the area, so nobody gets away before the police arrive. Another car works twice as fast.
      let here := s.cars.any fun c => c.role == 3 && !c.dead && c.b.p.distF me < 190.0
      let rate := (if here then 1.0 else 0.3) * (if hidden then 2.0 else if me.distF s.lastSeen > 140.0 then 1.35 else 1.0)
      modify fun s => { s with seen := s.seen - rate * dt }
      -- from level two people on the street tell the officers roughly where the player went, unless the player has changed the car
      if n ≥ 2.0 && !hidden && (← rand) < dt * (0.05 + 0.03 * n) then
        let a ← randR (-32) 32; let b ← randR (-32) 32
        modify fun s => { s with lastSeen := me + (0.8 : Float) • s.me.v + ⟨a, 0, b⟩ }
      if (← get).seen ≤ 0.0 then
        modify fun s => { s with heat := 0.0, seen := 0.0 }
        World.say "The police lost you."
  else if s.heat > 0.0 then modify fun s => { s with heat := fmax 0.0 (s.heat - dt * 0.03) }
  spikes dt
  -- send units
  let level := n.toUInt32.toNat
  let there := (s.cars.filter fun c => c.role == 3 && !c.dead).size
  let want := units[level]!
  modify fun s => { s with copT := s.copT - dt }
  if n ≥ 1.0 && there < want && s.copT ≤ 0.0 then
    -- a grid node out of view at some distance
    let mut tries := 0
    while tries < 14 do
      tries := tries + 1
      let k ← randN nodes.size
      let p := nodes[k]!
      let d := p.distF me
      if d > 70.0 && d < 210.0 && (tries > 9 || farFromView s p) && !(s.cars.any fun c => c.b.p.distF p < 9.0) then
        let m := nextNode k k 0.3 (some s.lastSeen)
        let dir := (nodes[m]! - p).flat.norm
        let q := p + (2.0 : Float) • dir.cross V3.up
        let y ← groundY q.x q.z (q.y + 1.0)
        -- the top level also sends heavy wagons with three officers
        let heavy := level == 5 && there % 3 == 2
        let id ← spawnCar (if heavy then 2 else 5) ⟨q.x, y, q.z⟩ (yawOf dir) 3
        modify fun s => { s with copT := pause[level]!, cars := s.cars.map fun c => if c.id == id then { c with a := k, bn := m, crew := if heavy then 3 else 2, col := if heavy then ⟨0.05, 0.06, 0.08⟩ else c.col, b := { c.b with v := (10.0 : Float) • dir } } else c }
        tries := 99
  -- officers get out when they are close to a slow target
  for i in [0:(← get).cars.size] do
    let c := (← get).cars[i]!
    if c.role == 3 && c.crew > 0 && !c.dead && c.b.v.len < 2.5 && c.b.p.distF me < 26.0 && (s.me.v.len < 5.0 || c.stuck > 4.0) && n ≥ 1.0 then
      for k in [0:c.crew] do
        let id ← freshId
        let p := c.b.p + (if k == 1 then -1.6 else 1.6) • c.b.left + (if k == 2 then -1.4 else 0.0) • c.b.fwd
        let y ← floorY p.x p.z (p.y + 0.5)
        modify fun s => { s with peds := s.peds.push { Person.cop id ⟨p.x, y, p.z⟩ (yawOf (me - p)) (if n ≥ 4.0 then 2 else 1) with car := c.id, cool := 0.8 } }
      sound 5 0.4
      modify fun s => { s with cars := s.cars.set! i { c with crew := 0, d := { brake := 1.0, hand := true } } }
  -- arrest: an officer next to a slow player with a low record
  let close := s.peds.any fun p => p.role == 1 && p.act != .down && p.p.dist me < 2.3
  let slow := s.me.v.len < 2.0
  if close && slow && s.heat ≥ 1.0 && s.heat < 3.0 && s.over ≤ 0.0 then
    modify fun s => { s with grab := s.grab + dt }
    if s.grab > 2.6 then modify fun s => { s with over := 0.01, busted := true, grab := 0.0 }
  else modify fun s => { s with grab := fmax 0.0 (s.grab - dt) }
  -- the helicopter joins at heat four
  match s.chop with
  | none => if n ≥ 4.0 then modify fun s => { s with chop := some (me + ⟨170, 60, -140⟩, V3.zero, 0.0) }
  | some (p, v, cool) =>
    let goal := if n ≥ 3.0 then (if s.spot then me else s.lastSeen) + ⟨34.0 * (s.time * 0.32).cos, 34.0, 34.0 * (s.time * 0.32).sin⟩ else p + ⟨60, 25, 60⟩
    let v := dampV v ((0.75 : Float) • (goal - p) |> fun e => if e.len > 32.0 then (32.0 / e.len) • e else e) 1.1 dt
    let p := p + dt • v
    let mut cool := cool - dt
    if n ≥ 5.0 && cool < 0.0 && s.spot && p.dist me < 75.0 then
      cool := if (s.time * 0.5).sin > 0.0 then 0.13 else 1.0
      let o := p + ⟨0, -1.2, 0⟩
      let d := (me + ⟨0, 0.7, 0⟩ - o).norm + (0.05 : Float) • (⟨← randR (-1) 1, ← randR (-1) 1, ← randR (-1) 1⟩ : V3)
      sound 0 0.35
      bullet o d.norm 4.5 140 0 false o
    modify fun s => { s with chop := if n < 3.0 && p.dist me > 260.0 then none else some (p, v, cool) }
end Crowd

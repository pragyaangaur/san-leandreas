import SL.Game.Story
/-!
# Jobs, gems, shops and the sandbox

`tick` looks at the current step of a job once per frame and moves on when it is done.
-/
open Map World Story

namespace Jobs

/-- nearest crossing to a place -/
def nearNode (p : V3) : Nat := Id.run do
  let mut b := 0; let mut d := 1e9
  for h : i in [0:nodes.size] do
    let e := nodes[i].distF p
    if e < d then d := e; b := i
  return b

/-- shortest way over the road graph -/
def path (from' to' : V3) : Array V3 := Id.run do
  let s := nearNode to'; let e := nearNode from'
  let n := nodes.size
  let mut dist : Array Float := (Array.replicate n 1e9).set! s 0.0
  let mut done : Array Bool := Array.replicate n false
  let mut prev : Array Nat := Array.replicate n n
  for _ in [0:n] do
    let mut u := n; let mut b := 1e8
    for i in [0:n] do
      if !done[i]! && dist[i]! < b then b := dist[i]!; u := i
    if u == n || u == e then break
    done := done.set! u true
    for r in adj[u]! do
      let k := r.to.toNat
      let d := b + nodes[u]!.dist nodes[k]!
      if d < dist[k]! then dist := dist.set! k d; prev := prev.set! k u
  let mut r := #[from']
  let mut u := e
  -- skip the first crossing when it lies behind
  if prev[u]! < n && (nodes[prev[u]!]!).distF from' < nodes[u]!.distF nodes[prev[u]!]! then u := prev[u]!
  for _ in [0:n] do
    if u ≥ n then break
    r := r.push nodes[u]!
    u := prev[u]!
  return r.push to'

def spawnAt (shape : Nat) (p : V3) (yaw : Float) (role : Nat) : G Nat := do
  let y ← floorY p.x p.z (p.y + 2.0)
  -- clear the space first
  modify fun s => { s with cars := s.cars.filter fun c => c.id == s.inCar || c.b.p.distF p > 5.5 }
  Crowd.spawnCar shape ⟨p.x, y, p.z⟩ yaw role

/-- a car of the job that drives through the streets like a citizen -/
def spawnDriver (shape : Nat) (p : V3) (yaw : Float) (role : Nat) (hp : Float) (col : V3) : G Unit := do
  let id ← spawnAt shape p yaw role
  let a := nearNode p
  let b := Crowd.nextNode a a 0.4 none
  modify fun s => { s with jobCar := id, cars := s.cars.map fun c => if c.id == id then { c with a := a, bn := b, c := Crowd.nextNode a b 0.6 none, hp, col } else c }

/-- put the player on foot next to somebody and start the dialogue -/
def openScene (who : Nat) (p : V3) (lines : Array (Nat × String)) : G Unit := do
  let s ← get
  let y ← floorY p.x p.z (p.y + 2.5)
  let o ← pushOut p.x p.z 0.5 (y + 0.4) (y + 1.6)
  let p : V3 := if o.y > 0.5 then ⟨o.x, y, o.z⟩ else ⟨p.x, y, p.z⟩
  let e := (s.me.p - p).flat
  let d := if e.len < 0.3 then (⟨0, 0, 1⟩ : V3) else e.norm
  let q := p + (1.45 : Float) • d
  let o ← pushOut q.x q.z 0.35 (q.y + 0.4) (q.y + 1.6)
  let q : V3 := if o.y > 0.5 then ⟨o.x, q.y, o.z⟩ else q
  let d := (q - p).flat.norm
  modify fun s => { s with
    scene := true, lines, lineT := 0, npc := some (who, p, yawOf d), aiming := 0, noteT := 0, inCar := 0,
    cars := s.cars.map (fun c => if c.id == s.inCar && s.inCar != 0 then { c with role := 0, d := { hand := true, brake := 1.0 }, b := { c.b with v := V3.zero, w := V3.zero } } else c) |>.filter fun c => c.id == s.jobCar || c.b.p.distF p > 3.6 || c.role != 1 && c.role != 6
    me := { s.me with p := q, v := V3.zero, spd := 0, act := .idle, aim := 0, crouch := 0, yaw := yawOf (-d) }, cyaw := yawOf (-d) }

/-- steps at which a failed job can start again -/
def isCheckpoint : Step → Bool
  | .lose .. | .say .. | .talk .. => false
  | _ => true

/-- set a step up when it begins -/
def enter : G Unit := do
  let s ← get
  let some (j, st) := current s | return
  modify fun s => { s with sub := 0, jobT := 0, lastJump := 0, place := 1, susp := 0 }
  if isCheckpoint st then
    let car := match s.carIdx s.inCar with | some i => s.cars[i]!.shape | none => 99
    modify fun s => { s with cpJob := s.job, cpStep := s.step, cp := s.me.p, cpYaw := s.me.yaw, cpCar := car }
  match st with
  | .go _ _ _ t _ => modify fun s => { s with jobT := t }
  | .take p yaw shape _ =>
    let id ← spawnAt shape p yaw 0
    modify fun s => { s with jobCar := id }
  | .heat n w t =>
    modify fun s => { s with heat := if s.noHeat then 0.0 else fmax s.heat n, seen := 7.0 + 5.0 * n, lastSeen := s.me.p, copT := 3.0 }
    line w t
  | .race ps n _ t =>
    modify fun s => { s with jobT := t, count := 3.6 }
    let f := (ps[0]! - s.me.p).flat.norm
    let r := f.cross V3.up
    for k in [0:n] do
      let p := s.me.p + (if k == 0 then 4.0 else if k == 1 then 0.2 else 4.0 : Float) • (-1.0 • r) + (if k == 0 then 1.0 else if k == 1 then 9.0 else 10.0 : Float) • f
      let _ ← spawnAt (#[1, 5, 7][k % 3]!) p (yawOf f) 4
      modify fun s => { s with cars := s.cars.modify (s.cars.size - 1) fun c => { c with shape := if k % 3 == 1 then 0 else c.shape, col := (#[⟨0.1, 0.5, 0.55⟩, ⟨0.7, 0.7, 0.72⟩, ⟨0.35, 0.12, 0.45⟩] : Array V3)[k % 3]! } }
  | .rings _ _ t => modify fun s => { s with jobT := t }
  | .clear ps _ =>
    for p in ps do
      let id ← freshId
      let o ← pushOut p.x p.z 0.5 (p.y + 0.3) (p.y + 1.6)
      modify fun s => { s with peds := s.peds.push (Person.thug id ⟨o.x, p.y, o.z⟩ (id.toFloat * 1.7)) }
  | .wreck p yaw shape _ => spawnDriver shape p yaw 5 (if shape == 4 then 130 else 190) (if shape == 4 then ⟨0.42, 0.43, 0.45⟩ else ⟨0.86, 0.84, 0.78⟩)
  | .tail p yaw shape secs _ =>
    spawnDriver shape p yaw 7 100 ⟨0.55, 0.16, 0.14⟩
    modify fun s => { s with jobT := secs }
  | .fare p _ =>
    let id ← freshId
    modify fun s => { s with peds := s.peds.push { Person.make (id * 3).toUInt32 id p (yawOf (s.me.p - p)) with role := 3, act := .idle, hp := 1e6 } }
  | .say w t => line w t
  | .talk w p ls => openScene w (p.getD j.at') ls
  | _ => pure ()

def clean : G Unit := modify fun s =>
  { s with job := 0, step := 0, jobT := 0, target := none, route := #[], scene := false, npc := none, count := 0, peds := s.peds.filter fun p => p.role < 2,
           cars := s.cars.map fun c => if c.role == 4 || c.id == s.jobCar && c.role == 7 then { c with role := 0 } else if c.id == s.jobCar && c.role == 5 then { c with role := 1 } else c, jobCar := 0 }

def fail (why : String) : G Unit := do
  sound 9 0.8
  clean
  modify fun s => { s with lines := #[], retryT := 45, banner := { big := "SORRY", small := why, t := 4, good := false } }

def begin' (k : Nat) : G Unit := do
  sound 3 0.7
  modify fun s => { s with job := k + 1, step := 0, retryT := 0, rob := 0, peds := s.peds.filter (·.role != 2), lines := #[], banner := {} }
  enter

/-- go back to the last checkpoint with the same kind of vehicle -/
def retry : G Unit := do
  let s ← get
  sound 3 0.7
  clean
  let y ← floorY s.cp.x s.cp.z (s.cp.y + 2.0)
  modify fun s => { s with job := s.cpJob, step := s.cpStep, retryT := 0, lines := #[], banner := {}, heat := 0, seen := 0, chop := none, fade := 1, inCar := 0, armour := fmax s.armour 50,
                           cars := s.cars.filter fun c => c.role != 3 && c.b.p.distF s.cp > 9.0, peds := s.peds.filter fun p => p.role != 1,
                           ammo := #[0, max s.ammo[1]! 40, max s.ammo[2]! 90, max s.ammo[3]! 12, max s.ammo[4]! 2, 0, max s.ammo[6]! 64, max s.ammo[7]! 5], mag := Fight.magSize, reload := 0, nades := max s.nades 2,
                           me := { s.me with p := ⟨s.cp.x, y, s.cp.z⟩, v := V3.zero, yaw := s.cpYaw, act := .idle, hp := 100 }, cyaw := s.cpYaw }
  if s.cpCar < 9 then
    let id ← Crowd.spawnCar s.cpCar ⟨s.cp.x, y, s.cp.z⟩ s.cpYaw 2
    modify fun s => { s with inCar := id, jobCar := id, me := { s.me with act := .sit } }
  enter

def doneBit (s : World) (k : Nat) : Bool := s.done.toUInt32 &&& ((1 : UInt32) <<< k.toUInt32) != 0
/-- the story goes one job at a time, and finished jobs can be played again -/
def unlocked (s : World) (k : Nat) : Bool := (List.range k).all (doneBit s)
/-- the job that the story waits for -/
def nextJob (s : World) : Option Nat := (List.range list.size).find? fun k => !doneBit s k

def next : G Unit := do
  let s ← get
  let some j := list[s.job - 1]? | return
  -- the name of the job appears when its first scene is over
  if s.step == 0 then modify fun s => { s with banner := { big := j.name, small := acts[j.act]!, t := 3.5 } }
  if s.step + 1 < j.steps.size then
    modify fun s => { s with step := s.step + 1 }
    if s.step > 0 then sound 3 0.5
    enter
  else
    let bit := (1 : UInt32) <<< (s.job - 1).toUInt32
    let first := s.done.toUInt32 &&& bit == 0
    let pay := if first then j.pay else j.pay / 4
    let last := s.job == list.size
    sound 4 0.9
    clean
    modify fun s => { s with cash := s.cash + pay, cashShow := 5, done := (s.done.toUInt32 ||| bit).toNat, saveT := 0,
                             banner := if last then { big := "THE END", small := "Every certificate in San Leandreas is checked again. The city is yours.", t := 9 } else { big := "Q.E.D.", small := s!"{j.name} proved, +${pay}", t := 5 } }

/-- the job that the menu can skip: the one that runs, or else the next one of the story -/
def toSkip (s : World) : Option Nat := if s.job != 0 then some (s.job - 1) else nextJob s

/-- count a job as done without playing it and without pay -/
def skip : G Unit := do
  let s ← get
  let some k := toSkip s | return
  let some j := list[k]? | return
  sound 4 0.6
  if s.job != 0 then clean
  modify fun s => { s with done := (s.done.toUInt32 ||| ((1 : UInt32) <<< k.toUInt32)).toNat, saveT := 0, lines := #[], retryT := 0, heat := 0, seen := 0,
                           banner := { big := "SKIPPED", small := s!"{j.name} counts as done, without pay", t := 4, good := true } }

/-- where the current step wants the player to be -/
def goal (s : World) : Option (V3 × Float) :=
  let car := fun (p : V3) => ((s.carIdx s.jobCar).map fun i => s.cars[i]!.b.p).getD p
  match current s with
  | some (_, .go p r _ _ _) => some (p, r)
  | some (_, .take p _ _ _) => if s.inCar == s.jobCar then none else some (car p, 2.0)
  | some (_, .race ps _ _ _) => (ps[s.sub]?).map (·, 11.0)
  | some (_, .rings ps _ _) => (ps[s.sub]?).map (·, 13.0)
  | some (_, .clear ps _) => ((s.peds.find? fun p => p.role == 2 && p.hp > 0.0).map (·.p)).or ps[0]? |>.map (·, 3.0)
  | some (_, .wreck p _ _ _) | some (_, .tail p _ _ _ _) => some (car p, 3.0)
  | some (_, .fare p _) => some (p, 7.0)
  | some (_, .jump ..) => (s.ramps.foldl (init := (none : Option V3)) fun b (r : V3 × Float × UInt32) => match b with
      | none => some r.1
      | some q => if r.1.distF s.me.p < q.distF s.me.p then some r.1 else some q).map (·, 4.0)
  | none => if s.job == 0 && s.started then (nextJob s).map fun k => (list[k]!.at', 1.6) else none
  | _ => none

/-- the task in one sentence -/
def label (s : World) : String :=
  match current s with
  | some (_, .go _ _ t _ _) | some (_, .take _ _ _ t) | some (_, .lose t) | some (_, .wreck _ _ _ t) | some (_, .fare _ t) | some (_, .tail _ _ _ _ t) => t
  | some (_, .jump _ t) => t
  | some (_, .race ps _ t _) => s!"{t}: gate {min (s.sub + 1) ps.size} of {ps.size}, place {s.place}"
  | some (_, .rings ps t _) => s!"{t}: {s.sub} of {ps.size}"
  | some (_, .clear ps t) => s!"{t}: {(s.peds.filter fun p => p.role == 2 && p.hp > 0.0).size} of {ps.size} left"
  | _ => ""

/-- which key or trick helps at this moment -/
def coach (s : World) : String :=
  let car := s.inCar != 0
  let dist := (goal s).elim 0.0 fun g => g.1.distF s.me.p
  match current s with
  | some (_, .go _ r _ _ need) =>
    if need && !car then "Get in any car: stand next to it and press F"
    else if dist < r + 14.0 && s.me.v.len > 10.0 then "Slow down and stop in the gold ring"
    else if car then "Follow the gold arrows on the road" else "Walk to the gold diamond, or take a car with F"
  | some (_, .take ..) => if car then "Press F to get out, then take the marked one" else if dist < 6.0 then "Press F to get in" else "Go to the gold diamond"
  | some (_, .lose _) => if s.spot then "They see you. Turn corners until buildings hide you" else s!"Hidden. Stay out of sight for {s.seen.ceil.toUInt32} more seconds"
  | some (_, .race ..) => if s.count > 0.0 then "Wait for the start" else "Drive through the gold gates. SHIFT is turbo, SPACE is the handbrake"
  | some (_, .rings ..) => "SPACE climbs, SHIFT sinks, W tips forward, A and D turn"
  | some (_, .clear ..) => if dist > 70.0 then "Follow the gold arrows to the gang" else if s.gun == 0 || s.gun == 5 then "Press 3 for the rifle, and hold the right mouse button to aim" else "Red points on the radar are the gang. Fight from behind cover"
  | some (_, .wreck ..) => if !car && dist > 40.0 then "Take a car with F and catch up" else "Ram it, or press 3 and shoot. Shots at the wheels slow it down"
  | some (_, .tail ..) =>
    if s.sub == 0 then (if car then "Drive up to the gold diamond. He waits until you are behind him" else "Get in any car: stand next to it and press F")
    else if dist < 14.0 then "Too close! Drop back" else if dist > 100.0 then "Too far! Catch up" else "Good distance. Keep it between 15 and 100 metres"
  | some (_, .jump ..) => if car then s!"Hit the ramp at full speed with SHIFT. Best try: {s.lastJump.toUInt32} m" else "Get back in the car with F"
  | some (_, .fare ..) => if car then "Stop next to the gold diamond" else "Get back in the taxi with F"
  | _ => ""

/-- somebody who waits for the player: the giver of the next job, or the partner of the next scene -/
def waiting (s : World) : Option (Nat × V3) :=
  if s.job == 0 then (nextJob s).map fun k => (list[k]!.who, list[k]!.at') else
  match list[s.job - 1]? with
  | none => none
  | some j => match j.steps[s.step + 1]? with
    | some (.talk w (some p) _) => some (w, p)
    | _ => none

/-! ## Gems, shops, places -/

/-- thirty gems: most of them stand on corners, a few on special spots -/
def gems : Array V3 := (Array.range 30).map fun k =>
  match k with
  | 0 => ⟨110, 3.9, 846⟩ | 1 => ⟨110, 3.9, 700⟩ | 2 => ⟨92, 147, -1080⟩ | 3 => ⟨-150, 105, -962⟩ | 4 => ⟨300, 109, -850⟩ | 5 => ⟨50, 4, 262⟩
  | 6 => ⟨-745, 4.2, 660⟩ | 7 => ⟨815, 4, 640⟩ | 8 => ⟨-250, 70, -800⟩ | 9 => ⟨540, 9, -500⟩
  | _ => let i := (rndI k.toUInt32 21 13).toNat; let j := (rndI k.toUInt32 22 9).toNat
         ⟨xs[i]! + 9.0, 3.95, zs[j]! + 20.0 + 70.0 * rnd k.toUInt32 23⟩

/-- 0 paint shop, 1 weapon shop -/
def shops : Array (Nat × V3) := #[(0, X 6 4 (-5) 45), (0, X 11 5 (-5) 45), (0, X 3 7 (-5) 45), (1, X 8 2 9.5 45), (1, X 4 6 9.5 45), (1, X 11 7 9.5 45)]

def places : Array (String × V3) := #[("DOWNTOWN", X 8 4 9 30), ("QUOTIENT PARK", X 7 5 10 40), ("PORT DECIDABLE", X 12 4 10 40), ("INDUCTION GARDENS", X 2 6 10 40), ("COERCION BEACH", ⟨-60, 3.2, 640⟩),
  ("PIER LIGHTHOUSE", ⟨110, 3.2, 846⟩), ("TELESCOPE", ⟨92, 146.2, -1072⟩), ("WIND FARM", ⟨-150, 104.5, -962⟩)]
def weathers : Array (String × Float × Float) := #[("CLEAR", 0.18, 0), ("CLOUDY", 0.55, 0), ("OVERCAST", 0.85, 0), ("STORM", 1.0, 1)]
/-- things to place: name, kind of object and size -/
def objects : Array (String × UInt32 × Float) := #[("RAMP", 11, 1), ("BARREL", 10, 1), ("CRATE", 9, 1), ("BIG CRATE", 9, 2.2), ("CONE", 8, 1), ("PARASOL", 13, 1), ("CRATE WALL", 100, 1), ("BARREL PYRAMID", 101, 1), ("GIANT GEM", 15, 4)]

def addRamp (p : V3) (yaw : Float) : G Unit := do
  let f := dirY yaw
  let r ← newDeck (p - (3.5 : Float) • f + ⟨0, 0.02, 0⟩) (p + (3.5 : Float) • f + ⟨0, 2, 0⟩) 2.0
  modify fun s => { s with ramps := s.ramps.push (p, yaw, r) }

def place (k : Nat) : G Unit := do
  let s ← get
  let f := dirY s.cyaw
  let r := f.cross V3.up
  let at_ := s.me.p + (if k == 0 then 14.0 else 7.0 : Float) • f
  let y ← floorY at_.x at_.z (at_.y + 3.0)
  let p : V3 := ⟨at_.x, y, at_.z⟩
  let (_, kind, sc) := objects[k]!
  let white : V3 := ⟨1, 1, 1⟩
  let up := fun (h : Float) => (⟨0, h, 0⟩ : V3)
  if kind == 11 then addRamp p s.cyaw
  else if kind == 100 then
    for i in [0:5] do for j in [0:4] do
      Fight.addJunk 9 (p + ((i.toFloat - 2.0) * 1.02) • r + up (0.5 + j.toFloat * 1.0)) s.cyaw 1 V3.zero V3.zero white true
  else if kind == 101 then
    for j in [0:4] do for i in [0:4 - j] do
      Fight.addJunk 10 (p + ((i.toFloat - 1.5 + 0.5 * j.toFloat) * 0.68) • r + up (0.46 + j.toFloat * 0.91)) s.cyaw 1 V3.zero V3.zero white true
  else
    Fight.addJunk kind (p + (if kind == 9 || kind == 10 then up (0.55 * sc) else if kind == 15 then up 2.4 else V3.zero)) s.cyaw sc V3.zero V3.zero (if kind == 15 then ⟨0.3, 1.0, 0.8⟩ else white) true
  sound 11 0.6

def clearThings : G Unit := do
  for (_, _, r) in (← get).ramps do if r != 0 then Mem.storeF32 (r + 24) (-1.0)
  modify fun s => { s with ramps := #[], junk := #[], gone := s.gone.map fun _ => 0.0 }

/-- kiosks with a till: the clerk stands at these places -/
def tills : Array V3 := City.kiosks

/-- a hold-up: stay close to the clerk while the bag fills -/
def holdUp (dt : Float) (act : Bool) : G String := do
  let s ← get
  let me := s.me.p
  if s.rob != 0 then
    let k := s.rob - 1
    let p := tills[k]!
    let t := s.robT + dt
    let coins := (t * 2.5).floor != (s.robT * 2.5).floor
    set { s with robT := t }
    if coins then
      let n ← randN 26
      modify fun s => { s with cash := s.cash + 14 + n, cashShow := 2.0 }
      sound 3 0.25
    -- the silent alarm
    if s.robT < 2.5 && t ≥ 2.5 then
      Fight.crime 1.0 2.0 true
      modify fun s => { s with heat := fmax s.heat (if s.noHeat then 0.0 else 2.0) }
      say "The clerk pressed the alarm. The police are coming." 4
    if p.distF me > 6.0 || t > 10.0 || s.inCar != 0 then
      modify fun s => { s with rob := 0, robGone := s.robGone.set! k (s.time + 300.0) }
      if t > 10.0 then say "The till is empty. Run!" 3
    return s!"FILLING THE BAG   {(fmin 100.0 (t * 10.0)).toUInt32}%"
  if s.inCar != 0 then return ""
  for h : k in [0:tills.size] do
    if tills[k].dist me < 4.2 then
      if s.robGone.getD k 0.0 > s.time then return "The till is still empty"
      if s.gun == 0 || s.gun == 5 then return "Take a gun in your hand to rob this kiosk"
      if act then
        modify fun s => { s with rob := k + 1, robT := 0.0 }
        sound 7 0.4
      return "E   HOLD UP THE KIOSK"
  return ""

/-- drive or walk into a shop, find gems, start jobs -/
def world (dt : Float) (act : Bool) : G String := do
  let s ← get
  let me := s.me.p
  let mut hint := ""
  if s.over > 0.0 then return ""
  for h : k in [0:gems.size] do
    let g := gems[k]
    let bit := (1 : UInt32) <<< k.toUInt32
    if s.gems.toUInt32 &&& bit == 0 && g.distF me < 2.6 && (g.y - me.y).abs < 4.0 then
      let all := s.gems.toUInt32 ||| bit
      let n := (List.range 30).foldl (init := 0) fun n i => if all &&& ((1 : UInt32) <<< i.toUInt32) != 0 then n + 1 else n
      sound 4 0.7
      modify fun s => { s with gems := all.toNat, cash := s.cash + 100, cashShow := 4, saveT := 0, note := if n == 30 then "All 30 gems found. The sandbox menu now has free ammo for ever." else s!"Gem {n} of 30, +$100", noteT := 4 }
      if n == 30 then modify fun s => { s with cash := s.cash + 20000, freeAmmo := true }
  if s.scene then return ""
  if s.job == 0 && s.retryT > 0.0 then
    modify fun s => { s with retryT := s.retryT - dt }
    hint := "E   TRY AGAIN FROM THE LAST CHECKPOINT"
    if act then retry; return ""
  if s.job == 0 then
    for h : k in [0:list.size] do
      let j := list[k]
      if unlocked s k && j.at'.distF me < 4.5 then
        if s.heat ≥ 1.0 then hint := "LOSE THE POLICE FIRST" else
        hint := if doneBit s k then s!"E   PLAY AGAIN: {j.name}" else s!"E   TALK TO {people[j.who]!.name}: {j.brief}"
        if act then begin' k; return ""
  for (kind, p) in shops do
    if p.distF me < 4.5 then
      if kind == 0 && s.inCar != 0 then
        hint := "E   RESPRAY AND REPAIR   $200"
        if act then
          if s.cash < 200 then sound 9 0.4 else
          let col := Crowd.paints[(← randN Crowd.paints.size)]!
          sound 5 0.8
          modify fun s => { s with cash := s.cash - 200, cashShow := 4, heat := 0, seen := 0, cars := s.cars.map fun c => if c.id == s.inCar then { c with hp := 100, fire := 0, flats := 0, turbo := 1, col } else c }
          say "Good as new. The police lost your trail."
      if kind == 1 && s.inCar == 0 then
        hint := "E   AMMO, GRENADES AND ARMOUR   $150"
        if act then
          if s.cash < 150 then sound 9 0.4 else
          sound 3 0.8
          modify fun s => { s with cash := s.cash - 150, cashShow := 4, armour := 100, ammo := #[0, s.ammo[1]! + 60, s.ammo[2]! + 180, s.ammo[3]! + 24, s.ammo[4]! + 4, 0, s.ammo[6]! + 160, s.ammo[7]! + 15], mag := Fight.magSize, nades := 5 }
  if hint == "" && s.job == 0 then hint ← holdUp dt act
  if hint == "" && s.inCar == 0 then
    if s.cars.any fun c => !c.dead && c.b.p.dist me < 4.0 then hint := "F   GET IN"
  return hint

/-- advance the running job -/
def tick (dt : Float) : G Unit := do
  let s ← get
  let some (_, st) := current s | return
  if s.over > 0.0 then
    clean
    modify fun s => { s with retryT := 45, lines := #[] }
    return
  let me := s.me.p
  if s.count > 0.0 then modify fun s => { s with count := fmax 0.0 (s.count - dt) }
  if let .talk .. := st then
    if s.lines.isEmpty then
      modify fun s => { s with scene := false, npc := none }
      next
    return
  -- the bookkeeper waits until the player is behind him
  let waits := match st with | .tail .. => s.sub == 0 | _ => false
  if s.jobT > 0.0 && !waits then
    let t := s.jobT - dt
    modify fun s => { s with jobT := fmax t 0.0 }
    if t ≤ 0.0 then
      if let .tail .. := st then next else fail "Out of time"
      return
  let lost := s.jobCar != 0 && (match s.carIdx s.jobCar with | some i => s.cars[i]!.dead | none => true)
  match st with
  | .go p r _ _ needCar => if p.distF me < r && (!needCar || s.inCar != 0) && s.me.v.len < 12.0 then next
  | .take .. => if lost then fail "The vehicle is gone" else if s.inCar == s.jobCar then next
  | .heat .. | .say .. => next
  | .talk .. => pure ()
  | .tail .. =>
    if lost then fail "The bookkeeper will not lead anybody anywhere now" else
    let d := (goal s).elim 0.0 fun g => g.1.distF me
    if s.sub == 0 then
      if s.inCar != 0 && d < 50.0 then
        modify fun s => { s with sub := 1 }
        line 3 "There he goes. Stay behind him."
      return
    -- waiting behind him at a red light is not suspicious
    let moves := (s.carIdx s.jobCar).elim false fun i => s.cars[i]!.b.v.len > 4.0
    let k := if d < 6.5 || d < 14.0 && moves then 0.25 else if d > 100.0 then 0.12 else -0.12
    let u := sat (s.susp + k * dt)
    modify fun s => { s with susp := u }
    if u ≥ 1.0 then fail (if d < 40.0 then "He noticed you" else "You lost him")
  | .lose _ => if s.heat < 1.0 then next
  | .race ps _ _ _ =>
    let g := ps[min s.sub (ps.size - 1)]!
    let sub := if g.distF me < 14.0 then s.sub + 1 else s.sub
    if sub != s.sub then sound 3 0.4
    let score := fun (cp : Nat) (p : V3) => cp.toFloat * 1000.0 - p.distF ps[min cp (ps.size - 1)]!
    let mine := score sub me
    let place := s.cars.foldl (init := 1) fun n c => if c.role == 4 && score c.cp c.b.p > mine then n + 1 else n
    modify fun s => { s with sub, place }
    if sub ≥ ps.size then
      if place == 1 then
        modify fun s => { s with cars := s.cars.map fun c => if c.role == 4 then { c with role := 0 } else c }
        next
      else fail s!"You finished in place {place}"
  | .rings ps _ _ =>
    if s.inCar != 0 && (ps[s.sub]?.elim false fun g => g.dist me < 14.0) then
      sound 3 0.6
      modify fun s => { s with sub := s.sub + 1 }
      if s.sub + 1 ≥ ps.size then next
    else if lost then fail "The Copterm is gone"
  | .clear .. => if !(s.peds.any fun p => p.role == 2 && p.hp > 0.0) then next
  | .wreck .. =>
    if lost then next
    else match s.carIdx s.jobCar with
      | some i =>
        -- the driver can only escape after the player has caught up once
        let d := s.cars[i]!.b.p.distF me
        if s.sub == 0 then
          if d < 150.0 then modify fun s => { s with sub := 1 }
        else if d > 460.0 then fail "The driver got away"
      | none => pure ()
  | .jump len _ => if s.lastJump ≥ len then next
  | .fare p _ =>
    if s.inCar != 0 && p.distF me < 9.0 && s.me.v.len < 1.5 then
      sound 5 0.7
      modify fun s => { s with peds := s.peds.filter (·.role != 3) }
      next

/-- the player went down or was arrested -/
def respawn (dt : Float) : G Unit := do
  let s ← get
  if s.over ≤ 0.0 then
    if s.me.hp ≤ 0.0 then
      sound 9 0.9
      set { s with over := 0.01, busted := false, me := { s.me with act := if s.inCar != 0 then .sit else .down, t := 0 } }
    return
  if s.over < 0.05 then
    modify fun s => { s with slow := 0.35, banner := if s.busted then { big := "TIMEOUT", small := "Arrested: maximum number of heartbeats has been reached", t := 4, good := false } else { big := "SORRY", small := "This declaration uses 'sorry'", t := 4, good := false } }
  set { ← get with over := s.over + dt }
  if s.over > 3.4 then
    let p := if s.busted then X 6 2 9.5 40 else X 8 6 9.5 40
    let fee := min s.cash (s.cash / 10 + 50)
    modify fun s => { s with over := 0, slow := 1, heat := 0, seen := 0, grab := 0, inCar := 0, cash := s.cash - fee, cashShow := 5, fade := 1, hurt := 0, chop := none, rockets := #[],
                             cars := (s.cars.map fun c => if c.role == 2 then { c with role := 0 } else c).filter (·.role != 3), peds := s.peds.filter fun p => p.role != 1,
                             me := { Person.hero with p, yaw := 0 }, cyaw := 0, cpitch := -0.1, idle := 0, spikes := #[], spot := false, tipId := 0, rob := 0, mag := Fight.magSize, reload := 0 }

/-- target line on the radar, once per second -/
def guide : G Unit := do
  let s ← get
  let g := goal s
  let t := g.map (·.1)
  if s.tick % 45 == 0 then
    let fly := match s.carIdx s.inCar with | some i => s.cars[i]!.shape == 8 | none => false
    let r := match t with
      | some t => if fly || t.distF s.me.p < 60.0 then #[] else path s.me.p t
      | none => #[]
    modify fun s => { s with target := t, route := r }
  else modify fun s => { s with target := t }

/-! ## Drawing -/

/-- a ring of light on the ground with a tall faint beam -/
def beacon (st : R.Stage) (eye p : V3) (r : Float) (c : V3) (time : Float) : BaseIO Unit := do
  if (p - eye).len > 420.0 then return
  let n := 22
  for i in [0:n] do
    let a := i.toFloat / n.toFloat * 2.0 * pi + time * 0.6
    let b := a + 2.0 * pi / n.toFloat * 1.02
    let q := p + ⟨r * a.cos, 0.16, r * a.sin⟩; let q2 := p + ⟨r * b.cos, 0.16, r * b.sin⟩
    R.rib st q q2 ⟨0, 0.065, 0⟩ (1.8 • c) 0.72
  let side := ((p - eye).cross V3.up).norm
  R.rib st p (p + ⟨0, 26, 0⟩) ((0.35 : Float) • side) (1.5 • c) (0.16 * sat (((p - eye).len - 17.0) * 0.045))

def draw : G Unit := do
  let s ← get
  let st := s.l.stage
  let eye := s.ceye
  let t := s.time
  for h : k in [0:gems.size] do
    let g := gems[k]
    if s.gems.toUInt32 &&& ((1 : UInt32) <<< k.toUInt32) == 0 && g.dist eye < 220.0 then
      let c := (t * 1.6).cos; let n := (t * 1.6).sin
      let y := 0.12 * (t * 2.0 + k.toFloat).sin
      R.add st 15 ⟨c, 0, -n⟩ ⟨0, 1, 0⟩ ⟨n, 0, c⟩ (g + ⟨0, y, 0⟩) V3.zero 0.25 1.0 0.75 0 0 0 1 0
      R.lamp st g 6 ⟨0.6, 4, 2.8⟩ V3.zero (-1)
  for (p, yaw, _) in s.ramps do
    let c := yaw.cos; let n := yaw.sin
    R.add st 11 ⟨c, 0, -n⟩ ⟨0, 1, 0⟩ ⟨n, 0, c⟩ p V3.zero 1 1 1 0 0 0 0 0
  if s.job == 0 then
    for h : k in [0:list.size] do
      if unlocked s k then beacon st eye list[k].at' (if doneBit s k then 1.0 else 1.6) (if doneBit s k then ⟨0.20, 0.5, 0.3⟩ else ⟨1, 0.72, 0.2⟩) t
  for (kind, p) in shops do beacon st eye p 1.8 (if kind == 0 then ⟨0.3, 0.6, 1⟩ else ⟨1, 0.3, 0.25⟩) t
  -- clerks, and things to pick up
  if s.job == 0 then
    for h : k in [0:tills.size] do
      let p := tills[k]
      if p.dist eye < 110.0 then
        let y ← floorY p.x p.z (p.y + 2.0)
        let q := Person.make (k * 13 + 5).toUInt32 (300 + k) ⟨p.x, y, p.z⟩ 0
        let yaw := if s.me.p.distF p < 12.0 then yawOf (s.me.p - p) else -pi * 0.5
        Person.draw st { q with yaw, act := if s.rob == k + 1 then .hands else .idle } (Quat.yaw yaw) 0 t
        if s.robGone.getD k 0.0 < s.time then beacon st eye ⟨p.x - 2.4, y, p.z⟩ 0.7 ⟨0.25, 0.9, 0.35⟩ t
  for d in s.drops do
    if d.p.dist eye < 70.0 then
      let c := (t * 2.4).cos; let n := (t * 2.4).sin
      let p := d.p + ⟨0, 0.35 + 0.06 * (t * 3.0).sin, 0⟩
      let k : Float := if d.kind == 0 then 0.24 else 1.15
      let x : V3 := ⟨k * c, 0, -k * n⟩; let z : V3 := ⟨k * n, 0, k * c⟩
      if d.kind == 0 then R.add st 14 x ⟨0, 0.05, 0⟩ ((0.5 : Float) • z) p V3.zero 0.16 0.55 0.22 0 0 0 0 0
      else R.add st (if d.kind == 1 then Props.pistol else if d.kind == 4 then Props.tube else Props.rifle).toUInt32 x ⟨0, k, 0⟩ z p V3.zero 1 1 1 0 0 0 1 0
      R.puff st p 0.45 (if d.kind == 0 then ⟨0.2, 1.1, 0.35⟩ else ⟨0.3, 0.7, 1.5⟩) 0.45 0 1 0.4 0
  -- the witness on the phone
  if s.tipId != 0 then
    if let some w := s.peds.find? (·.id == s.tipId) then
      R.puff st (w.p + ⟨0, 2.15, 0⟩) (0.17 + 0.04 * (t * 9.0).sin) ⟨0.5, 1.2, 2.4⟩ 1.8 0 1 0.2 0
  -- people of the story
  let who := match s.npc with
    | some (w, p, yaw) => some (w, p, yaw, (match s.lines[0]? with | some (q, _) => q == w | none => false))
    | none => (waiting s).map fun (w, p) => (w, p, yawOf (s.me.p - p), false)
  if let some (w, p, yaw, talks) := who then
    if p.dist eye < 120.0 then
      let y ← floorY p.x p.z (p.y + 2.5)
      Person.draw st (← Person.performance { people[w]!.ped with p := ⟨p.x, y, p.z⟩, yaw, act := .idle } s talks) (Quat.yaw yaw) 0 t
  -- arrows along the way for drivers
  if s.route.size > 1 && s.inCar != 0 && !s.scene then
    let mut left := 9.0 - fractF (t * 0.55) * 9.0
    let mut n := 0
    for i in [1:s.route.size] do
      let a := s.route[i - 1]!; let b := s.route[i]!
      let l := a.distF b
      let d := (b - a).flat.norm
      let r := d.cross V3.up
      while left < l && n < 11 do
        let q := a + left • d + (if i == 1 then 0.0 else 1.9 : Float) • r
        let far := q.distF s.me.p
        if far > 9.0 then
          let y ← groundY q.x q.z (s.me.p.y + 3.0)
          let q : V3 := ⟨q.x, y + 0.13, q.z⟩
          let al := 0.75 * sat ((105.0 - far) * 0.02)
          for u in [1.0, -1.0] do
            R.rib st (q + (0.75 : Float) • d) (q + (u * 0.95) • r - (0.35 : Float) • d) ((0.24 : Float) • d) ⟨2.4, 1.5, 0.3⟩ al
        left := left + 9.0
        n := n + 1
      left := left - l
      if n ≥ 11 then break
  match current s with
  | some (_, .rings ps _ _) =>
    for k in [s.sub:min ps.size (s.sub + 3)] do
      let p := ps[k]!
      let f := (ps[min (k + 1) (ps.size - 1)]! - ps[k - 1]!).norm
      let r := (f.cross V3.up).norm; let u := r.cross f
      let c : V3 := if k == s.sub then ⟨2.6, 1.6, 0.3⟩ else ⟨0.5, 0.6, 0.9⟩
      for i in [0:28] do
        let a := i.toFloat / 28.0 * 2.0 * pi; let b := (i.toFloat + 1.0) / 28.0 * 2.0 * pi
        let e := fun (a l : Float) => (l * a.cos) • r + (l * a.sin) • u
        R.rib st (p + e a 11.0) (p + e b 11.0) (e ((a + b) * 0.5) 0.6) c 0.8
  | some (_, .race ps _ _ _) =>
    if let some p := ps[s.sub]? then beacon st eye (p + ⟨0, -0.1, 0⟩) 7.0 ⟨1, 0.7, 0.15⟩ t
  | some (_, .take ..) | some (_, .wreck ..) | some (_, .tail ..) =>
    if let some (p, _) := goal s then
      R.puff st (p + ⟨0, 2.6 + 0.2 * (t * 4.0).sin, 0⟩) 0.35 ⟨1, 0.7, 0.15⟩ 1.5 0 1 0.2 0
  | some (_, .clear ..) =>
    for p in s.peds do if p.role == 2 && p.hp > 0.0 then R.puff st (p.p + ⟨0, 2.2, 0⟩) 0.16 ⟨1, 0.15, 0.1⟩ 1.6 0 1 0.2 0
  | some (_, .jump ..) | none => pure ()
  | _ => if let some (p, r) := goal s then beacon st eye p (r * 0.6) ⟨1, 0.72, 0.2⟩ t

/-- the camera of a scene: a wide picture first, then over the shoulder of the listener -/
def film : G Unit := do
  let s ← get
  let some (_, npc, _) := s.npc | return
  if !s.scene then return
  let speaker := match s.lines[0]? with | some (w, _) => w | none => 0
  let a := s.me.p; let b := npc
  let side := (b - a).flat.norm.cross V3.up
  -- the camera stands on the side with more room
  let mid := (0.5 : Float) • (a + b) + (⟨0, 1.4, 0⟩ : V3)
  let room ← Map.rayBoxes mid side 4.0
  let other ← Map.rayBoxes mid (-side) 4.0
  let side := if room < 3.6 && other > room then -side else side
  let first := match current s with | some (_, .talk _ _ ls) => s.lines.size == ls.size | _ => false
  let push := 0.03 * fmin s.lineT 6.0
  let up1 := fun (p : V3) (h : Float) => p + (⟨0, h, 0⟩ : V3)
  let (eye, look, fov) :=
    if first then ((0.5 : Float) • (a + b) + (3.3 - push : Float) • side + ⟨0, 1.55, 0⟩, up1 ((0.5 : Float) • (a + b)) 1.25, 0.80)
    else
      let (sp, li) := if speaker == 0 then (a, b) else (b, a)
      let d := (sp - li).flat.norm
      (up1 li 1.645 - (0.50 - push : Float) • d + (0.76 : Float) • side, up1 sp 1.576 + (0.064 : Float) • side, 0.371)
  -- keep walls out of the picture
  let e := eye - look
  let t ← Map.rayBoxes look e.norm (e.len + 0.2)
  let eye := look + (fmin e.len (fmax 0.5 (t - 0.2))) • e.norm
  let back := (eye - look).norm
  let r := (V3.up.cross back).norm
  modify fun s => { s with ceye := eye, v := { s.v with eye, back, right := r, up := back.cross r, fov, focus := (eye - look).len, player := s.me.p } }
end Jobs

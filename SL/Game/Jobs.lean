import SL.Game.Player
/-!
# Jobs, gems, shops and the sandbox

A job is a list of steps, so a new job is only data. `tick` looks at the current step once per frame and moves on when it is done.
-/
open Map World

namespace Jobs

/-- crossing number (i, j) of the street grid, with an offset -/
def X (i j : Nat) (dx dz : Float) : V3 := ⟨xs[i]! + dx, 3.15, zs[j]! + dz⟩

def list : Array Job := #[
  { name := "FIRST LEMMA", brief := "Deliver a parcel across town", at' := X 7 5 12 30, pay := 400, steps := #[
      .say "Vera: every proof starts small. Take any car and bring this parcel to the docks.",
      .go (X 11 3 5 40) 7 "Drive to Port Decidable" 95 true,
      .say "Vera: good. Now the copy for the beach office.",
      .go (X 8 9 40 (-5)) 7 "Drive to Coercion Beach" 100 true] },
  { name := "MODUS PONENS GP", brief := "Win a street race", at' := X 9 5 5 (-30), pay := 1200, steps := #[
      .take (X 9 5 (-1.9) (-22)) pi 7 "Get in the Big Theorem",
      .race #[X 9 4 0 0, X 9 2 0 0, X 7 2 0 0, X 7 4 0 0, X 5 4 0 0, X 5 6 0 0, X 7 6 0 0, X 7 8 0 0, X 9 8 0 0, X 9 6 0 0, X 9 5 0 (-20)] 3 "Finish first" 0] },
  { name := "ESCAPE ANALYSIS", brief := "Steal a prototype and lose the police", at' := X 4 2 12 (-40), pay := 1500, steps := #[
      .say "Omar: the Infinita is parked at the towers. The owner will notice.",
      .take (X 8 3 5.2 45) 0 1 "Take the Infinita GT",
      .heat 3 "Omar: they noticed.",
      .lose "Lose the police",
      .go (X 2 6 (-5) 40) 7 "Bring the car to Induction Gardens" 0 true] },
  { name := "FARE SHARE", brief := "Drive a taxi for an evening", at' := X 6 3 12 40, pay := 700, steps := #[
      .take (X 6 3 (-5.2) 50) pi 6 "Get in the taxi",
      .fare (X 5 1 9.5 30) "Pick up the student",
      .go (X 1 4 5 (-40)) 7 "Student: my exam starts soon! To the Gardens." 75 true,
      .fare (X 2 6 9.5 40) "Pick up the surfer",
      .go (X 5 9 30 5) 7 "Surfer: the waves are up. Beach, please." 80 true,
      .fare (X 8 8 9.5 30) "Pick up the banker",
      .go (X 8 3 5 50) 7 "Banker: downtown, and quickly." 70 true] },
  { name := "COUNTEREXAMPLE", brief := "Stop a van full of forged proofs", at' := X 10 6 12 30, pay := 1400, steps := #[
      .say "Vera: a grey van claims that all numbers are equal. Refute it.",
      .wreck (X 11 6 1.9 40) pi 4 "Wreck the van",
      .heat 2 "Vera: that was loud. Get out of there.",
      .lose "Lose the police"] },
  { name := "LEAP OF FAITH", brief := "Jump farther than 28 metres", at' := X 7 9 40 (-12), pay := 800, steps := #[
      .take (X 7 9 60 (-5.2)) (pi * 0.5) 1 "Take the Infinita GT",
      .jump 28 "Find a ramp and fly 28 metres. Yellow ramps stand on the beach road."] },
  { name := "CASE BASH", brief := "Clear a gang out of the docks", at' := X 12 2 (-12) 40, pay := 1800, steps := #[
      .say "Omar: the Junk Theorems hold the yard. Go through them case by case.",
      .clear #[X 12 3 14 30, X 12 3 (-14) 45, X 12 3 11 70, X 12 4 (-12) 25, X 12 4 13 40, X 12 4 (-13) 65, X 12 4 12 85] "Clear the yard",
      .heat 2 "Omar: somebody called the police.",
      .lose "Lose the police"] },
  { name := "UPPER BOUND", brief := "Fly through the rings", at' := X 6 5 12 70, pay := 1600, steps := #[
      .take ⟨-34, 3.15, 246⟩ 0 8 "Get in the Copterm. SPACE climbs and SHIFT sinks.",
      .rings #[⟨-60, 50, 130⟩, ⟨-190, 95, 0⟩, ⟨-120, 125, -160⟩, ⟨-10, 135, -60⟩, ⟨110, 130, 60⟩, ⟨110, 80, 260⟩, ⟨50, 50, 520⟩, ⟨60, 40, 780⟩, ⟨330, 60, 720⟩, ⟨560, 80, 420⟩, ⟨690, 90, 60⟩, ⟨420, 120, -260⟩, ⟨250, 165, -640⟩, ⟨110, 185, -1040⟩] "Fly through the rings" 190] },
  { name := "THE BIG PROOF", brief := "Everything you have proved so far", at' := X 8 4 12 (-30), pay := 10000, steps := #[
      .say "Vera: the last lemma sits in a safe at the docks. The Junk Theorems have it.",
      .clear #[X 12 6 14 30, X 12 6 (-14) 45, X 12 6 11 70, X 12 7 (-12) 25, X 12 7 13 40, X 12 7 (-13) 65, X 12 7 12 85, X 12 7 (-12) 95, X 12 6 12 95] "Take the safe from the gang",
      .take (X 12 7 5.2 50) pi 1 "Take their car",
      .heat 4 "Vera: the whole city is after you!",
      .go ⟨50, 3.2, -436⟩ 12 "Reach the hill road" 0 true,
      .lose "Lose the police in the hills",
      .go ⟨90, 137.2, -1036⟩ 12 "Take the proof to the telescope" 0 true] }]

def current (s : World) : Option (Job × Step) := do
  if s.job == 0 then none else
  let j ← list[s.job - 1]?
  let st ← j.steps[s.step]?
  return (j, st)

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

/-- set a step up when it begins -/
def enter : G Unit := do
  let s ← get
  let some (_, st) := current s | return
  modify fun s => { s with sub := 0, jobT := 0, lastJump := 0, place := 1 }
  match st with
  | .go _ _ _ t _ => modify fun s => { s with jobT := t }
  | .take p yaw shape _ =>
    let id ← spawnAt shape p yaw 0
    modify fun s => { s with jobCar := id }
  | .heat n t =>
    modify fun s => { s with heat := if s.noHeat then 0.0 else fmax s.heat n, seen := 14 }
    say t 6
  | .race ps n _ t =>
    modify fun s => { s with jobT := t }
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
  | .wreck p yaw shape _ =>
    let id ← spawnAt shape p yaw 5
    let a := nearNode p
    let b := Crowd.nextNode a a 0.4 none
    modify fun s => { s with jobCar := id, cars := s.cars.map fun c => if c.id == id then { c with a := a, bn := b, c := Crowd.nextNode a b 0.6 none, hp := 160, col := ⟨0.42, 0.43, 0.45⟩ } else c }
  | .fare p _ =>
    let id ← freshId
    modify fun s => { s with peds := s.peds.push { Person.make (id * 3).toUInt32 id p (yawOf (s.me.p - p)) with role := 3, act := .idle, hp := 1e6 } }
  | .say t => say t 7
  | _ => pure ()

def clean : G Unit := modify fun s =>
  { s with job := 0, step := 0, jobT := 0, target := none, route := #[], peds := s.peds.filter fun p => p.role < 2,
           cars := s.cars.map fun c => if c.role == 4 then { c with role := 0 } else if c.id == s.jobCar && c.role == 5 then { c with role := 1 } else c, jobCar := 0 }

def fail (why : String) : G Unit := do
  sound 9 0.8
  clean
  modify fun s => { s with banner := { big := "SORRY", small := why, t := 4, good := false } }

def begin' (k : Nat) : G Unit := do
  sound 3 0.7
  modify fun s => { s with job := k + 1, step := 0, banner := { big := list[k]!.name, small := list[k]!.brief, t := 3 } }
  enter

def next : G Unit := do
  let s ← get
  let some j := list[s.job - 1]? | return
  if s.step + 1 < j.steps.size then
    set { s with step := s.step + 1 }
    sound 3 0.5
    enter
  else
    let bit := (1 : UInt32) <<< (s.job - 1).toUInt32
    let first := s.done.toUInt32 &&& bit == 0
    let pay := if first then j.pay else j.pay / 4
    sound 4 0.9
    clean
    modify fun s => { s with cash := s.cash + pay, cashShow := 5, done := (s.done.toUInt32 ||| bit).toNat, saveT := 0,
                             banner := { big := "Q.E.D.", small := s!"{j.name} proved, +${pay}", t := 5 } }

def doneBit (s : World) (k : Nat) : Bool := s.done.toUInt32 &&& ((1 : UInt32) <<< k.toUInt32) != 0
/-- the last job opens when the others are done -/
def unlocked (s : World) (k : Nat) : Bool := k + 1 < list.size || (List.range (list.size - 1)).all (doneBit s)

/-- where the current step wants the player to be -/
def goal (s : World) : Option (V3 × Float) :=
  match current s with
  | some (_, .go p r _ _ _) => some (p, r)
  | some (_, .take p _ _ _) => if s.inCar == s.jobCar then none else some (((s.carIdx s.jobCar).map fun i => s.cars[i]!.b.p).getD p, 2.0)
  | some (_, .race ps _ _ _) => (ps[s.sub]?).map (·, 11.0)
  | some (_, .rings ps _ _) => (ps[s.sub]?).map (·, 13.0)
  | some (_, .clear ps _) => ((s.peds.find? fun p => p.role == 2 && p.hp > 0.0).map (·.p)).or ps[0]? |>.map (·, 3.0)
  | some (_, .wreck p _ _ _) => some (((s.carIdx s.jobCar).map fun i => s.cars[i]!.b.p).getD p, 3.0)
  | some (_, .fare p _) => some (p, 7.0)
  | _ => none

def label (s : World) : String :=
  match current s with
  | some (_, .go _ _ t _ _) | some (_, .take _ _ _ t) | some (_, .lose t) | some (_, .wreck _ _ _ t) | some (_, .jump _ t) | some (_, .fare _ t) => t
  | some (_, .race ps _ t _) => s!"{t}: gate {min (s.sub + 1) ps.size} of {ps.size}, place {s.place}"
  | some (_, .rings ps t _) => s!"{t}: {s.sub} of {ps.size}"
  | some (_, .clear ps t) => s!"{t}: {(s.peds.filter fun p => p.role == 2 && p.hp > 0.0).size} of {ps.size} left"
  | _ => ""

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
  if s.job == 0 then
    for h : k in [0:list.size] do
      let j := list[k]
      if unlocked s k && j.at'.distF me < 4.0 then
        hint := s!"E   {j.name}: {j.brief}"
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
        hint := "E   AMMO AND ARMOUR   $150"
        if act then
          if s.cash < 150 then sound 9 0.4 else
          sound 3 0.8
          modify fun s => { s with cash := s.cash - 150, cashShow := 4, armour := 100, ammo := #[0, s.ammo[1]! + 60, s.ammo[2]! + 180, s.ammo[3]! + 24, s.ammo[4]! + 4, 0] }
  if hint == "" && s.inCar == 0 then
    if s.cars.any fun c => !c.dead && c.b.p.dist me < 4.0 then hint := "F   GET IN"
  let _ := dt
  return hint

/-- advance the running job -/
def tick (dt : Float) : G Unit := do
  let s ← get
  let some (_, st) := current s | return
  if s.over > 0.0 then
    clean
    return
  let me := s.me.p
  if s.jobT > 0.0 then
    let t := s.jobT - dt
    modify fun s => { s with jobT := fmax t 0.0 }
    if t ≤ 0.0 then fail "Out of time"; return
  let lost := s.jobCar != 0 && (match s.carIdx s.jobCar with | some i => s.cars[i]!.dead | none => true)
  match st with
  | .go p r _ _ needCar => if p.distF me < r && (!needCar || s.inCar != 0) && s.me.v.len < 12.0 then next
  | .take .. => if lost then fail "The vehicle is gone" else if s.inCar == s.jobCar then next
  | .heat .. | .say _ => next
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
      if place == 1 then next else fail s!"You finished in place {place}"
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
      | some i => if s.cars[i]!.b.p.distF me > 520.0 then fail "The van got away"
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
                             me := { Person.hero with p, yaw := 0 }, cyaw := 0, cpitch := -0.1, idle := 0 }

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
    R.rib st q q2 ⟨0, 0.12, 0⟩ (2.2 • c) 0.7
  let side := ((p - eye).cross V3.up).norm
  R.rib st p (p + ⟨0, 26, 0⟩) ((0.35 : Float) • side) (1.5 • c) (0.16 * sat (((p - eye).len - 5.0) * 0.05))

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
      if unlocked s k then beacon st eye list[k].at' 1.6 (if doneBit s k then ⟨0.35, 0.8, 0.5⟩ else ⟨1, 0.72, 0.2⟩) t
  for (kind, p) in shops do beacon st eye p 1.8 (if kind == 0 then ⟨0.3, 0.6, 1⟩ else ⟨1, 0.3, 0.25⟩) t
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
  | some (_, .take ..) | some (_, .wreck ..) =>
    if let some (p, _) := goal s then
      R.puff st (p + ⟨0, 2.6 + 0.2 * (t * 4.0).sin, 0⟩) 0.35 ⟨1, 0.7, 0.15⟩ 1.5 0 1 0.2 0
  | some (_, .clear ..) =>
    for p in s.peds do if p.role == 2 && p.hp > 0.0 then R.puff st (p.p + ⟨0, 2.2, 0⟩) 0.16 ⟨1, 0.15, 0.1⟩ 1.6 0 1 0.2 0
  | _ => if let some (p, r) := goal s then beacon st eye p (r * 0.6) ⟨1, 0.72, 0.2⟩ t
end Jobs

import SL.Game.Hud
/-! # Keys of the menus and saving -/
open World

namespace Menu
def step (n i : Nat) (d : Float) : Nat := if d > 0 then (i + 1) % n else if d < 0 then (i + n - 1) % n else i

/-- what a row of the sandbox does; `d` is -1 or 1 for the arrows and 0 for enter -/
def act (k : Nat) (d : Float) : G Unit := do
  let s ← get
  let turn := fun (o n : Nat) => modify fun s => { s with opt := s.opt.modify o fun i => step n i d }
  match k with
  | 0 => if d != 0 then turn 0 9 else
      let f := dirY s.cyaw
      let p := s.me.p + (7.5 : Float) • f
      let y ← Map.floorY p.x p.z (p.y + 3.0)
      let _ ← Crowd.spawnCar s.opt[0]! ⟨p.x, y, p.z⟩ (s.cyaw + pi * 0.5) 0
      sound 5 0.8
  | 1 => if d != 0 then turn 1 Jobs.objects.size else Jobs.place s.opt[1]!
  | 2 => if d != 0 then turn 2 Jobs.places.size else
      let (_, p) := Jobs.places[s.opt[2]!]!
      let y ← Map.floorY p.x p.z (p.y + 2.0)
      let p : V3 := ⟨p.x, y, p.z⟩
      match s.carIdx s.inCar with
      | some i => modify fun s => { s with airT := 0, fade := 0.8, me := { s.me with p }, cars := s.cars.modify i fun c => { c with b := { c.b with p := p + ⟨0, 1.6, 0⟩, v := V3.zero, w := V3.zero, q := Quat.yaw (yawOf c.b.fwd) } } }
      | none => modify fun s => { s with fade := 0.8, me := { s.me with p, v := V3.zero } }
  | 3 =>
      let i := step Jobs.weathers.size s.opt[3]! d
      let (_, cover, rain) := Jobs.weathers[i]!
      modify fun s => { s with opt := s.opt.set! 3 i, coverTo := cover, rainTo := rain, cover := cover, rain := rain }
  | 4 => modify fun s => { s with hour := let h := s.hour.floor + (if d < 0 then 23.0 else 1.0); if h ≥ 24.0 then h - 24.0 else h }
  | 5 => if d != 0 then
      let i := (Hud.gravNames.findIdx? fun g => (g.2 - s.grav).abs < 0.01).getD 2
      modify fun s => { s with grav := (Hud.gravNames[step 4 i d]!).2, junk := s.junk.map fun j => { j with rest := 0 } }
  | 6 => if d != 0 then
      let i := (Hud.slowNames.findIdx? fun g => (g.2 - s.slow).abs < 0.01).getD 2
      modify fun s => { s with slow := (Hud.slowNames[step 3 i d]!).2 }
  | 7 => modify fun s => { s with noHeat := !s.noHeat, heat := 0 }
  | 8 => modify fun s => { s with noHurt := !s.noHurt }
  | 9 => modify fun s => { s with freeAmmo := !s.freeAmmo }
  | 10 => modify fun s => { s with angry := !s.angry, cars := s.cars.map fun c => if c.role == 1 && !s.angry then { c with role := 5 } else if c.role == 5 && s.angry && s.job == 0 then { c with role := 1 } else c }
  | 11 => if d == 0 then
      sound 3 0.8
      modify fun s => { s with armour := 100, me := { s.me with hp := 100 }, cars := s.cars.map fun c => if c.id == s.inCar then { c with hp := 100, fire := 0, flats := 0, turbo := 1, b := if c.b.up.y < 0.4 then { c.b with q := Quat.yaw (yawOf c.b.fwd), p := c.b.p + ⟨0, 0.8, 0⟩, w := V3.zero } else c.b } else c }
  | 12 => if d == 0 then Jobs.clearThings
  | 13 => if d == 0 then modify fun s => { s with auto := !s.auto } else modify fun s => { s with auto := false, scale := clampF (s.scale + (if d > 0 then 0.1 else -0.1)) 0.3 1.0 }
  | 14 => if d != 0 then modify fun s => { s with volume := clampF (s.volume + (if d > 0 then 0.1 else -0.1)) 0.0 1.0, saveT := 0 }
  | 15 => if d == 0 && s.job != 0 then Jobs.fail "You gave up"
  | 16 => if d == 0 then Jobs.skip
  | _ => modify fun s => { s with capped := !s.capped, saveT := 0 }

/-- true while the world stands still -/
def keys (i : Input) : G Bool := do
  let s ← get
  if !s.started then
    if i.clicked != 0 || (← i.hit 13) || (← i.hit 32) || (i.pad && (← Input.fl i.ptr 15) > 0.5) then
      set { s with started := true, fade := 1, note := if s.done == 0 then "Vera is waiting. Follow the gold diamond. The orange car is yours: press F to get in." else "Follow the gold diamond to go on with the story.", noteT := 9 }
      sound 4 0.6
    return false
  let toggle := fun (n : Nat) => modify fun s => { s with menu := if s.menu == n then 0 else n }
  if ← i.hit 9 then toggle 1; sound 11 0.5
  if ← i.hit 77 then toggle 2; sound 11 0.5
  if (← i.hit 80) || (← i.hit 112) then toggle 3; sound 11 0.5
  if ← i.hit 27 then modify fun s => { s with menu := 0 }
  if (← i.hit 82) && s.inCar != 0 then
    let r := (s.radio + 1) % 4
    modify fun s => { s with radio := r, note := (#["Radio off", "SORRY FM: synthwave for night drives", "INDUCTION 101: slow beats", "BIG O BANG: fast and loud"][r]!), noteT := 3 }
  if (← get).menu == 1 then
    let n := (Hud.rows s).size
    if ← i.hit 38 then modify fun s => { s with sel := (s.sel + n - 1) % n }
    if ← i.hit 40 then modify fun s => { s with sel := (s.sel + 1) % n }
    let k := (← get).sel
    if ← i.hit 37 then act k (-1)
    if ← i.hit 39 then act k 1
    if ← i.hit 13 then act k 0
  return (← get).menu ≥ 2

def load : G Unit := do
  let num := fun (k : UInt32) (d : Float) => (do let x ← GL.load k; return if x ≥ 0.0 then x else d : BaseIO Float)
  let cap ← num 6 1
  let cash ← num 0 250; let done ← num 5 0; let gems ← num 2 0; let jump ← num 3 0; let volume ← num 4 0.5
  modify fun s => { s with cash := cash.toUInt32.toNat, done := done.toUInt32.toNat, gems := gems.toUInt32.toNat, bestJump := jump, volume, capped := cap != 0, saveT := 10, freeAmmo := gems.toUInt32 == 0x3FFFFFFF }

def save (dt : Float) : G Unit := do
  let s ← get
  if s.saveT ≤ 0.0 then
    GL.save 6 (if s.capped then 1 else 0)
    GL.save 0 s.cash.toFloat; GL.save 5 s.done.toFloat; GL.save 2 s.gems.toFloat; GL.save 3 s.bestJump; GL.save 4 s.volume
    set { s with saveT := 10 }
  else set { s with saveT := s.saveT - dt }
end Menu

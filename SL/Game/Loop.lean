import SL.Game.Scene
import SL.Game.Menu
import SL.Game.Audio
/-! # One frame of the game -/
open Mem World

namespace Loop

def setup : G Unit := do
  Player.initCells
  Menu.load
  modify fun s => { s with
    me := { Person.hero with p := ⟨58.2, Map.G + 0.15, 158.5⟩, yaw := -0.35 }, cyaw := -0.35, cpitch := -0.08, fade := 1.0,
    v := { (default : R.View) with eye := ⟨60, 5, 140⟩, back := ⟨0, 0, -1⟩, right := ⟨-1, 0, 0⟩, up := ⟨0, 1, 0⟩, fov := 1.02, hour := 18.16, cover := 0.42, grade := (1, 1, 0, 1), scale := 1 } }
  let _ ← Crowd.spawnCar 7 ⟨55.1, Map.G, 163⟩ 0 0
  let _ ← Crowd.spawnCar 1 ⟨55.1, Map.G, 178⟩ 0 0
  modify fun s => { s with cars := s.cars.map fun c => { c with col := if c.shape == 7 then ⟨0.86, 0.36, 0.12⟩ else ⟨0.10, 0.45, 0.50⟩ } }
  -- fixed stunt ramps on the beach road, in the park and at the docks
  for (p, yaw) in ([(⟨140, 3, 614.8⟩, pi * 0.5), (⟨-120, 3, 614.8⟩, pi * 0.5), (⟨-330, 3, 625.2⟩, -(pi * 0.5)), (⟨330, 3, 625.2⟩, -(pi * 0.5)), (⟨0, 3.15, 210⟩, 0.0), (⟨0, 3.15, 330⟩, pi), (⟨535, 3, 80⟩, 0.0)] : List (V3 × Float)) do Jobs.addRamp p yaw
  for _ in [0:40] do
    Crowd.populate
    modify fun s => { s with tick := s.tick + 1 }

def weather (dt : Float) : G Unit := modify fun s =>
  let rain := approach s.rain s.rainTo (dt * 0.08)
  let hour := s.hour + dt * s.hourRate
  { s with rain, cover := approach s.cover s.coverTo (dt * 0.03), wet := approach s.wet (if rain > 0.15 then 1.0 else 0.0) (dt * (if rain > 0.15 then 0.06 else 0.012)), hour := if hour ≥ 24.0 then hour - 24.0 else hour }

/-- the camera of the title screen glides over the bay -/
def tour (dt : Float) : G Unit := modify fun s =>
  let a := 0.89 + s.time * 0.023
  let eye : V3 := ⟨95.0 + 454.0 * a.sin, 88.0 + 19.0 * (a * 2.0).sin, -48.0 + 448.0 * a.cos⟩
  let back := (eye - ⟨20, 62, -42⟩).norm
  let r := (V3.up.cross back).norm
  { s with v := { s.v with eye, back, right := r, up := back.cross r, fov := 0.78 }, ceye := eye, time := s.time + dt, fade := fmax 0.0 (s.fade - dt * 0.5) }

/-- one step of the world -/
def play (i : Input) (dt0 : Float) : G String := do
  let dt := dt0 * (← get).slow
  modify fun s => { s with time := s.time + dt, tick := s.tick + 1, fade := fmax 0.0 (s.fade - dt0 * 0.7), noteT := s.noteT - dt0, cashShow := s.cashShow - dt0,
                           hurt := fmax 0.0 (s.hurt - dt0 * 0.7), areaT := s.areaT - dt0, banner := { s.banner with t := s.banner.t - dt0 } }
  weather dt
  let use ← i.hit 69
  if (← get).scene then
    Player.onFoot { ptr := i.ptr, mute := true } dt
    Jobs.film
  else
    Player.camera i dt0
    Player.doors i
    if (← get).inCar == 0 then Player.onFoot i dt else Player.driving i dt
    Player.shooting i dt
  let talking := (← get).scene
  Story.speak dt0 (talking && (use || (← i.hit 13) || i.clicked &&& 1 != 0))
  let course := match Story.current (← get) with | some (_, .race ps _ _ _) => ps | _ => #[]
  Player.vehicles dt course
  for k in [0:(← get).peds.size] do Crowd.stepPed k dt
  if (← get).tick % 6 == 0 then
    Crowd.populate
    if (← get).angry then modify fun s => { s with cars := s.cars.map fun c => if c.role == 1 then { c with role := 5 } else c }
  Crowd.police dt
  Player.effects dt
  let hint ← Jobs.world dt (use && !talking)
  Jobs.tick dt
  Jobs.respawn dt0
  Jobs.guide
  if (← get).scene then Jobs.film
  -- health comes back slowly up to a half, and the name of a new area is shown
  modify fun s =>
    let me := if s.me.hp > 0.0 && s.me.hp < 50.0 && s.hurt ≤ 0.0 then { s.me with hp := s.me.hp + dt * 2.0 } else s.me
    let ar := Map.areaName me.p.x me.p.z
    { s with me, area := ar, areaT := if ar != s.area then 4.0 else s.areaT, rainTo := s.rainTo }
  -- lightning
  let s ← get
  if s.rain > 0.7 then
    if (← rand) < dt * 0.10 then modify fun s => { s with bolt := 1.0 }; sound 10 0.8
  modify fun s => { s with bolt := fmax 0.0 (s.bolt - dt * 3.0) }
  Menu.save dt0
  return hint

/-- fewer pixels when frames take long, more when there is room -/
def adapt (dt : Float) : G Unit := modify fun s =>
  let f := damp s.ftime dt 1.5 dt
  if !s.auto || s.tick % 90 != 0 || s.tick < 200 then { s with ftime := f } else
  { s with ftime := f, scale := if f > 0.0215 then fmax 0.4 (s.scale - 0.08) else if f < 0.0172 && s.scale < 0.75 then s.scale + 0.04 else s.scale }

def frame (dt0 : Float) : G Unit := do
  let s ← get
  let st := s.l.stage
  adapt dt0
  let i ← Input.read (st.mats + 1024) (s.menu != 1)
  let dt := clampF dt0 0.0001 0.05
  let frozen ← Menu.keys i
  let mut hint := ""
  if !(← get).started then tour dt; Crowd.populate; modify fun s => { s with tick := s.tick + 1 }
  else if !frozen then hint ← play i dt
  let slow := (← get).slow
  let moved := if frozen then 0.0 else dt * slow
  Scene.build moved
  if (← get).started then Jobs.draw
  Hud.draw hint i.w i.h
  Audio.run
  modify fun s => if s.snd == 0 then s else { s with snd := 0, sndV := s.sndV.map fun _ => 0.0 }
  -- the picture never needs more than about four million pixels
  let s ← get
  let k := s.scale * fmin 1.0 (4.6e6 / (i.w * i.h)).sqrt
  let tw := (i.w * k).toUInt32; let th := (i.h * k).toUInt32
  if s.t.w != tw || s.t.h != th then
    R.freeTargets s.t
    let t ← R.mkTargets tw th
    modify fun s => { s with t, v := { s.v with frame := 0 } }
  let s ← get
  -- A twilight skyline for the title. A clock jump invalidates both the sky and temporal history.
  let hour := s.renderHour
  let frame := if (hour - s.v.hour).abs > 0.35 then 1 else s.v.frame + 1
  let v := { s.v with time := s.time, dt, frame, focus := if s.scene then s.v.focus else 0, wind := s.time, hour, rain := s.rain, wet := s.wet, cover := s.cover, grade := (1.0, 1.0, s.hurt, s.fade) }
  R.frame s.l.gfx s.t st v i.w.toUInt32 i.h.toUInt32
  modify fun s => { s with v }
end Loop

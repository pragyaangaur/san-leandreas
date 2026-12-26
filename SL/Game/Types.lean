import SL.Load
/-! # The state of the game -/

/-- A rigid body: position of the centre of mass, orientation, velocities and the box around it. -/
structure Body where
  p : V3 := V3.zero
  q : Quat := Quat.one
  v : V3 := V3.zero
  w : V3 := V3.zero
  /-- half sizes -/
  h : V3 := ⟨0.5, 0.5, 0.5⟩
  m : Float := 100
  deriving Inhabited

/-- What the driver does, each from -1 to 1 -/
structure Drive where
  gas : Float := 0
  steer : Float := 0
  brake : Float := 0
  hand : Bool := false
  boost : Bool := false
  deriving Inhabited

structure Car where
  /-- 0 to 7 are cars and 8 is the helicopter -/
  shape : Nat := 0
  b : Body := {}
  d : Drive := {}
  /-- colour of the paint -/
  col : V3 := ⟨0.5, 0.5, 0.5⟩
  hp : Float := 100
  steer : Float := 0
  /-- spring compression of each wheel, and the turn of the wheels -/
  c0 : Float := 0
  c1 : Float := 0
  c2 : Float := 0
  c3 : Float := 0
  spin : Float := 0
  spinR : Float := 0
  /-- tyre slip of the rear axle, for smoke, marks and sound -/
  slip : Float := 0
  rpm : Float := 0
  gear : Nat := 1
  /-- time left until the clutch closes after a gear change -/
  shift : Float := 0
  /-- turbo charge from 0 to 1, and whether it burns now -/
  turbo : Float := 1
  burn : Bool := false
  /-- burst tyres, one bit for each wheel -/
  flats : UInt32 := 0
  /-- speed of the steering wheel, for smooth keys -/
  steerV : Float := 0
  /-- time for which a scared driver ignores the rules -/
  panic : Float := 0
  ground : Bool := true
  air : Float := 0
  /-- 0 nobody, 1 traffic, 2 player, 3 police, 4 racer, 5 fleeing target, 6 parked, 7 followed by the player -/
  role : Nat := 0
  /-- road the driver follows: from node a to node b, then to node c -/
  a : Nat := 0
  bn : Nat := 0
  c : Nat := 0
  lane : Float := 1.9
  stuck : Float := 0
  back : Float := 0
  fire : Float := 0
  dead : Bool := false
  asleep : Bool := false
  /-- identity, which stays the same while the array of cars changes -/
  id : Nat := 0
  parkIdx : Nat := 0
  aim : V3 := V3.zero
  cp : Nat := 0
  honk : Float := 0
  crew : Nat := 0
  old : V3 := V3.zero
  deriving Inhabited

inductive Act | walk | idle | flee | down | shoot | chase | sit | ride | cower | punch | hands | phone
  deriving BEq, Inhabited

structure Ped where
  p : V3 := V3.zero
  v : V3 := V3.zero
  yaw : Float := 0
  act : Act := .walk
  /-- walk cycle in radians -/
  ph : Float := 0
  spd : Float := 0
  t : Float := 0
  hp : Float := 100
  style : Nat := 0
  skin : UInt32 := 0
  top : UInt32 := 0
  leg : UInt32 := 0
  hair : UInt32 := 0
  /-- 0 citizen, 1 police, 2 gang, 3 passenger of a job, 4 player -/
  role : Nat := 0
  gun : Nat := 0
  aim : Float := 0
  cool : Float := 0
  /-- pavement target: block column, row and corner -/
  bi : Nat := 0
  bj : Nat := 0
  bc : Nat := 0
  goal : V3 := V3.zero
  ground : Bool := true
  /-- fall angle for people who were knocked over -/
  fall : Float := 0
  car : Nat := 0
  id : Nat := 0
  swim : Bool := false
  punch : Float := 0
  crouch : Float := 0
  walkT : Float := 0
  /-- 1 while this person speaks in a scene -/
  talk : Float := 0
  jaw : Float := 0
  roundLip : Float := 0
  expression : Float := 0
  /-- time under the gun of the player, and whether the pockets are empty -/
  held : Float := 0
  robbed : Bool := false
  /-- progress of a reload from 0 to 1 -/
  load : Float := 0
  deriving Inhabited

/-- Loose objects: broken street furniture, crates and things from the sandbox menu -/
structure Junk where
  kind : UInt32 := 0
  b : Body := {}
  scale : Float := 1
  col : V3 := ⟨1, 1, 1⟩
  t : Float := 0
  /-- keep it until the player removes it -/
  keep : Bool := false
  rest : Float := 0
  /-- offset from the centre of mass to the origin of the mesh -/
  off : Float := 0
  hp : Float := 30
  deriving Inhabited

structure Puff where
  p : V3
  v : V3
  t : Float := 0
  life : Float := 1
  r0 : Float := 0.2
  r1 : Float := 1
  c : V3 := ⟨1, 1, 1⟩
  a : Float := 1
  kind : Float := 0
  seed : Float := 0
  grav : Float := 0
  deriving Inhabited

structure Rocket where
  p : V3
  v : V3
  t : Float := 0
  mine : Bool := true
  /-- a grenade has a fuse and bounces, a rocket has none -/
  fuse : Float := 0
  deriving Inhabited

/-- Something on the ground that the player picks up. Kind 0 is money, and any other number is a weapon with ammunition. -/
structure Drop where
  p : V3
  kind : Nat := 0
  n : Nat := 0
  t : Float := 0
  deriving Inhabited

structure Tracer where
  a : V3
  b : V3
  t : Float := 0
  deriving Inhabited

/-- Tyre mark on the road between two points -/
structure Mark where
  a : V3
  b : V3
  w : V3
  k : Float := 1
  deriving Inhabited

/-- One step of a job -/
inductive Step
  /-- drive or walk to a place; a time limit of 0 means none -/
  | go (p : V3) (r : Float) (text : String) (time : Float) (needCar : Bool)
  /-- take a vehicle of this shape that waits at a place -/
  | take (p : V3) (yaw : Float) (shape : Nat) (text : String)
  /-- raise the police level, and somebody comments on it -/
  | heat (n : Float) (who : Nat) (text : String)
  | lose (text : String)
  /-- race along the points against rivals -/
  | race (ps : Array V3) (rivals : Nat) (text : String) (time : Float)
  /-- fly through rings -/
  | rings (ps : Array V3) (text : String) (time : Float)
  | clear (ps : Array V3) (text : String)
  | wreck (p : V3) (yaw : Float) (shape : Nat) (text : String)
  | jump (len : Float) (text : String)
  | fare (p : V3) (text : String)
  /-- a line over the phone while the game goes on -/
  | say (who : Nat) (text : String)
  /-- a scene with a person who stands at a place, or where the job begins -/
  | talk (who : Nat) (p : Option V3) (lines : Array (Nat × String))
  /-- follow a car for some seconds without being noticed -/
  | tail (p : V3) (yaw : Float) (shape : Nat) (secs : Float) (text : String)
  deriving Inhabited

structure Job where
  name : String
  /-- who gives the job, and in which act -/
  who : Nat := 1
  act : Nat := 0
  /-- short text in the start marker -/
  brief : String
  at' : V3
  pay : Nat
  steps : Array Step
  deriving Inhabited

/-- a banner in the middle of the screen -/
structure Banner where
  big : String := ""
  small : String := ""
  t : Float := 0
  good : Bool := true
  deriving Inhabited

structure World where
  l : Loaded := default
  t : Targets := {}
  v : R.View := default
  -- clock and weather
  time : Float := 0
  hour : Float := 17.12
  hourRate : Float := 0.012
  rain : Float := 0
  rainTo : Float := 0
  cover : Float := 0.42
  coverTo : Float := 0.42
  wet : Float := 0
  bolt : Float := 0
  tick : Nat := 0
  seed : UInt32 := 1
  nextId : Nat := 1
  -- actors
  me : Ped := {}
  /-- id of the car the player sits in, 0 on foot -/
  inCar : Nat := 0
  enter : Float := 0
  cars : Array Car := #[]
  peds : Array Ped := #[]
  junk : Array Junk := #[]
  puffs : Array Puff := #[]
  rockets : Array Rocket := #[]
  tracers : Array Tracer := #[]
  marks : Array Mark := #[]
  markAt : Nat := 0
  -- objects of the city by cell, and when they were knocked over
  cells : Array (Array UInt32) := #[]
  gone : Array Float := #[]
  parkGone : Array Float := #[]
  -- camera
  cyaw : Float := 0
  cpitch : Float := -0.12
  /-- how far the camera rises to clear a car -/
  cdist : Float := 0
  ceye : V3 := V3.zero
  shake : Float := 0
  idle : Float := 0
  camMode : Nat := 0
  aiming : Float := 0
  zoom : Float := 1
  -- combat
  gun : Nat := 0
  /-- all bullets for each weapon, and the part of them in the magazine -/
  ammo : Array Nat := #[0, 60, 180, 24, 5, 0, 120, 15]
  mag : Array Nat := #[0, 12, 30, 6, 1, 0, 32, 5]
  nades : Nat := 3
  /-- time left until the magazine is changed -/
  reload : Float := 0
  /-- how long the list of weapons stays on the screen -/
  gunShow : Float := 0
  /-- what the player aims at: 0 nothing, 1 an enemy, 2 a citizen -/
  aimAt : Nat := 0
  drops : Array Drop := #[]
  cool : Float := 0
  flash : Float := 0
  armour : Float := 0
  hurt : Float := 0
  held : Nat := 0
  recoil : Float := 0
  hitmark : Float := 0
  /-- 0 a hit, 1 a hit on the head, 2 a kill -/
  hitKind : Nat := 0
  -- police
  heat : Float := 0
  seen : Float := 0
  copT : Float := 0
  /-- can the police see the player, where did they see them last, and when did the player shoot -/
  spot : Bool := false
  lastSeen : V3 := V3.zero
  shotT : Float := -100
  /-- spike strips: centre, direction of travel, age -/
  spikes : Array (V3 × V3 × Float) := #[]
  spikeT : Float := 0
  grab : Float := 0
  -- a witness on the phone: who, how bad, the highest level, and where it happened
  tipId : Nat := 0
  tipK : Float := 0
  tipCap : Float := 0
  tipAt : V3 := V3.zero
  /-- the vehicle that the police look for, 0 for a person on foot -/
  known : Nat := 0
  -- hold-up of a shop: number of the shop plus one, time, and when each shop has money again
  rob : Nat := 0
  robT : Float := 0
  robGone : Array Float := Array.replicate 6 0.0
  /-- jumping: time without ground, how long a press still counts, and whether the feet left by a jump -/
  offG : Float := 0
  jumpT : Float := 0
  jumped : Bool := false
  /-- heading of the car in the last frame, for the camera -/
  carYaw : Float := 0
  chop : Option (V3 × V3 × Float) := none
  -- money, jobs, collection
  cash : Nat := 250
  cashShow : Float := 0
  done : Nat := 0
  gems : Nat := 0
  job : Nat := 0
  step : Nat := 0
  sub : Nat := 0
  jobT : Float := 0
  jobCar : Nat := 0
  place : Nat := 1
  bestJump : Float := 0
  airFrom : V3 := V3.zero
  airT : Float := 0
  banner : Banner := {}
  note : String := ""
  noteT : Float := 0
  area : String := ""
  areaT : Float := 0
  over : Float := 0
  busted : Bool := false
  fade : Float := 1
  -- menus and sandbox
  menu : Nat := 0
  sel : Nat := 0
  grav : Float := 1
  slow : Float := 1
  noHeat : Bool := false
  noHurt : Bool := false
  freeAmmo : Bool := false
  help : Bool := true
  radio : Nat := 1
  radioT : Float := 0
  scale : Float := 0.75
  ftime : Float := 0.016
  capped : Bool := true
  pendingTime : Float := 0
  frameLead : Float := 0
  auto : Bool := true
  started : Bool := false
  /-- sound events of this frame: bits 0 shot, 1 blast, 2 crash, 3 pick up, 4 jingle, 5 door, 6 step, 7 hit, 8 horn, 9 fail, 10 thunder, 11 click -/
  snd : UInt32 := 0
  /-- volume of each sound of this frame -/
  sndV : Array Float := Array.replicate 12 0.0
  siren : Float := 0
  audio : UInt32 := 0
  /-- choices in the sandbox menu: vehicle, object, place, weather -/
  opt : Array Nat := #[0, 0, 0, 0]
  /-- ramps with their yaw and the address of their collision record -/
  ramps : Array (V3 × Float × UInt32) := #[]
  /-- way to the current target along the streets -/
  route : Array V3 := #[]
  target : Option V3 := none
  -- dialogue and scenes
  lines : Array (Nat × String) := #[]
  lineT : Float := 0
  scene : Bool := false
  npc : Option (Nat × V3 × Float) := none
  /-- how nervous the followed driver is -/
  susp : Float := 0
  /-- countdown before a race -/
  count : Float := 0
  -- the last checkpoint: job and step, place, direction and vehicle
  cpJob : Nat := 0
  cpStep : Nat := 0
  cp : V3 := V3.zero
  cpYaw : Float := 0
  cpCar : Nat := 99
  /-- time in which a failed job can be tried again -/
  retryT : Float := 0
  lastJump : Float := 0
  saveT : Float := 0
  angry : Bool := false
  /-- loudness of everything, from 0 to 1 -/
  volume : Float := 0.5
  deriving Inhabited

abbrev G := StateT World BaseIO

namespace World

/-- Both the sun and local lights follow the twilight tour until the player starts. -/
def renderHour (s : World) : Float := if s.started then s.hour else 18.16
/-- random number in [0, 1) that moves the seed on -/
def rand : G Float := modifyGet fun s => (rnd s.seed 77, { s with seed := s.seed + 1 })
def randR (a b : Float) : G Float := return a + (b - a) * (← rand)
def randN (n : Nat) : G Nat := return ((← rand) * n.toFloat).toUInt32.toNat
def freshId : G Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })
def sound (k : UInt32) (vol : Float) : G Unit := modify fun s => { s with snd := s.snd ||| ((1 : UInt32) <<< k), sndV := s.sndV.modify k.toNat fun v => fmax v vol }
def puff (p : Puff) : G Unit := modify fun s => if s.puffs.size < 1400 then { s with puffs := s.puffs.push p } else s
def say (t : String) (secs : Float := 5) : G Unit := modify fun s => { s with note := t, noteT := secs }
def carIdx (s : World) (id : Nat) : Option Nat := if id == 0 then none else s.cars.findIdx? (·.id == id)
/-- position of the player, in a car or on foot -/
def at' (s : World) : V3 := s.me.p
end World

/-- axes of a body: left, up, forward -/
@[inline] def Body.fwd (b : Body) : V3 := b.q.rot ⟨0, 0, 1⟩
@[inline] def Body.up (b : Body) : V3 := b.q.rot ⟨0, 1, 0⟩
@[inline] def Body.left (b : Body) : V3 := b.q.rot ⟨1, 0, 0⟩
@[inline] def Body.velAt (b : Body) (r : V3) : V3 := b.v + b.w.cross r
/-- inverse inertia of a box applied to a torque in world space -/
def Body.invI (b : Body) (t : V3) : V3 :=
  let l := b.q.conj.rot t
  let k := 3.0 / b.m
  b.q.rot ⟨l.x * k / (b.h.y * b.h.y + b.h.z * b.h.z), l.y * k / (b.h.x * b.h.x + b.h.z * b.h.z), l.z * k / (b.h.x * b.h.x + b.h.y * b.h.y)⟩
/-- apply an impulse at offset `r` from the centre -/
@[inline] def Body.hit (b : Body) (r j : V3) : Body := { b with v := b.v + (1.0 / b.m) * j, w := b.w + b.invI (r.cross j) }
/-- how much a unit impulse along `n` at `r` changes the speed there -/
@[inline] def Body.effm (b : Body) (r n : V3) : Float := 1.0 / b.m + n.dot ((b.invI (r.cross n)).cross r)
@[inline] def V3.flat (a : V3) : V3 := ⟨a.x, 0, a.z⟩
@[inline] def V3.dist (a b : V3) : Float := (a - b).len
@[inline] def V3.distF (a b : V3) : Float := (a - b).flat.len
@[inline] def dirY (yaw : Float) : V3 := ⟨yaw.sin, 0, yaw.cos⟩
@[inline] def yawOf (d : V3) : Float := Float.atan2 d.x d.z

def lineTime (t : String) : Float := 1.7 + 0.052 * t.length.toFloat

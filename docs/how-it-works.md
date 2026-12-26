# How San Leandreas works

## From Lean to WebAssembly

Lean compiles each definition to a small reference counted language called `Lean.IR`. The usual next step is C. `Wasm/Emit.lean` reads the IR instead, starting from the functions exported in `SL/Main.lean`, and writes one WebAssembly function for every definition it reaches. This includes the parts of Lean's core library that the game uses.

Compiled Lean code expects a runtime, and the official one is C++. `Wasm/Rt.lean` replaces it with Lean code that works on raw memory. Memory comes from free lists by size class, and an object is freed when its reference count reaches zero, so there are no garbage collection pauses. A symbol that has no implementation is reported as a compile error.

Two limits follow from the design. Natural numbers have 31 bits, and there is no arbitrary precision `Int`. The compiler reports large literals that would trap.

## Shaders

`SL/Engine/Shade.lean` defines expressions `E t` whose type `t` is a GLSL type, and a monad that records statements. `glsl%` runs a shader while Lean compiles the project, so the final program holds only the GLSL text.

## One frame

1. The game advances with fixed physics steps and fills lists of things to draw.
2. Four shadow maps are drawn around the camera.
3. The scene is drawn into a buffer of colour, normal, roughness and motion.
4. Ambient occlusion, sunlight, street lamps and headlights are added from that buffer.
5. The sky is a dome picture with ray marched clouds. One sixteenth of it is renewed per frame. A jump in the clock refreshes the whole dome and clears the temporal history. The moon takes over the shadow maps after dark while the atmosphere still uses the position of the sun below the horizon.
6. Light shafts, the sea, smoke, fire, rain and tracers follow.
7. Temporal antialiasing joins the frame with the earlier ones. This also allows the scene to be drawn at a smaller size than the window.
8. Bloom, exposure and colour are applied, and the interface is drawn on top.

The browser passes refresh intervals to Lean through `Export.tick`. At the default 60 fps limit, Lean accumulates time between frames and carries fractional intervals over on displays such as 144 Hz. Input stays queued until a frame is drawn. The game also measures frame time and changes the internal picture size. The silent test harness can bypass the limiter with `Export.frame` for deterministic steps.

The Ferris wheel is one rotating mesh and twenty instances of a single cabin. Each cabin follows its attachment point with an upright orientation. The deck, piles and supports have collision geometry. The moving wheel is scenery.

Downtown offices span four panes of glass. The shader intersects a view ray with the room and a second plane for desks and screens. The room seed stays the same across the panes. Each animated sign shares a palette entry with a light on the pavement. The skybridges use the same pair of tower positions for geometry and collision.

## People

The generator samples a field of blended capsules and makes one vertex per cell where the field changes sign. The grid narrows above the shoulders so the eyes, cheekbones and jaw get finer cells. On the detailed mesh, local height profiles shape the eye sockets, nose, lips and chin. Their slopes also change the surface normals so light follows the contours. Each vertex follows up to two bones. Hair, jewellery, boots and jacket panels use the same bone transforms.

Each of the eight styles also has a coarse mesh sampled at 34 mm intervals. Both versions share the pose, colours and shadow passes. At a normal field of view the crowd switches to the simpler mesh beyond 29 metres. The player and story actors keep their detailed meshes.

Stride length changes with speed. Each ankle moves back during contact, then lifts and swings forward along a cubic curve. A two-link inverse kinematics solve converts ankle position to hip and knee rotations. The step phase also drives footstep sounds. The shoulders counter the rotation of the pelvis, and the torso leans into turns.

Dialogue shots use the camera focus distance for background blur and for positioning two lights. One lights the speaker's face and the other outlines their hair and shoulders. The subtitle clock moves through the text, interpolating jaw opening and lip rounding between adjacent letters. This is a visual approximation for silent dialogue. The listener and speaker have different head and hand gestures, and each actor blinks independently.

## Vehicles

Player steering uses a spring with faster centring when the key is released. With three or more wheels in contact, a turn also rotates the velocity around the road normal so the tyres can follow a tighter arc under power. Grip, speed and wheelbase limit the turn rate. Roll damping helps keep the car upright. The handbrake disengages both assists. To repeat the full-throttle intersection test, open a fresh local game with `?hold` and paste `scripts/corner.js` into the browser console after the title appears.

A car is a rigid body with four rays for the suspension. Each wheel computes its load and slip, and the grip falls when the tyre slides. All four wheels read the same velocity, because the car would pull to one side if each wheel saw the push of the one before it. A gearbox with five speeds, turbo, damage and burst tyres are part of the same model. Loose objects collide with the world, with cars and with each other, and they go to sleep when they stop.

## Story and jobs

A job is a list of steps in `SL/Game/Story.lean`, such as a conversation, a drive, a race or a chase. `SL/Game/Jobs.lean` plays the current step and decides when it is done. The same step data feeds the task panel, the marker on the screen and the arrows on the road, so they always agree. Steps where the player can fail store a checkpoint with the place and the vehicle.

## Police

A crime raises the police level only up to a limit that fits the crime. An officer who sees it raises the level at once. Without an officer, the closest citizen runs a few metres and phones the police, and the call fails when somebody stops that person.

Police cars drive to the place where an officer last saw the player, and from level two people on the street give them new hints. During a search, officers only see what is in front of them, and they notice an unknown car or a crouching person at a shorter distance. A timer runs while nobody sees the player. It runs slowly until a patrol car is in the area and faster when the player sits in a car that the police do not know. The record is cleared when it ends.

## Steering

A key is either up or down, so the wheels of the player's car follow a damped spring towards a target angle. The target gets smaller with the square of the speed, close to the angle at which the tyres still hold. In a slide the wheels turn part of the way towards the real direction of travel. The camera turns together with the car, and it ignores small movements of the mouse. In a test at 18 metres per second the largest change of the turning speed fell from 4.5 to 1.5 radians per second squared.

## Sound

Lean writes blocks of 1470 stereo samples. Engines, tyres, wind, rain, sirens and guns are synthesised from oscillators and noise. The nearest prominent passing engine and the strongest police siren are panned relative to the camera. Their pitch changes with relative speed along the line of sight. Gear changes briefly cut the engine tone and releasing boost lets the turbine spin down. On the beach, two independent noise streams follow a slow wave envelope.

Each radio station has a chord progression, a bass pattern, a drum grid and a two-bar lead melody. A circular delay line reads the lead and arpeggio back a dotted eighth note later. The radio fades down near a police siren. The saw and pulse waves have rounded corners, because a sharp corner folds into tones that sound harsh. Each sound event has its own voice, so a new shot never cuts off the last one, and an echo and a limiter work on the sum.

The world is solid through boxes. Round towers and tanks are several boxes turned around one centre, and the box of a tower is made from the same outline as its walls. A person on foot steps over anything lower than 42 centimetres, stands on roofs and cars, and climbs an edge at chest height when they jump at it.

## Testing

Opening the page with `?hold` stops the clock and keeps the page silent. A script can then advance the game by exact steps through `stepGame(dt, n)`, place the player with `game.put` and read the state with `game.peek`. Setting `window.tapAudio` to a function gives the script the sound samples.

A run of 10,000 frames with changing places, hours and police chases ended without broken numbers. The WebAssembly memory stayed at 168 MB, and the textures and buffers on the graphics card stayed at about 163 MB.

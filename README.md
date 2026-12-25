# San Leandreas

An open-world driving and crime sandbox that runs in the browser, with its game, physics, city, shaders and WebAssembly compiler all written in Lean 4.

**[Play it in the browser](https://pragyaangaur.dev/san-leandreas/)** with a keyboard and a mouse. The download is under 2 MB, and the city takes a few seconds to build.

![The title screen, with the camera flying over the city towards the hills](docs/title.jpg)

Lean is a proof assistant, and it is also a normal programming language that compiles to C. This project takes the second half of that sentence seriously. It reads the intermediate code that Lean produces and turns it into WebAssembly directly, so no C compiler and no Emscripten are involved. The city, the cars, the people, the textures, the music and the sound effects are all computed by Lean code when the page loads or while you play, and there is not a single model, image or audio file in the repository.

The streets are full of jokes about theorem proving. When you die the screen says `This declaration uses 'sorry'`.

## What you can do

The map is a city of 13 by 9 blocks between a beach and a range of hills, about 1.6 km wide. It has a downtown, a park, a harbour, a pier, suburbs and a mountain road with an observatory.

- **Drive** eight kinds of road vehicle and fly a helicopter. Each wheel has its own suspension and grip, and each vehicle has its own gearbox and driven wheels. Cars slide, roll over, dent, burst their tyres, smoke and explode. Drifts and jumps fill a turbo that you spend with Shift.
- **Walk, climb, swim and fight.** There are six guns with magazines, grenades, a lever and your fists. The Longshot has a telescopic sight, and small guns also work from a car window. Beaten enemies leave money and ammunition on the ground.
- **Commit crimes.** People raise their hands when you aim at them and hand over their money, although some run. Six street kiosks have a till, and the clerk presses an alarm while you fill the bag. A crime that no officer sees reaches the police only when a witness phones them, and you have a few seconds to stop the call.
- **Get chased.** The answer of the police grows with the crime. One car follows you at level 1, spike strips appear at level 3, a helicopter and full roadblocks come at level 4, and up to eight cars hunt you at level 5. Blue fans on the radar show where officers look while they search. They look for the car they last saw you in, so a different car helps you to get away.
- **Play a story of 14 jobs in three acts.** Theo comes home to a city where bridges stand because a machine called the Kernel checked their proofs, and Mr. Choice sells forged ones. The jobs open one after another. A panel always says what to do next, gold arrows on the road show the way, and a failed job starts again from its last checkpoint. A job that you do not like can be skipped in the sandbox menu.
- **Break things.** Lamps, signals, hydrants and bins come loose when you hit them. The sandbox menu spawns vehicles, ramps, walls of crates and pyramids of barrels, and it changes the weather, the hour, gravity and the speed of time.
- **Collect** 30 gems, visit paint and weapon shops, and listen to three radio stations that are composed as they play.

![Driving down the Omega Strip in the late afternoon](docs/strip.jpg)

![Theo holds up a street kiosk while the clerk raises both hands](docs/kiosk.jpg)

![Omar explains the next job at the docks](docs/crew.jpg)

![Downtown Mathlib at night](docs/downtown.jpg)

## Controls

| Key | Action |
| --- | --- |
| W A S D, mouse | Walk or drive, look around |
| F | Get in or out of a vehicle |
| Shift | Run, use the turbo in a car, or sink in the helicopter |
| Space | Jump and climb, pull the handbrake, or rise in the helicopter |
| Left and right mouse button | Shoot and aim |
| 1 to 8, mouse wheel | Choose a weapon |
| R, G | Reload, and throw a grenade |
| E | Talk, use a shop, show the next line, or retry a failed job |
| Tab | Sandbox menu, which also holds the volume and the picture size |
| M, P | Map, and pause with the full list of controls |
| C, H, X | Camera, horn, crouch |
| R in a car | Change the radio station |

## Run it

You need [elan](https://github.com/leanprover/elan), Python 3 for a local web server, and a browser with WebGL 2. `wasm-opt` from Binaryen is optional and makes the game faster.

```bash
scripts/build.sh
python3 -m http.server 8423 -d web
```

Then open `http://localhost:8423`. The project does not depend on Mathlib or on any other Lean package. A build from a fresh clone takes about a minute on an Apple silicon laptop.

To check the compiler alone, build the small program in `Test.lean` and run it under Node. It prints its results and the growth of the heap over 2,000 runs, which should be 0.

```bash
lake build Test wasmc
lake env .lake/build/bin/wasmc Test .lake/test.wasm
node scripts/test.mjs .lake/test.wasm
```

## How it works

| Part | Where | What it does |
| --- | --- | --- |
| Compiler | `Wasm/`, `Wasmc.lean` | Walks Lean's IR from the exported functions and writes a wasm module. The runtime that allocates objects and counts references is Lean code too, and it is compiled by the same compiler. |
| Shader language | `SL/Engine/Shade.lean` | A typed language inside Lean. The type checker rejects a wrong shader, and the GLSL text is produced at compile time. |
| Renderer | `SL/Render.lean`, `SL/Shaders/` | Deferred shading with four shadow cascades, ambient occlusion, volumetric clouds, light shafts, reflections, an ocean, temporal antialiasing and bloom. |
| World | `SL/World/` | Builds the terrain, streets, buildings, trees, vehicles and people from numbers. |
| Game | `SL/Game/` | Physics, traffic, police, combat, jobs, menus and sound synthesis. |
| Host | `web/host.js` | About 150 lines of JavaScript that pass WebGL, input, sound and storage calls to the browser. |

More detail is in [docs/how-it-works.md](docs/how-it-works.md).

![Rain on the Omega Strip at dusk](docs/rain.jpg)

## Limits

This is a small project beside a commercial open-world game, and it does not match one. The people come from eight body shapes with drawn faces that do not move when they speak, and there is no voice acting. The list below says what is known to be missing or untested.

- All 14 jobs were completed by test scripts, which mostly move the player from target to target. The jump and the job where you follow a car were also driven by a simple steering script. The author has also finished the whole story by hand. The difficulty has been tried by one player only.
- Steering, weapons, crimes and police levels were measured by scripts. The feel of the steering and the strength of the police have not been tested with a group of players.
- The game was measured on one machine, an Apple silicon laptop, in one Chromium browser. It ran at 120 frames per second in a 1280 by 800 window, with the automatic picture size at 75 percent. It keeps the graphics chip busy, so a laptop gets warm. A smaller picture size in the sandbox menu helps. Weaker graphics hardware, Firefox and Safari are untested.
- Gamepad support is written and has never been tried with a real gamepad. Touch screens are not supported.
- The sound was tuned by measuring its samples for clicks, harsh high tones and loudness. Nobody has tuned it by ear.
- A script compared the solid shapes with the drawn walls at street level, and they agree to within half a metre. Awnings and the equipment on roofs are drawn without a solid shape. People other than the player do not climb.
- Nothing about the game is proved. Lean is used here as a programming language, and the compiler and its runtime have tests and no correctness proof.
- Natural numbers are limited to 31 bits in the compiled code. Arithmetic beyond that stops the program.
- The browser draws the letters of the interface from the fonts on your computer, so the text looks a little different on each system.

## Licence

The code is available under the [Apache License 2.0](LICENSE). You can use, change and share it, as long as you keep the licence and the copyright notice.

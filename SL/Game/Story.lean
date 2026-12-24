import SL.Game.Player
/-!
# The story: people, dialogue and the list of jobs

San Leandreas runs on certificates. A bridge opens when somebody proves that it holds, and a machine called the Kernel checks each proof. Mr. Choice sells forged ones.

A job is a list of steps, so a new job is only data. The code that plays the steps is in `SL.Game.Jobs`.
-/
open Map

namespace Story

/-- crossing number (i, j) of the street grid, with an offset -/
def X (i j : Nat) (dx dz : Float) : V3 := ⟨xs[i]! + dx, 3.15, zs[j]! + dz⟩

/-! ## People -/

structure Actor where
  name : String
  col : V3
  ped : Ped
  deriving Inhabited

open Person in
def people : Array Actor := #[
  { name := "THEO", col := ⟨1.0, 0.74, 0.25⟩, ped := hero },
  { name := "VERA", col := ⟨0.36, 0.86, 0.62⟩, ped := { id := 901, style := 3, skin := rgb24 138 92 64, top := rgb24 34 92 84, leg := rgb24 40 40 44, hair := rgb24 24 22 24 } },
  { name := "OMAR", col := ⟨0.38, 0.68, 1.0⟩, ped := { id := 902, style := 6, skin := rgb24 176 122 88, top := rgb24 58 78 112, leg := rgb24 52 56 66, hair := rgb24 38 28 22 } },
  { name := "INES", col := ⟨0.78, 0.58, 1.0⟩, ped := { id := 903, style := 1, skin := rgb24 236 192 164, top := rgb24 110 70 150, leg := rgb24 40 44 60, hair := rgb24 150 60 40 } },
  { name := "MR. CHOICE", col := ⟨1.0, 0.36, 0.26⟩, ped := { id := 904, style := 2, skin := rgb24 244 208 182, top := rgb24 232 228 218, leg := rgb24 226 222 210, hair := rgb24 178 176 172 } },
  { name := "DANI", col := ⟨1.0, 0.56, 0.30⟩, ped := { id := 905, style := 4, skin := rgb24 214 160 126, top := rgb24 226 178 74, leg := rgb24 70 84 112, hair := rgb24 30 26 24 } },
  { name := "PROF. QUILL", col := ⟨0.86, 0.88, 0.92⟩, ped := { id := 906, style := 5, skin := rgb24 176 122 88, top := rgb24 120 100 80, leg := rgb24 92 80 66, hair := rgb24 214 212 208 } },
  { name := "PASSENGER", col := ⟨0.8, 0.8, 0.8⟩, ped := {} }]

def acts : Array String := #["ACT ONE: HYPOTHESIS", "ACT TWO: INDUCTION STEP", "ACT THREE: Q.E.D."]

/-! ## Jobs -/

def list : Array Job := #[
  { name := "FIRST LEMMA", who := 1, act := 0, brief := "Deliver a parcel across town", at' := X 7 5 12 30, pay := 400, steps := #[
      .talk 1 none #[(1, "Theo. Six years away, and you come back with one bag."), (0, "The letter said the old office needs a driver."),
        (1, "It needs a miracle. People used to bring their proofs to me, and I brought them to the Kernel."), (1, "Now they buy ready-made ones from a man called Mr. Choice."),
        (0, "And the city lets him?"), (1, "The city uses them. Take any car and bring this parcel to the docks. Start small.")],
      .go (X 11 3 5 40) 7 "Drive to Port Decidable" 0 true,
      .say 1 "Good. Now the copy for the beach office. That one is in a hurry, so watch the clock.",
      .go (X 8 9 40 (-5)) 7 "Drive to Coercion Beach" 100 true,
      .say 1 "You still drive like a proof by cases. I will call you."] },
  { name := "MODUS PONENS GP", who := 5, act := 0, brief := "Win a street race", at' := X 9 5 9.5 (-30), pay := 1200, steps := #[
      .talk 5 none #[(5, "You are Vera's new driver? I am Dani. I know every shortcut in this city."), (0, "Then you can tell me who drives for Mr. Choice."),
        (5, "Three of them race tonight. If you win, they talk. If you lose, they laugh."), (5, "Take my Big Theorem. SHIFT burns the turbo, and drifting fills it up again.")],
      .take (X 9 5 (-1.9) (-22)) pi 7 "Get in the Big Theorem",
      .race #[X 9 4 0 0, X 9 2 0 0, X 7 2 0 0, X 7 4 0 0, X 5 4 0 0, X 5 6 0 0, X 7 6 0 0, X 7 8 0 0, X 9 8 0 0, X 9 6 0 0, X 9 5 0 (-20)] 3 "Finish first" 0,
      .say 5 "They talked! Choice has a bookkeeper who takes taxis everywhere."] },
  { name := "FARE SHARE", who := 1, act := 0, brief := "Drive a taxi and listen", at' := X 6 3 12 40, pay := 700, steps := #[
      .talk 1 none #[(1, "A taxi driver hears everything. Tonight you are a taxi driver."), (0, "Do I keep the tips?"), (1, "You keep the gossip. Pick up three people and let them speak.")],
      .take (X 6 3 (-5.2) 50) pi 6 "Get in the taxi",
      .fare (X 5 1 9.5 30) "Pick up the student",
      .say 7 "To the Gardens, please! I bought my thesis from Mr. Choice and the exam starts soon.",
      .go (X 1 4 5 (-40)) 7 "Take the student to Induction Gardens" 80 true,
      .fare (X 2 6 9.5 40) "Pick up the surfer",
      .say 7 "The beach! They say the pier has a certificate now. It still wobbles, man.",
      .go (X 5 9 30 5) 7 "Take the surfer to the beach" 85 true,
      .fare (X 8 8 9.5 30) "Pick up the bookkeeper",
      .say 7 "Downtown. And quickly. I must hide a car before my employer counts them.",
      .go (X 8 3 5 50) 7 "Take the bookkeeper downtown" 75 true,
      .say 1 "He hides a car at the towers? Omar will love this."] },
  { name := "ESCAPE ANALYSIS", who := 2, act := 0, brief := "Steal a car and lose the police", at' := X 4 2 8.6 (-40), pay := 1500, steps := #[
      .talk 2 none #[(2, "I fix cars. Sometimes I fix who owns them."), (0, "Vera says there is an Infinita at the towers."),
        (2, "With Choice's ledger in the glove box. Bring me the car."), (2, "The alarm will call the police. Break their line of sight, turn corners and stay hidden until they give up.")],
      .take (X 8 3 5.2 45) 0 1 "Take the Infinita GT",
      .heat 2 2 "There is the alarm. Go!",
      .lose "Lose the police",
      .go (X 2 6 (-5) 40) 7 "Bring the car to Omar's garage" 0 true,
      .say 2 "The ledger is here. Every page is a bridge, a bank or a hospital. All of it is forged."] },
  { name := "SIDE CONDITION", who := 3, act := 1, brief := "Follow the bookkeeper", at' := X 3 4 9.5 30, pay := 1100, steps := #[
      .talk 3 none #[(3, "Ines. I read machines the way Vera reads proofs."), (3, "The ledger names a print shop but no address. The bookkeeper drives there every evening."),
        (0, "So we follow him."), (3, "You follow him. Too close and he gets nervous. Too far and he is gone.")],
      .take (X 3 4 5.2 45) 0 2 "Take the wagon that Ines borrowed",
      .tail (X 5 4 1.9 40) pi 0 60 "Follow the bookkeeper",
      .say 3 "He stopped. The shop is behind the old market. Go and look at the door.",
      .go (X 8 7 9.5 40) 5 "Look at the print shop" 0 false,
      .say 3 "Those are Choice's vans. He prints proofs like newspapers."] },
  { name := "COUNTEREXAMPLE", who := 1, act := 1, brief := "Stop a van full of forged proofs", at' := X 10 6 12 30, pay := 1400, steps := #[
      .talk 1 none #[(1, "One van leaves the shop now. Its cargo claims that all numbers are equal."), (0, "Who would believe that?"), (1, "The tax office. Refute it.")],
      .wreck (X 11 6 1.9 40) pi 4 "Wreck the van",
      .heat 2 1 "That was loud. Get out of there.",
      .lose "Lose the police"] },
  { name := "LEAP OF FAITH", who := 5, act := 1, brief := "Jump farther than 28 metres", at' := X 7 9 40 (-12), pay := 800, steps := #[
      .talk 5 none #[(5, "Choice's drivers bet that nobody can fly 28 metres off a beach ramp."), (0, "What do they pay?"), (5, "The key to the yard where his gang sleeps."), (5, "Take my Infinita, use the yellow ramps on the beach road and burn the turbo.")],
      .take (X 7 9 60 (-5.2)) (pi * 0.5) 1 "Take the Infinita GT",
      .jump 28 "Fly 28 metres from a yellow ramp",
      .say 5 "Twenty-eight metres! I have the key, and I have a video."] },
  { name := "CASE BASH", who := 2, act := 1, brief := "Clear a gang out of the docks", at' := X 12 2 (-12) 40, pay := 1800, steps := #[
      .talk 2 none #[(2, "The Junk Theorems guard the paper for the print shop. No paper, no proofs."), (0, "How many are there?"), (2, "Seven. Go through them case by case, and use the containers as cover.")],
      .clear #[X 12 3 14 30, X 12 3 (-14) 45, X 12 3 11 70, X 12 4 (-12) 25, X 12 4 13 40, X 12 4 (-13) 65, X 12 4 12 85] "Clear the yard",
      .heat 2 2 "Somebody called the police. Leave the paper, I will burn it.",
      .lose "Lose the police"] },
  { name := "UPPER BOUND", who := 3, act := 1, brief := "Map the transmitters from the air", at' := X 6 5 12 70, pay := 1600, steps := #[
      .talk 3 none #[(3, "Choice does not only print. He whispers to the Kernel by radio, from fourteen places."), (0, "And we find them how?"), (3, "From above. I borrowed a Copterm. Please do not ask from whom."), (3, "Fly through my rings and the scanner does the rest.")],
      .take ⟨-34, 3.15, 246⟩ 0 8 "Get in the Copterm in the park",
      .rings #[⟨-60, 50, 130⟩, ⟨-190, 95, 0⟩, ⟨-120, 125, -160⟩, ⟨-10, 135, -60⟩, ⟨110, 130, 60⟩, ⟨110, 80, 260⟩, ⟨50, 50, 520⟩, ⟨60, 40, 780⟩, ⟨330, 60, 720⟩, ⟨560, 80, 420⟩, ⟨690, 90, 60⟩, ⟨420, 120, -260⟩, ⟨250, 165, -640⟩, ⟨110, 185, -1040⟩] "Fly through the rings" 200,
      .say 3 "Theo, every beam points at the telescope. The Kernel is up there, and he wants to teach it one new axiom."] },
  { name := "BAD INDUCTION", who := 1, act := 2, brief := "Get Omar back", at' := X 5 6 9.5 35, pay := 2200, steps := #[
      .talk 1 none #[(1, "They have Omar. They waited at his garage."), (0, "Only four of us knew that garage."), (1, "And one of us drives very expensive cars. Think about that later. Bring him home.")],
      .go (X 2 3 5 60) 9 "Drive to the hideout in Induction Gardens" 0 true,
      .clear #[X 2 3 10 30, X 2 3 (-10) 40, X 2 3 10 70, X 2 3 (-10) 80, X 2 3 10 92, X 2 3 (-10) 18] "Beat the guards",
      .talk 2 (some (X 2 3 9.5 50)) #[(2, "You took your time. They asked about Quill."), (0, "Professor Quill is dead."), (2, "That is what she wanted Choice to believe. She has the first proof, the real one."), (2, "Sirens! We talk later.")],
      .heat 3 2 "Three cars at least. Mind the spikes!",
      .lose "Lose the police",
      .go (X 5 6 5 40) 7 "Take Omar to Vera" 0 true,
      .say 1 "Dani left town an hour ago. So now we know."] },
  { name := "HALTING PROBLEM", who := 2, act := 2, brief := "Stop three vans", at' := X 9 7 9.5 35, pay := 2400, steps := #[
      .talk 2 none #[(2, "The print shop is moving out. Three vans, three routes."), (0, "Will they ever stop?"), (2, "That is the problem. Help them.")],
      .wreck (X 9 6 1.9 40) pi 4 "Wreck the first van",
      .wreck (X 6 7 1.9 40) pi 4 "Wreck the second van",
      .wreck (X 10 4 1.9 40) pi 4 "Wreck the third van",
      .heat 3 2 "All three have halted. Now move, the police are awake.",
      .lose "Lose the police"] },
  { name := "EXCLUDED MIDDLE", who := 4, act := 2, brief := "Hear what Mr. Choice offers", at' := ⟨110, 3.2, 690⟩, pay := 2600, steps := #[
      .talk 4 none #[(4, "Mr. Ramos. You broke eleven of my cars, and I am still polite."), (0, "Your bridges will fall down."), (4, "Then somebody will buy a new certificate. Truth is what the Kernel accepts."),
        (4, "Tomorrow it accepts one more axiom: whatever I say is proved."), (4, "Work for me, or do not leave this beach. There is no third case."), (0, "I never liked that rule.")],
      .clear #[⟨84, 3.2, 652⟩, ⟨140, 3.2, 656⟩, ⟨62, 3.2, 642⟩, ⟨160, 3.2, 640⟩, ⟨110, 3.2, 640⟩, ⟨96, 3.2, 664⟩, ⟨128, 3.2, 668⟩] "Fight your way off the beach",
      .heat 3 1 "He called the police on you. Come home by the back roads.",
      .lose "Lose the police"] },
  { name := "BY CONTRADICTION", who := 3, act := 2, brief := "Borrow a patrol car and find Quill", at' := X 10 2 9.5 30, pay := 3000, steps := #[
      .talk 3 none #[(3, "I found Quill. She never left the telescope. She lives in the room under the Kernel."), (0, "The hill road is closed for everybody except the police."), (3, "Yes. So first we assume that you are the police.")],
      .take (X 9 2 5.2 45) 0 5 "Take the patrol car",
      .heat 3 3 "They noticed that the assumption is false.",
      .go ⟨50, 3.2, -436⟩ 12 "Reach the hill road" 0 true,
      .lose "Lose the police in the hills",
      .go ⟨90, 137.2, -1024⟩ 9 "Drive up to the telescope" 0 false,
      .talk 6 (some ⟨90, 137.2, -1034⟩) #[(6, "You drive like your mother. She helped me to build the Kernel."), (0, "Choice says that it will accept his axiom."), (6, "Only if the first proof is gone. It is the one page that contradicts him."),
        (6, "I hid it in the one place he never checks, his own safe at the docks."), (0, "That is either brilliant or terrible."), (6, "A tautology. Bring it to me before midnight.")]] },
  { name := "THE BIG PROOF", who := 1, act := 2, brief := "Everything you have proved so far", at' := X 8 4 12 (-30), pay := 10000, steps := #[
      .talk 1 none #[(1, "This is the last lemma. After it the city either stands or it does not."), (5, "Theo! Wait. I sold him the garage. I was in debt, and I was wrong."), (0, "Dani. How many guards are at the safe?"), (5, "Nine. And his own car is parked outside, with the key in it."), (1, "Then we have our hypothesis. Go.")],
      .clear #[X 12 6 14 30, X 12 6 (-14) 45, X 12 6 11 70, X 12 7 (-12) 25, X 12 7 13 40, X 12 7 (-13) 65, X 12 7 12 85, X 12 7 (-12) 95, X 12 6 12 95] "Take the safe from the gang",
      .take (X 12 7 5.2 50) pi 1 "Take Choice's car",
      .say 4 "That is my page, Mr. Ramos! I will chase you to the end of the city.",
      .wreck (X 11 6 1.9 40) pi 7 "Stop Mr. Choice",
      .heat 4 1 "The whole city is after you!",
      .go ⟨50, 3.2, -436⟩ 12 "Reach the hill road" 0 true,
      .lose "Lose the police in the hills",
      .go ⟨90, 137.2, -1024⟩ 9 "Take the proof to the telescope" 0 false,
      .talk 6 (some ⟨90, 137.2, -1034⟩) #[(6, "Give it to me. Now listen."), (6, "The Kernel reads the first proof. And it answers: accepted."), (6, "Now Choice's axiom. It answers: this declaration uses sorry."),
        (0, "So all of his certificates..."), (6, "Are only paper. Tomorrow the city must check its bridges again, one by one."), (0, "They will need a driver."), (6, "Yes. They will.")]] }]

def current (s : World) : Option (Job × Step) := do
  if s.job == 0 then none else
  let j ← list[s.job - 1]?
  let st ← j.steps[s.step]?
  return (j, st)

/-- add a line of dialogue behind those that are still waiting -/
def line (who : Nat) (text : String) : G Unit := modify fun s => { s with lines := s.lines.push (who, text), lineT := if s.lines.isEmpty then 0.0 else s.lineT }
/-- how long a line stays on the screen -/
def lineTime (t : String) : Float := 1.7 + 0.052 * t.length.toFloat

/-- show the lines one after the other -/
def speak (dt : Float) (skip : Bool) : G Unit := modify fun s =>
  match s.lines[0]? with
  | none => s
  | some (_, t) =>
    if s.lineT > lineTime t || skip && s.lineT > 0.25 then { s with lines := s.lines.eraseIdxIfInBounds 0, lineT := 0.0 } else { s with lineT := s.lineT + dt }

end Story

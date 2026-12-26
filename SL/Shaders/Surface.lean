import SL.Shaders.Common
/-!
# Surfaces

One vertex shader and one fragment shader write all solid objects into the geometry buffer. Every material is computed from its position in metres, so there are no image files.
-/
set_option linter.constructorNameAsVariable false
namespace Sh

/-! Material numbers, shared with the mesh builders in `SL.World.Mat`. -/
def mPlain : Nat := 0
def mRoad : Nat := 1
def mWalk : Nat := 2
def mFacade : Nat := 3
def mRoof : Nat := 4
def mGround : Nat := 5
def mShop : Nat := 6
def mGlyph : Nat := 7
def mGlow : Nat := 8
def mLeaf : Nat := 9
def mBark : Nat := 10
def mCorr : Nat := 12
def mConc : Nat := 14
def mBrick : Nat := 15
def mWood : Nat := 16
def mFence : Nat := 17
def mTile : Nat := 18
def mPaint : Nat := 20
def mGlass : Nat := 21
def mRubber : Nat := 22
def mChrome : Nat := 23
def mHead : Nat := 24
def mTail : Nat := 25
def mDark : Nat := 26
def mSiren : Nat := 27
def mPlate : Nat := 28
def mSkin : Nat := 30

def aPos := attr 0 .v3 "aPos"
def aNrm := attr 1 .v4 "aNrm"
def aUV := attr 2 .v2 "aUV"
def aCol := attr 3 .v4 "aCol"
def aMat : E .v4 := { s := "vec4(aMat)", d := #[.mk "aMat" "layout(location=4) in uvec4 aMat;\n" #[]] }
def iR0 := attr 5 .v4 "iR0"
def iR1 := attr 6 .v4 "iR1"
def iR2 := attr 7 .v4 "iR2"
def iP0 := attr 8 .v4 "iP0"
def iP1 := attr 9 .v4 "iP1"
def iP2 := attr 10 .v4 "iP2"
def iCol := attr 11 .v4 "iCol"
def iPar := attr 12 .v4 "iPar"

inductive Kind | static | inst | plant | ped
  deriving BEq

def tBones : E .s2 := samp "tBones"
def bonePt : Fn3 .f .f .v4 .v3 := fn3 "bonePt" fun row k p => do
  let c ← v <| ivec2 (vec2 (k * 3.0) row)
  return vec3 (dot (fetch tBones c) p) (dot (fetch tBones (c + (⟨"ivec2(1,0)", #[]⟩ : E .iv2))) p) (dot (fetch tBones (c + (⟨"ivec2(2,0)", #[]⟩ : E .iv2))) p)

/-- Object space to world space for each kind of mesh. Returns position, normal and previous position. -/
def place (k : Kind) : Sh (E .v3 × E .v3 × E .v3) := do
  match k with
  | .static => return (aPos, aNrm.xyz, aPos)
  | .inst | .plant => do
    let p ← v aPos
    let n ← v aNrm.xyz
    if k == .inst then
      -- dents: crumple the shell where damage has been taken
      iff (iPar.x >. 0.01 &&. (aMat.x <. 28 &&. aMat.x >. 19.5)) do
        let k ← v <| noise3 (p * 2.3 + iPar.w * 17.0) - 0.5
        let k2 ← v <| noise3 (p.zxy * 5.1 + iPar.w * 9.0) - 0.5
        p +≔ (n * (-0.22) + vec3 0.05 (-0.08) 0.05) * (iPar.x * smooth 0.02 0.4 (k + k2 * 0.5))
        n ≔ normalize (n + vec3 k k2 (k - k2) * (iPar.x * 1.1))
    else
      let ph ← v <| dot iR0.xy (vec2 13.1 7.7) + iR0.w * 0.3 + iR2.w * 0.2
      let sway ← v <| aCol.w * (0.35 + rain * 0.8)
      p.x +≔ (sin (time * 1.3 + ph) * 0.09 + sin (time * 3.7 + p.y * 1.7 + ph) * 0.03) * sway
      p.z +≔ (cos (time * 1.1 + ph * 1.3) * 0.07 + sin (time * 4.3 + p.x * 2.1 + ph) * 0.03) * sway
    let q ← v <| v3w p 1
    let w ← v <| vec3 (dot iR0 q) (dot iR1 q) (dot iR2 q)
    let nn ← v <| vec3 (dot iR0.xyz n) (dot iR1.xyz n) (dot iR2.xyz n)
    let pr ← v (if k == .inst then vec3 (dot iP0 q) (dot iP1 q) (dot iP2 q) else w)
    return (w, nn, pr)
  | .ped => do
    let row ← v iPar.x
    let q ← v <| v3w aPos 1
    let jaw ← v <| smooth 1.617 1.59 aPos.y * smooth 1.535 1.575 aPos.y * smooth 0.0 0.07 aPos.z
    let mouth ← v <| smooth 0.036 0.009 (abs aPos.x) * smooth 0.022 0.006 (abs (aPos.y - 1.611)) * smooth 0.04 0.079 aPos.z
    q.y -≔ 0.011 * iR0.x * jaw
    q.x -≔ 0.21 * aPos.x * mouth * iR0.y
    q.z +≔ 0.005 * mouth * iR0.y - 0.003 * jaw * iR0.x
    let smile ← v (smooth 0.019 0.0 (length (vec2 (abs aPos.x - 0.024) (aPos.y - 1.612))) * smooth 0.032 0.068 aPos.z)
    q.y +≔ smile * (0.003 * iR1.y + 0.001 * iR2.y)
    -- Curl the fingertips into the palms. The little finger closes
    -- more than the index finger. Keep the wrist and the thumb anchored.
    let finger ← v (smooth 0.839 0.759 aPos.y * smooth 0.209 0.246 (abs aPos.x) * smooth 0.71 0.751 aPos.y)
    let side ← v (sel (aPos.x >. 0) (1 : E .f) (-1))
    let curl ← v (finger * (0.95 - 5.0 * aPos.z) * sel (aPos.x >. 0) iR0.z iR1.z)
    q.x -≔ side * 0.051 * curl
    q.y +≔ 0.064 * curl * curl
    -- Let the tips of the loose locks trail the head.
    let ends ← v (smooth 1.711 1.575 aPos.y * smooth 1.52 1.59 aPos.y * (1 - step 0.5 (abs (aMat.x - 14.0))))
    q.x +≔ ends * (0.004 * sin (time * 3.7 + 31.0 * aPos.y + iR1.x) + 0.004 * iR1.y)
    let nq ← v <| v3w aNrm.xyz 0
    let wt ← v <| aMat.w / 255.0
    let w ← v <| mix (bonePt row aMat.y q) (bonePt row aMat.z q) wt
    let nn ← v <| mix (bonePt row aMat.y nq) (bonePt row aMat.z nq) wt
    return (w, nn, w - iPar.yzw)

def surfVS (k : Kind) : Sh Unit := do
  let (w, n, pw) ← place k
  vOut .v3 "vW" ≔ w
  vOut .v3 "vN" ≔ n
  vOut .v2 "vUV" ≔ aUV
  vOut .v4 "vCol" ≔ aCol
  fOut .v4 "vMat" ≔ aMat
  if k != .static then
    fOut .v4 "vICol" ≔ iCol
    fOut .v4 "vIPar" ≔ iPar
  if k == .ped then
    fOut .v3 "vExpression" ≔ vec3 iR0.y iR1.y iR2.y
    fOut .v3 "vAct" ≔ vec3 iR0.x iR1.x iR2.x
  if k == .inst || k == .ped then vOut .v3 "vLoc" ≔ aPos
  let c ← v <| uVP * v3w w 1
  glPosition ≔ c
  vOut .v3 "vPrev" ≔ (sw "xyw" (uPrevVP * v3w pw 1) : E .v3)
  vOut .v3 "vCur" ≔ (sw "xyw" (uVPn * v3w w 1) : E .v3)

def vW := vIn .v3 "vW"
def vN := vIn .v3 "vN"
def vUV := vIn .v2 "vUV"
def vCol := vIn .v4 "vCol"
def vMat := fIn .v4 "vMat"
def vICol := fIn .v4 "vICol"
def vIPar := fIn .v4 "vIPar"
def vLoc := vIn .v3 "vLoc"
def tFont : E .s2 := samp "tFont"

/-- Edge of a stripe that stays smooth at any distance. -/
def aaStep : Fn2 .f .f .f := fn2 "aaStep" fun e x => do
  let w ← v <| fwidth x * 0.75 + 0.00001
  return smooth (e - w) (e + w) x
/-- 1 inside the interval (a, b) of x -/
def band : Fn3 .f .f .f .f := fn3 "band" fun a b x => do
  let w ← v <| fwidth x * 0.75 + 0.00001
  return smooth (a - w) (a + w) x - smooth (b - w) (b + w) x
/-- 1 on lines of width w around whole numbers, for a coordinate p, with averaging far away -/
def lineAt : Fn2 .f .f .f := fn2 "lineAt" fun w p => do
  let fw ← v <| fwidth p + 0.00001
  let d ← v <| abs (fract (p - 0.5) - 0.5)
  return mix (smooth (w * 0.5 + fw) (w * 0.5) d) w (sat (fw * 1.6 - 0.3))

/-- Colour and light of a room seen through a window, by intersecting the view ray with the six walls. -/
def room (p : E .v2) (size : E .v3) (rd : E .v3) (h : E .f) (lit : E .f) : Sh (E .v3) := do
  let tx ← v <| (sel (rd.x >. 0) (size.x - p.x) (-p.x)) / (sel (abs rd.x <. 0.0001) 0.0001 rd.x)
  let ty ← v <| (sel (rd.y >. 0) (size.y - p.y) (-p.y)) / (sel (abs rd.y <. 0.0001) 0.0001 rd.y)
  let tz ← v <| size.z / max rd.z 0.02
  let t ← v <| min tz (min tx ty)
  let q ← v <| v2z p 0 + rd * t
  let base ← v <| mix (vec3 0.62 0.55 0.46) (mix (vec3 0.42 0.5 0.56) (vec3 0.66 0.62 0.58) (fract (h * 7.0))) (fract (h * 3.0))
  let c ← v base
  -- floor, ceiling with a light panel, back wall with a door or a picture
  ifel (ty <. min tx tz) (do
    ifel (rd.y >. 0) (do
      let pn ← v <| step (abs (q.x / size.x - 0.5)) 0.22 * step (abs (q.z / size.z - 0.4)) 0.12
      c ≔ base * 0.8 + pn * lit * 5.0) (c ≔ mix (vec3 0.24 0.17 0.11) (vec3 0.2 0.2 0.22) (step 0.5 (fract (h * 11.0)))))
    (iff (tz <. tx) do
      let u ← v <| vec2 (q.x / size.x) (q.y / size.y)
      let a ← v <| step (abs (u.x - 0.25 - 0.5 * fract (h * 5.0))) 0.11 * step (abs (u.y - 0.55)) 0.16
      c ≔ mix c (vec3 (fract (h * 19.0)) (fract (h * 23.0)) (fract (h * 29.0)) * 0.7) a)
  -- Cove lights, a skirting strip and shadows in the room corners.
  let wall ← v (step 0.001 q.y * step 0.001 (size.y - q.y))
  let cove ← v (smooth 0.42 0.02 (size.y - q.y))
  let corner ← v (min (min q.x (size.x - q.x)) (size.z - q.z))
  c *≔ mix (0.54 + 0.46 * smooth 0.0 0.7 corner) (0.14 + 0.82 * smooth 0.04 0.58 q.y) wall
  c +≔ vec3 0.67 0.84 1 * (wall * cove * lit * 0.8)
  -- furniture blocks as darker shapes along the floor
  let fz ← v <| (size.z * 0.55) / max rd.z 0.02
  iff (fz <. t) do
    let f ← v <| p + rd.xy * fz
    -- Desks and displays on a plane set back from the glass.
    let desk ← v (fract (f.x / 2.1 + h))
    let screen ← v (band 0.31 0.73 desk * band 0.92 1.44 f.y)
    let wood ← v (max (band 0.0 0.82 f.y) (band 0.49 0.55 desk * band 0.8 1.0 f.y))
    c ≔ mix c (base * 0.16) (wood * band 0.05 0.98 desk)
    c ≔ mix c (vec3 0.06 0.17 0.29 * (0.1 + step 0.46 h * 2.5)) screen
    let hgt ← v <| 0.55 + 0.7 * step 0.6 (hash21 (vec2 (floor (f.x / 0.8)) (h * 91.0)))
    iff (f.y <. hgt * step 0.35 (hash21 (vec2 (floor (f.x / 0.8)) (h * 37.0)))) do c ≔ vec3 0.16 0.12 0.1 * (0.6 + fract (h * 13.0))
  let warm ← v <| mix (vec3 1 0.72 0.42) (vec3 0.78 0.9 1) (step 0.6 (fract (h * 31.0)))
  let fall ← v <| 1.0 / (1.0 + 0.09 * q.z * q.z)
  return c * (warm * (lit * 1.25) + ambCol * 0.16 * fall)

structure Surf where
  alb : E .v3
  rough : E .f
  metal : E .f
  n : E .v3
  emi : E .v3
  trans : E .f

/-- Tilt the normal by the slope of a height field, given its value at this pixel. -/
def bump : Fn3 .v3 .f .v3 .v3 := fn3 "bump" fun n h w => do
  let dx ← v <| dFdx w
  let dy ← v <| dFdy w
  let r1 ← v <| cross dy n
  let r2 ← v <| cross n dx
  let det ← v <| dot dx r1
  let g ← v <| (r1 * dFdx h + r2 * dFdy h) * sign det
  return normalize (abs det * n - g)

def facade (s : Surf) (V : E .v3) (dist : E .f) : Sh Unit := do
  let style ← v vMat.y
  let seed ← v <| vMat.z / 255.0
  let m ← v vUV
  let T ← v <| normalize (cross (vec3 0 1 0) s.n + 0.00001)
  -- cell size, window size, recess and glass tint of each style
  let is (k : Nat) : E .b := eq style (lit .f k.toFloat)
  let pick (a : List Float) : E .f := a.zipIdx.foldr (fun (x, i) (e : E .f) => sel (is i) (lit .f x) e) (0 : E .f)
  let cw ← v <| pick [1.6, 3.2, 2.9, 1.5, 3.6, 3.8, 6.0, 1.2]
  let ch ← v <| pick [3.7, 3.4, 3.2, 3.6, 3.3, 3.0, 5.5, 3.8]
  let ww ← v <| pick [0.95, 0.52, 0.46, 0.99, 0.58, 0.36, 0.7, 0.62]
  let wh ← v <| pick [0.93, 0.56, 0.58, 0.56, 0.56, 0.44, 0.22, 0.97]
  let c ← v <| vec2 (m.x / cw) (m.y / ch)
  let id ← v <| floor c
  let f ← v <| fract c
  let far ← v <| smooth 0.35 1.1 (max (fwidth c.x) (fwidth c.y))
  let yo ← v <| pick [0.0, 0.04, 0.05, 0.08, 0.02, 0.06, 0.3, 0.0]
  let win ← v <| band (0.5 - ww * 0.5) (0.5 + ww * 0.5) f.x * band (0.5 + yo - wh * 0.5) (0.5 + yo + wh * 0.5) f.y
  let win0 ← v <| mix win (ww * wh) far
  let wall ← v <| s.alb * (0.86 + 0.22 * fbm2 (m * 0.35 + seed * 40.0))
  let hgt ← v (0 : E .f)
  -- streaks of dirt below the sills
  wall *≔ 1.0 - 0.16 * smooth 0.45 0.9 (noise2 (vec2 (m.x * 2.1) (m.y * 0.12 + seed * 9.0)))
  iff (is 2) do
    let row ← v <| m.y / 0.085
    let br ← v <| vec2 (m.x / 0.24 + 0.5 * mod (floor row) 2) row
    let mort ← v <| max (lineAt 0.05 br.x) (lineAt 0.14 br.y)
    wall ≔ mix (wall * (0.8 + 0.45 * hash21 (floor br))) (vec3 0.5 0.47 0.43) (mort * 0.75)
    hgt ≔ -mort * 0.006
  iff (is 5) do
    let l ← v <| fract (m.y / 0.19)
    wall *≔ 0.78 + 0.26 * smooth 0 0.2 l
    hgt ≔ (1.0 - l) * 0.014
  iff (is 6) do
    hgt ≔ sin (m.x * 20.0) * 0.03 * (1.0 - far)
    wall *≔ 0.86 + 0.14 * sin (m.x * 20.0) * (1.0 - far)
    wall ≔ mix wall (vec3 0.3 0.14 0.07) (smooth 0.6 0.85 (fbm2 (m * vec2 0.9 0.25 + seed * 31.0)) * 0.6)
  iff (is 4) do
    -- painted bands and thin balcony rails of the beach hotels
    let bnd ← v <| band 0.86 0.95 f.y
    wall ≔ mix wall (vec3 0.93 0.92 0.88) (bnd * 0.8)
    hgt ≔ bnd * 0.03
  iff (is 1) do
    let j ← v <| max (lineAt 0.012 c.x) (lineAt 0.012 c.y)
    wall *≔ 1.0 - 0.35 * j
    hgt ≔ -j * 0.01
  iff (is 7) do hgt ≔ band 0.0 0.2 f.x * 0.12
  -- the frame around the glass
  let e ← v <| vec2 (abs (f.x - 0.5) / (ww * 0.5)) (abs (f.y - 0.5 - yo) / (wh * 0.5))
  let bars ← v <| max (smooth 0.9 0.93 e.x) (smooth 0.92 0.95 e.y)
  let mull ← v <| sel (is 1 ||. (is 2 ||. is 5)) (max (band 0.485 0.515 f.x) (band (0.49 + yo) (0.52 + yo) f.y)) 0
  let frame ← v <| max bars mull * win * (1.0 - far)
  let glass ← v <| win0 * (1.0 - frame)
  let h ← v <| hash21 (id + seed * 171.0)
  let emi ← v (0 : E .v3)
  let gN ← v s.n
  iff (glass >. 0.01) do
    let tw ← v <| is 0 ||. (is 3 ||. is 7)
    let on ← v <| step (1.0 - sel tw 0.42 0.36) (hash21 (vec2 (sel tw (floor (id.x / 4.0)) id.x) (id.y + seed * 77.0))) * smooth 0.15 0.55 night
    let rd ← v <| vec3 (dot (-V) T) (-V.y) (max (dot V s.n) 0.03)
    let inn ← v (0 : E .v3)
    ifel (dist <. 260 &&. (far <. 0.95)) (do
      -- Four adjacent panes share a single open-plan office.
      let span ← v (sel tw (4 : E .f) 1)
      let cell ← v (vec2 (floor (id.x / span)) id.y)
      let r ← room (vec2 (mod c.x span * cw) (f.y * ch)) (vec3 (span * cw) ch (sel tw 7.0 4.2)) rd (hash21 (cell + seed * 171.0)) on
      inn ≔ r) (inn ≔ (vec3 1 0.8 0.56 * (on * 0.62) + ambCol * 0.05))
    -- blinds and curtains
    let bl ← v <| step (1.0 - 0.75 * fract (h * 41.0) * step 0.45 (fract (h * 17.0))) f.y
    let slat ← v (0.76 + 0.24 * sin (m.y * 61.0) * smooth 50 12 dist)
    inn ≔ mix inn (vec3 0.7 0.66 0.58 * (ambCol * 0.22 + on * 0.55) * slat) (bl * 0.84)
    inn *≔ 1.0 - 0.32 * smooth 0.63 0.98 (max e.x e.y)
    let temperature ← v (hash21 (vec2 (floor (id.x / 4.0)) (id.y + seed * 41.0)))
    let lamp ← v (mix (vec3 1.35 0.68 0.32) (vec3 0.52 0.99 1.38) (smooth 0.48 0.87 temperature))
    emi ≔ inn * glass * mix (vec3 0.74 0.88 1) (lamp * (0.54 + 0.8 * h)) on
    -- each pane leans a little, which breaks up the reflection
    gN ≔ normalize (s.n + (T * (h - 0.5) + vec3 0 1 0 * (fract (h * 7.3) - 0.5)) * 0.022)
  let tint ← v <| mix (vec3 0.1 0.12 0.14) (mix (vec3 0.095 0.26 0.35) (vec3 0.42 0.36 0.28) (step 0.7 (fract (seed * 13.0)))) (toF (sel (is 0 ||. (is 3 ||. is 7)) (1 : E .f) 0))
  s.n ≔ normalize (mix (bump s.n (hgt - 0.05 * win * (1.0 - far)) vW) gN glass)
  s.alb ≔ mix (mix wall (vec3 0.16 0.16 0.17) frame) tint glass
  s.rough ≔ mix (0.82 : E .f) 0.06 glass
  s.metal ≔ glass
  s.emi ≔ emi

def road (s : Surf) (dist : E .f) : Sh Unit := do
  let m ← v vUV
  let kind ← v vMat.z
  let hw ← v <| vMat.y / 10.0
  let w ← v vW.xz
  let g ← v <| fbm2 (w * 0.6)
  let grain ← v <| noise2 (w * 38.0) * smooth 60 5 dist
  let a ← v <| vec3 0.046 0.050 0.059 * (0.75 + 0.5 * g + 0.4 * (grain - 0.5))
  -- darker wheel tracks, patches and cracks
  let lane ← v <| fract (abs m.x / 3.5)
  a *≔ 1.0 - 0.18 * (band 0.18 0.34 lane + band 0.66 0.82 lane) * step kind 1.5
  let patch' ← v <| step 0.83 (noise2 (w * 0.13 + 7.0))
  a *≔ 1.0 - 0.22 * patch'
  let cr ← v <| abs (noise2 (w * 0.8) - 0.5) + abs (noise2 (w * 2.7 + 3.0) - 0.5) * 0.4
  a *≔ 1.0 - 0.55 * smooth 0.03 0.0 cr * smooth 90 20 dist
  let wear ← v <| 0.55 + 0.45 * smooth 0.25 0.6 (fbm2 (w * 1.7))
  let white ← v (0 : E .f)
  let yel ← v (0 : E .f)
  iff (kind ==. 1) do
    yel ≔ band 0.10 0.22 (abs m.x)
    let dash ← v <| band 0.0 0.33 (fract (m.y / 9.0))
    white ≔ band 3.44 3.56 (abs m.x) * dash * step 6.5 hw + band (hw - 0.5) (hw - 0.38) (abs m.x)
  iff (kind ==. 2) do
    -- zebra crossing with a stop line
    let z ← v <| band 0.8 3.6 m.y
    white ≔ z * band 0.25 0.75 (fract (m.x / 1.1)) * step (abs m.x) (hw - 0.4) + band 4.5 4.95 m.y * step m.x (-0.2)
    yel ≔ band 0.10 0.22 (abs m.x) * step 5.0 m.y
  iff (kind ==. 4) do
    let dash ← v <| band 0.0 0.33 (fract (m.y / 12.0))
    white ≔ band 3.62 3.78 (abs m.x) * dash + band (hw - 0.75) (hw - 0.6) (abs m.x)
    yel ≔ band 0.08 0.2 (abs m.x)
  iff (kind ==. 5) do white ≔ lineAt 0.045 (m.x / 2.8) * step (fract (m.y / 11.0)) 0.46
  iff (kind ==. 6) do
    -- runway
    white ≔ band 0.0 0.5 (abs m.x) * band 0 0.6 (fract (m.y / 50.0)) + band (hw - 1.6) (hw - 0.8) (abs m.x)
    a ≔ a * 1.25
  -- Drain channels and slotted covers follow the edge of each city street.
  iff (kind ==. 1) do
    let edge ← v (hw - abs m.x)
    let gutter ← v (band 0 0.33 edge)
    let slot ← v (mod (m.y + 6.0) 18.0)
    let drain ← v (band 0.035 0.32 edge * band 0.0 0.7 slot)
    a ≔ mix a (vec3 0.16 0.155 0.15 * (0.54 + grain * 0.7)) gutter
    a ≔ mix a (vec3 0.038 0.04 0.046 * (1.0 - 0.85 * lineAt 0.6 (slot * 15.0))) drain
    a *≔ 0.62 + 0.38 * smooth 0.0 0.64 edge
    -- Recessed utility covers in the inner lane
    let r ← v (length (vec2 (m.x - 2.45) (mod (m.y + 14.0) 38.0 - 19.0)))
    let iron ← v (0.033 + 0.018 * lineAt 0.23 (r * 16.0) + 0.024 * band 0.29 0.32 r)
    a ≔ mix a (vec3 0.85 0.97 1.0 * iron) (1.0 - aaStep 0.35 r)
  a ≔ mix a (vec3 0.62 0.62 0.6) (sat white * wear)
  a ≔ mix a (vec3 0.6 0.4 0.06) (sat yel * wear)
  s.alb ≔ a
  let rr ← v <| 0.69 + 0.19 * (g - 0.5) - 0.16 * sat (white + yel)
  -- puddles collect where the ground noise is low
  let hollow ← v (fbm2 (w * 0.16 + 11.0))
  -- A little sheen remains in worn patches after dark.
  let pud ← v <| max (smooth 0.64 0.38 hollow * wet) (smooth 0.49 0.32 hollow * night * 0.82)
  s.rough ≔ mix (mix rr 0.31 wet) 0.065 pud
  s.alb *≔ 1.0 - 0.45 * wet
  let rip ← v (vec2 0 0)
  iff (rain >. 0.01 &&. (dist <. 28.0)) do
    -- Each cell has its own impact time and centre. The ring dies before
    -- reaching the cell boundary, leaving a quiet interval between drops.
    let field ← v (w * 1.35)
    let cell ← v (floor field)
    let phase ← v (fract (time * 1.45 + hash21 cell))
    let delta ← v (fract field - 0.5 - (hash22 cell - 0.5) * 0.38)
    let radius ← v (length delta)
    let wave ← v (radius - 0.42 * phase)
    let amp ← v (sin (92.0 * wave) * smooth 0.095 0.01 (abs wave) * smooth 0.3 0.21 radius)
    rip ≔ delta / max 0.01 radius * (amp * 0.043 * rain * smooth 28 8 dist)
  s.n ≔ normalize (mix (bump s.n (grain * 0.0025 * smooth 30 3 dist) vW) (vec3 rip.x 1 rip.y) pud)

def ground (s : Surf) (dist : E .f) : Sh Unit := do
  let w ← v vW.xz
  let slope ← v <| 1.0 - s.n.y
  let n1 ← v <| fbm2 (w * 0.045)
  let n2 ← v <| fbm2 (w * 1.3)
  let fine ← v <| noise2 (w * 14.0) * smooth 80 6 dist
  let blade ← v <| noise2 (vec2 (w.x * 40.0) (w.y * 9.0)) * smooth 26 3 dist
  let grass ← v <| mix (vec3 0.045 0.115 0.02) (vec3 0.105 0.165 0.034) (smooth 0.3 0.7 n1) * (0.62 + 0.5 * n2 + 0.35 * fine + 0.5 * blade)
  let dry ← v <| vec3 0.30 0.245 0.14 * (0.7 + 0.6 * n2)
  let rock ← v <| vec3 0.27 0.235 0.2 * (0.45 + 0.6 * noise2 (vec2 (w.x * 0.4 + w.y * 0.3) (vW.y * 1.1)) + 0.5 * n2)
  let sand ← v <| vec3 0.66 0.55 0.385 * (0.84 + 0.14 * n2 + 0.12 * fine)
  let hills ← v <| smooth 9 40 vW.y
  let c ← v <| mix grass dry (hills * smooth 0.3 0.62 (n1 + 0.2 * n2))
  c ≔ mix c rock (smooth 0.18 0.34 (slope + (n2 - 0.5) * 0.12))
  -- Terrain encodes the beach in red. Lawn meshes carry a full RGB tint.
  let lawn ← v (step 0.1 vCol.y)
  let sd ← v <| max (smooth 3.1 2.2 (vW.y + (n2 - 0.5) * 0.8)) vCol.x * (1.0 - lawn)
  let mow ← v (sin (w.x * 0.88 + w.y * 0.36))
  c ≔ mix c (grass * vec3 0.69 0.99 1.36 * (0.9 + 0.08 * mow)) lawn
  c ≔ mix c sand sd
  -- wet sand by the shore
  let shore ← v <| smooth 0.9 0.15 vW.y
  s.alb ≔ c * (1.0 - 0.45 * shore) * (1.0 - 0.3 * wet)
  s.rough ≔ mix (0.95 : E .f) 0.35 (max shore (wet * 0.5))
  s.trans ≔ (1.0 - sd) * 0.35
  let hh ← v <| (n2 * 0.045 + fine * 0.007 + blade * 0.006) * smooth 120 10 dist + sd * 0.012 * sin (w.x * 3.0 + w.y * 7.0 + n2 * 9.0) * smooth 50 6 dist
  s.n ≔ bump s.n hh vW

def shop (s : Surf) (V : E .v3) : Sh Unit := do
  -- shop fronts: wide panes, a door, a lit room full of shelves
  let seed ← v <| vMat.z / 255.0
  let m ← v vUV
  let T ← v <| normalize (cross (vec3 0 1 0) s.n + 0.00001)
  let W ← v (4.2 : E .f)
  let id ← v <| floor (m.x / W)
  let f ← v <| fract (m.x / W)
  let h ← v <| hash21 (vec2 id (seed * 91.0))
  let door ← v <| step 0.72 h * step (abs (f - 0.5)) 0.16
  let pane ← v <| band 0.04 0.96 f * band 0.45 3.15 m.y
  pane ≔ mix pane (band 0.36 0.64 f * band 0.05 2.6 m.y + band 0.04 0.32 f * band 0.45 3.15 m.y + band 0.68 0.96 f * band 0.45 3.15 m.y) (step 0.72 h)
  pane *≔ 1.0 - band 0.495 0.505 f
  let openS ← v <| step 0.25 (fract (h * 9.0 + seed * 3.0))
  let rd ← v <| vec3 (dot (-V) T) (-V.y) (max (dot V s.n) 0.03)
  let r ← room (vec2 (f * W) m.y) (vec3 W 3.6 6.0) rd (fract (h * 3.0 + seed)) (openS * (0.25 + 0.75 * night))
  -- shelves with coloured goods
  let tS ← v <| 2.2 / rd.z
  let q ← v <| vec2 (f * W) m.y + rd.xy * tS
  let sh ← v <| step 0.3 (fract (q.y / 0.55)) * step 0.4 (hash21 (vec2 (floor (q.x / 0.9)) (seed * 13.0 + id))) * step q.y 1.9 * step 0.1 q.y
  let goods ← v <| hash22 (vec2 (floor (q.x / 0.16)) (floor (q.y / 0.55) + id * 7.0))
  let inn ← v <| mix r (vec3 goods.x (0.3 + 0.5 * goods.y) (1.0 - goods.x * 0.8) * (0.08 + openS * (0.2 + 0.75 * night))) (sh * 0.9)
  let _ := door
  s.emi ≔ inn * pane
  s.alb ≔ mix (s.alb * (0.9 + 0.2 * noise2 (m * 3.0))) (vec3 0.06 0.07 0.08) pane
  s.rough ≔ mix (0.7 : E .f) 0.05 pane
  s.metal ≔ pane

-- this one function holds every surface, so it needs more elaboration time than the default
set_option maxHeartbeats 1200000 in
/-- LED artwork in panel coordinates. City advertising has its own palette,
animation and silhouette. The text is real geometry just in front of this surface. -/
def display (s : Surf) : Sh Unit := do
  let uv ← v vUV
  let p ← v ((uv - vec2 0.5 0.646) * vec2 1 1.64)
  let rad ← v (length p)
  let t ← v (time * 0.64 + vMat.z)
  let col ← v (s.alb * (0.06 + 0.28 * uv.y) + vec3 0.008 0.006 0.035)
  let halo ← v (exp ((-4.5) * rad))
  let ink ← v (vec3 0.008 0.012 0.047)
  let bright ← v (vec3 1 0.79 0.41)
  col +≔ s.alb * halo
  ifel (vMat.y <. 0.5) (do
    -- A striped sun behind a moving equaliser.
    let disk ← v (smooth 0.372 0.362 rad * (1.0 - lineAt 0.16 (p.y * 14.0)))
    col ≔ mix col (mix (vec3 1 0.032 0.18) bright (sat (p.y * 1.8 + 0.53))) disk
    let k ← v (floor (uv.x * 26.0))
    let eq ← v (0.105 + 0.09 * sin (t * 2.3 + k * 7.8) + 0.07 * sin (t * 4.0 + k * 1.8))
    let bars ← v (band (-0.409) (eq - 0.37) p.y * band 0.12 0.88 (fract (uv.x * 26.0)))
    col ≔ mix col ink bars) do
  ifel (vMat.y <. 1.5) (do
    -- Offset orbital paths and a bright planet.
    let q ← v (vec2 (p.x + p.y * 0.65) (p.y - p.x * 0.65))
    let orbit ← v (length (q * vec2 0.57 1.96))
    col ≔ mix col (mix (vec3 0.05 0.18 0.43) (vec3 0.14 1 0.96) (sat (0.5 + p.x + p.y))) (smooth 0.321 0.31 rad)
    col ≔ mix col bright (band 0.27 0.306 orbit)
    let dotPos ← v (vec2 (cos t * 0.5) (sin t * 0.147))
    col +≔ bright * smooth 0.069 0.048 (length (q - dotPos))) do
  ifel (vMat.y <. 2.5) (do
    -- Citrus cross section, seeds and rays.
    let a ← v (atan2 p.x p.y / 6.28318 + t * 0.012)
    let rind ← v (band 0.301 0.34 rad + band 0.01 0.3 rad * lineAt 0.065 (a * 9.0))
    col ≔ mix col (vec3 1 0.19 0.003) (smooth 0.31 0.299 rad)
    col ≔ mix col bright (sat rind)
    col +≔ s.alb * band 0.37 0.49 rad * lineAt 0.11 (a * 24.0)) do
    let q ← v (vec2 (abs p.x) p.y)
    let triangle ← v (max (q.x * 0.87 + q.y * 0.5) (-q.y))
    let wave ← v (fract (triangle * 9.0 - t * 0.36))
    col +≔ s.alb * band 0.1 0.86 wave * smooth 0.32 0.18 triangle
    col +≔ vec3 0.94 0.45 0.71 * band 0.19 0.206 triangle
  col ≔ mix ink col (smooth 0.31 0.42 uv.y)
  let raster ← v (1.0 - lineAt 0.20 (uv.y * 240.0))
  s.alb ≔ col * 0.19
  s.emi ≔ col * (1.13 + 0.56 * night) * raster
  s.rough ≔ (0.28 : E .f)

set_option maxHeartbeats 800000 in
def personMaterial (s : Surf) (V : E .v3) (dist : E .f) (n0 : E .v3) : Sh Unit := do
    -- iCol packs four colours: skin, top, bottom and hair or shoes
    let act := fIn .v3 "vAct"
    let expr := fIn .v3 "vExpression"
    let r0 ← v vMat.x
    let bone ← v vMat.y
    let unpack (x : E .f) : E .v3 := vec3 (floor (x / 65536.0)) (floor (mod x 65536 / 256.0)) (mod x 256) / 255.0
    let L ← v vLoc
    let ax ← v <| abs L.x
    let is' (n : Nat) : E .b := abs (r0 - lit .f n.toFloat) <. 0.5
    -- each kind of surface as a mask, taken from the mesh first
    let fem ← v <| sel (is' 8) (1 : E .f) 0
    let skin ← v <| sel (is' 0 ||. is' 8) (1 : E .f) 0
    let hair ← v <| sel (is' 3) (1 : E .f) 0
    let shoe ← v <| sel (is' 4) (1 : E .f) 0
    let gear ← v <| sel (is' 5) (1 : E .f) 0
    let pants ← v <| sel (is' 2) (1 : E .f) 0
    let suit ← v <| sel (is' 7) (1 : E .f) 0
    let shirt ← v <| sel (is' 1 ||. (is' 7 ||. (is' 9 ||. is' 10))) (1 : E .f) 0
    let hn ← v <| noise3 (L * vec3 130 24 130)
    let fine ← v <| smooth 9.0 1.5 dist
    -- then the edges are drawn again for every pixel
    iff (L.y >. 1.52 &&. (gear <. 0.5)) do
      let front ← v <| smooth (-0.035) 0.045 L.z
      let line ← v <| mix (1.585 : E .f) (1.742 - ax * ax * 5.0) front + (hn - 0.5) * 0.012
      -- in front of the ears the hair ends above the cheek
      line ≔ max line (sel (L.z >. (-0.012) &&. (ax >. 0.05)) (1.690 : E .f) 0)
      let up ← v <| smooth (-0.0025) 0.0025 (L.y - line)
      let beard ← v <| sel (hair >. 0.5 &&. (L.y <. 1.66 &&. (L.z >. (-0.005)))) (1 : E .f) 0
      let long ← v <| sel (hair >. 0.5 &&. (L.z <. 0.012)) (1 : E .f) 0
      hair ≔ max (max up long) (beard * (1.0 - smooth 0.012 0.008 (abs (L.y - 1.610)) * smooth 0.024 0.020 ax))
      skin ≔ 1.0 - hair
      shirt ≔ (0 : E .f)
    iff (bone <. 2.5 &&. (L.y >. 1.42 &&. (L.y <. 1.52 &&. (hair <. 0.5 &&. (gear <. 0.5))))) do
      let c ← v <| smooth (-0.002) 0.002 (1.508 + ax * 0.10 - smooth 0.0 0.06 L.z * 0.030 - L.y)
      shirt ≔ c
      skin ≔ 1.0 - c
    iff ((is' 1 ||. is' 2) &&. (L.y <. 1.06 &&. (L.y >. 0.80 &&. (ax <. 0.215)))) do
      shirt ≔ smooth (-0.0015) 0.0015 (L.y - 0.945)
      pants ≔ 1.0 - shirt
    iff ((is' 0 ||. (is' 8 ||. (is' 1 ||. is' 9))) &&. (bone >. 2.5 &&. (bone <. 6.5 &&. (L.y >. 0.95 &&. (ax >. 0.15))))) do
      shirt ≔ smooth (-0.0015) 0.0015 (L.y - 1.238)
      skin ≔ 1.0 - shirt
    iff (is' 10 &&. (L.y <. 0.95 &&. (ax >. 0.18))) do
      shirt ≔ smooth (-0.0015) 0.0015 (L.y - 0.900)
      skin ≔ 1.0 - shirt
    let sk ← v <| unpack vICol.x
    sk ≔ sk * sk
    let tp ← v <| unpack (abs vICol.y)
    let id ← v <| fract (vICol.y * 0.0137 + vICol.z * 0.0071)
    tp ≔ tp * tp
    let lg ← v <| unpack vICol.z
    lg ≔ lg * lg
    let hr ← v <| unpack vICol.w
    hr ≔ hr * hr
    -- skin: warmer where blood is close to the surface
    let warm ← v <| smooth 0.035 0.0 (length (vec2 (ax - 0.040) (L.y - 1.648))) * step 0.03 L.z + smooth 0.022 0.0 (length (L - vec3 0 1.646 0.10)) + 0.6 * smooth 0.80 0.76 L.y
    let skinC ← v <| sk * (0.92 + 0.16 * noise3 (L * 38.0)) * mix (1 : E .v3) (vec3 1.10 0.80 0.76) (warm * 0.35)
    -- cloth: plain, striped, checked or with a print, chosen by the colours
    let cloth ← v tp
    iff (r0 <. 2.5 ||. is' 8) do
      let st ← v <| smooth 0.42 0.46 (abs (fract (L.y * 17.0) - 0.5) * 2.0)
      let ck ← v <| 0.5 * smooth 0.30 0.36 (abs (fract (L.y * 13.0) - 0.5) * 2.0) + 0.5 * smooth 0.30 0.36 (abs (fract (L.x * 13.0) - 0.5) * 2.0)
      let pr ← v <| smooth 0.052 0.049 (length ((L.xy - vec2 0 1.27) * vec2 1.0 1.25)) * step 0.05 L.z
      cloth ≔ sel (id <. 0.24) (mix tp (tp * 0.25 + 0.42) st) (sel (id <. 0.40) (tp * (0.45 + 0.75 * ck)) (sel (id <. 0.62) (mix tp (vec3 0.75 0.72 0.66) (pr * 0.85)) tp))
    -- The player's jacket has a striped sunset and a dark mountain silhouette.
    iff (vICol.y <. 0) do
      let hem ← v (smooth 0.96 1.04 L.y * smooth 1.52 1.46 L.y)
      let trim ← v (band 1.254 1.272 L.y * step 0.19 ax + band 0.964 0.98 L.y)
      cloth ≔ mix (vec3 0.025 0.049 0.083) (vec3 0.046 0.098 0.129) hem
      cloth ≔ mix cloth (vec3 1 0.43 0.095) (sat trim)
      let q ← v ((L.xy - vec2 0 1.292) / 0.139)
      let disk ← v (smooth 1.01 0.95 (length q) * step 0.025 (-L.z))
      let ridge ← v (0.26 - 1.35 * abs (q.x + 0.28))
      let hill ← v (max ridge (0.04 - abs (q.x - 0.48)))
      let print ← v (mix (vec3 0.98 0.064 0.042) (vec3 1 0.68 0.14) (sat (q.y + 0.18)))
      cloth ≔ mix cloth print (disk * smooth (hill - 0.03) hill q.y * (1.0 - lineAt 0.19 (q.y * 6.0)))
    iff (is' 9) do
      let q ← v <| L.xy * 15.0 + vec2 0 (L.z * 9.0)
      cloth ≔ mix tp (tp * 0.3 + vec3 0.5 0.46 0.40) (smooth 0.20 0.16 (length (fract q - 0.5)))
    -- a suit shows a white shirt and a tie between the lapels
    iff (suit >. 0.5 &&. (L.z >. 0.03 &&. (L.y >. 1.12))) do
      let w ← v <| (L.y - 1.12) * 0.215
      let open' ← v <| smooth 0.002 (-0.002) (ax - w)
      let tie ← v <| smooth 0.002 (-0.002) (ax - 0.016 - 0.03 * smooth 1.44 1.10 L.y * 0.6)
      let lapel ← v <| smooth 0.0025 0.0 (abs (ax - w - 0.030))
      cloth ≔ mix (cloth * (1.0 - 0.45 * lapel)) (mix (vec3 0.70 0.70 0.68) (vec3 0.24 0.02 0.03) tie) open'
    iff (suit >. 0.5 &&. (L.z >. 0.03 &&. (L.y <. 1.12))) do
      cloth *≔ 1.0 - 0.5 * smooth 0.0022 0.0 ax
    -- trousers: seams, pockets and worn knees; shoes: a light sole
    let seam ← v <| smooth 0.0025 0.0008 (abs (L.z + 0.004)) * smooth 0.07 0.09 (abs (ax - 0.10) + 0.05)
    let leg ← v <| lg * (0.86 + 0.24 * noise3 (L * vec3 60 14 60)) * (1.0 + 0.22 * smooth 0.09 0.0 (abs (L.y - 0.50)) * step 0.02 L.z) * (1.0 - 0.35 * seam)
    let shoeC ← v <| mix (sel (id >. 0.5) (vec3 0.035 0.03 0.03) (vec3 0.42 0.42 0.44)) (vec3 0.62 0.61 0.58) (smooth 0.026 0.022 L.y)
    let gearC ← v <| vec3 0.016 0.019 0.030 * (0.8 + 0.4 * noise3 (L * 60.0))
    iff (gear >. 0.5 &&. (L.z >. 0.10 &&. (abs (L.y - 1.33) <. 0.018 &&. (L.x >. 0.035 &&. (L.x <. 0.075))))) do gearC ≔ vec3 0.75 0.62 0.25
    let flow ← v (L.x + 0.009 * sin (L.y * 47.0 + L.z * 22.0) + 0.19 * L.z)
    let strand ← v <| noise3 (vec3 (flow * 490.0) (L.y * 56.0) (L.z * 210.0))
    let hairC ← v <| hr * (0.38 + 1.27 * strand)
    let sum ← v <| max (skin + hair + shoe + gear + pants + shirt) 0.001
    s.alb ≔ (skinC * skin + hairC * hair + shoeC * shoe + gearC * gear + leg * pants + cloth * shirt) / sum
    iff (vICol.y <. 0) do
      s.emi ≔ s.alb * shirt * (0.12 + 0.10 * night)
    s.rough ≔ (0.50 * skin + 0.46 * hair + 0.42 * shoe + 0.62 * gear + 0.90 * pants + (0.88 - 0.2 * suit) * shirt) / sum
    s.trans ≔ 0.26 * skin
    -- folds gather at the waist, the elbows and the knees
    let knee ← v <| smooth 0.12 0.0 (abs (L.y - 0.50)) + smooth 0.10 0.0 (abs (L.y - 1.14)) + smooth 0.14 0.0 (abs (L.y - 0.98)) + 0.35
    let fold ← v <| (noise3 (L * vec3 11 5 11 + id * 9.0) + 0.5 * noise3 (L * vec3 26 9 26)) * 0.016 * knee
    s.n ≔ bump s.n (fold * (shirt + pants) + (hn * 0.004 * hair + noise3 (L * 300.0) * 0.00008 * skin) * fine) vW
    -- face: eyes with lids, brows, lips
    iff (skin >. 0.5 &&. (L.y >. 1.57 &&. (L.z >. 0.045))) do
      let e ← v <| vec2 (ax - 0.0315) (L.y - 1.6765)
      let blink ← v <| smooth 0.019 0.004 (abs (fract (time * 0.275 + act.y + 0.036 * sin (time * 2.6 + act.y)) - 0.5))
      let lid ← v <| (0.00495 - e.x * e.x * 18.7 + e.x * 0.035 + expr.y * 0.00075) * (1.0 - blink)
      let eye ← v <| smooth 0.0009 (-0.0009) (abs e.y - lid) * smooth 0.0160 0.0145 (abs e.x)
      -- Tiny gaze shifts between the listener's eyes, with a longer hold.
      let glance ← v (smooth 0.21 0.42 (sin (time * 2.2 + act.y)) - 0.5)
      let gaze ← v (vec2 (-0.001 + 0.0035 * glance * (sel (L.x >. 0) (1 : E .f) (-1))) (0.00025 + expr.y * 0.00056))
      let ir ← v <| length (e - gaze)
      let shadow ← v <| smooth 0.023 0 (length (e * vec2 0.67 1.0))
      s.alb *≔ 1.0 - 0.36 * shadow - 0.15 * smooth 0.03 0.004 (length (e - vec2 0.018 0.008))
      let irisC ← v <| mix (vec3 0.10 0.05 0.02) (sel (id >. 0.6) (vec3 0.07 0.13 0.16) (vec3 0.09 0.11 0.04)) (step 0.45 id)
      -- Dark limbal ring, radial striations and shadow under the upper lid.
      let fibre ← v (noise3 (vec3 ((e.x - gaze.x) / max ir 0.001 * 15.0) ((e.y - gaze.y) / max ir 0.001 * 15.0) id))
      irisC *≔ (0.63 + 0.8 * fibre) * (1.0 - 0.79 * smooth 0.0049 0.0062 ir)
      let white ← v (vec3 0.36 0.327 0.296 * (1.0 - 0.58 * smooth 0.005 0.015 (abs e.x)))
      let ball ← v <| mix white irisC (smooth 0.0067 0.0061 ir)
      ball *≔ 0.46 + 0.54 * smooth 0.0 0.004 (lid - e.y)
      ball ≔ mix ball (0.004 : E .v3) (smooth 0.0032 0.0026 ir)
      s.alb ≔ mix s.alb ball eye
      let catchLight ← v (smooth 0.002 0.0004 (length (e - gaze - vec2 0.001 0.0019)))
      s.emi +≔ vec3 0.75 0.92 1 * (catchLight * eye * (1.0 - blink))
      s.rough ≔ mix s.rough 0.12 eye
      let lash ← v <| smooth 0.0016 0.0004 (abs (e.y - lid)) * smooth 0.0185 0.0150 (abs e.x)
      s.alb ≔ mix s.alb (vec3 0.012 0.008 0.007) (lash * (0.65 + 0.3 * fem))
      let sh ← v <| smooth 0.0045 0.0 (abs (e.y - lid - 0.0045)) * smooth 0.018 0.012 (abs e.x)
      s.alb *≔ 1.0 - 0.30 * sh
      let lower ← v (smooth 0.0016 0.0001 (abs (e.y + lid + 0.0013)) * smooth 0.015 0.01 (abs e.x))
      s.alb *≔ 1.0 - 0.29 * lower
      let lift ← v (0.005 * expr.y * smooth 0.053 0.012 ax * (1.0 + 8.0 * L.x) + 0.001 * sin (time * 1.9 + act.y))
      let by' ← v <| L.y - 1.6985 - lift + 9.0 * (ax - 0.036) * (ax - 0.036) - 0.05 * (ax - 0.03)
      let brow ← v <| smooth (0.0042 - 0.0016 * fem) 0.0014 (abs by') * band 0.013 0.051 ax * (0.54 + 0.75 * noise3 (L * vec3 880 260 400))
      s.alb ≔ mix s.alb (hr * 0.7) (sat brow * 0.9)
      let lp ← v <| L.y - 1.6105 - (0.0007 + 0.0011 * expr.y) * smooth 0.011 0.021 ax
      let w ← v <| 0.0265 - 0.0021 * expr.x
      let up' ← v <| 0.0062 * (1.0 - (ax / w) * (ax / w)) + 0.0018 * smooth 0.008 0.0 (abs (ax - 0.007))
      let lips ← v <| smooth 0.0010 (-0.0010) (max (lp - up') (-lp - 0.0080 * (1.0 - (ax / w) * (ax / w))))  * smooth w (w - 0.002) ax
      s.alb ≔ mix s.alb (sk * mix (vec3 0.80 0.56 0.54) (vec3 0.95 0.36 0.38) fem) lips
      let wet ← v (smooth 0.004 0.0 (abs (lp + 0.0045)) * lips)
      s.rough ≔ mix s.rough (0.44 - 0.19 * wet) lips
      s.alb *≔ 1.0 - 0.28 * lips * smooth 0.0 0.002 lp + wet * 0.16
      s.alb *≔ 1.0 - 0.65 * smooth 0.0013 0.0002 (abs lp) * smooth w (w - 0.004) ax
      s.alb *≔ 1.0 - 0.6 * smooth 0.0045 0.0015 (length (vec2 (ax - 0.0085) ((L.y - 1.6345) * 1.67)))
      let aperture ← v ((0.0006 + 0.0046 * act.x) * smooth (0.021 - 0.007 * expr.x) 0.003 ax)
      s.alb ≔ mix s.alb (vec3 0.044 0.009 0.012) (smooth (aperture + 0.0005) aperture (abs lp) * lips)
      let teeth ← v (band 0.0006 0.0026 lp * smooth 0.017 0.008 ax * smooth 0.46 0.85 act.x)
      s.alb ≔ mix s.alb (vec3 0.45 0.39 0.33) teeth
      let cheek ← v (length (vec2 ((ax - 0.047) * 0.7) ((L.y - 1.644) * 1.15)))
      let pores ← v (noise3 (L * 530.0))
      let freckle ← v (smooth 0.78 0.90 pores * smooth 0.032 0.014 cheek)
      s.alb *≔ vec3 1.015 0.99 0.98 * (1.0 - 0.33 * freckle)
      -- Fine creases follow the lower lids and fan out at the corners.
      let mature ← v (sat (1.0 - abs (act.z - 2.0)) + sat (1.0 - abs (act.z - 5.0)))
      let crease ← v (abs (e.y + 0.011 - e.x * e.x * 13.0 + 0.00055 * pores))
      let crow ← v (abs (abs (e.y - 0.001) - (e.x - 0.015) * 0.38))
      let lines ← v (smooth 0.0014 0.0 crease * smooth 0.021 0.012 (abs e.x) + smooth 0.001 0.0 crow * band 0.016 0.033 e.x)
      s.alb *≔ 1.0 - (0.12 + mature * 0.34) * lines
      -- A warmer transmitted edge avoids a plastic highlight on skin.
      s.rough ≔ mix s.rough (0.53 + 0.08 * pores) ((1 - eye) * (1 - lips))
      s.emi +≔ sk * vec3 0.105 0.039 0.029 * (1.0 - sat (dot n0 V)) * fine
      -- a shadow of stubble on some men
      s.alb *≔ 1.0 - (1.0 - fem) * step 0.5 id * 0.26 * smooth 1.632 1.618 L.y * (1.0 - lips)
    -- Temple fade, beard grain, lower lids and make-up in head space.
    iff (skin >. 0.5 &&. (L.y >. 1.54)) do
      let beardLine ← v (1.606 + 0.037 * smooth 0.016 0.069 ax)
      let beard ← v (smooth (beardLine + 0.011) (beardLine - 0.009) L.y * smooth 1.56 1.589 L.y)
      let shave ← v (noise3 (L * vec3 420 215 400))
      let moustache ← v (band 1.616 1.629 (L.y + ax * 0.21) * band 0.004 0.026 ax)
      let theo ← v (sel (vICol.y <. 0) (1 : E .f) 0)
      let shadow ← v (sat (beard + 0.87 * moustache) * smooth 0.004 0.04 L.z * theo)
      s.alb ≔ mix s.alb (hr * 0.55) (shadow * (0.38 + 0.55 * shave))
      let liner ← v (smooth 0.003 0.0003 (abs (L.y - 1.679 - (ax - 0.042) * 0.44)) * band 0.041 0.057 ax * step 0.03 L.z)
      s.alb ≔ mix s.alb (vec3 0.012 0.008 0.022) (liner * fem)
      let blush ← v (smooth 0.029 0.0 (length (vec2 (ax - 0.05) (L.y - 1.648))) * step 0.032 L.z)
      s.alb *≔ mix (vec3 1 1 1) (vec3 1.06 0.93 0.92) (blush * fem)
      let eyeShade ← v (smooth 0.016 0.003 (length (vec2 ((ax - 0.033) * 0.73) (L.y - 1.689))) * step 0.036 L.z)
      s.alb *≔ mix (vec3 1 1 1) (vec3 0.58 0.39 0.56) (eyeShade * fem)
      s.alb *≔ 1.0 - 0.28 * smooth 1.54 1.559 L.y * smooth 1.606 1.553 L.y
    -- Garment surfaces and hard fittings are independent of the underlying body.
    iff (r0 >. 10.5) do
      s.trans ≔ (0 : E .f)
      s.emi ≔ (0 : E .v3)
      s.n ≔ n0
      s.alb ≔ vCol.xyz * vCol.xyz
      s.rough ≔ (0.63 : E .f)
      iff (is' 12 ||. is' 15) do
        s.metal ≔ (0.89 : E .f)
        s.rough ≔ sel (is' 15) (0.055 : E .f) 0.21
      iff (is' 15) do
        let stripe ← v (smooth 0.008 0.0 (abs (L.y - 1.678 - L.x * 0.085)))
        s.alb ≔ mix (vec3 0.018 0.027 0.06) (vec3 0.08 0.25 0.29) (smooth 1.654 1.698 L.y)
        s.emi ≔ vec3 0.25 0.51 0.65 * (0.073 * stripe)
      iff (is' 13) do s.emi ≔ s.alb * (0.47 + 1.1 * night)
      iff (is' 14) do
        s.alb ≔ hairC * (0.62 + 0.46 * vCol.x)
        s.rough ≔ (0.55 : E .f)
        s.n ≔ bump s.n (strand * 0.00085 * fine) vW
      iff (is' 17) do s.alb ≔ lg * 0.69
      iff (is' 16) do
        let panel ← v (smooth 0.003 0 (abs (L.y - 1.376 + ax * 0.23)))
        let front ← v (step 0.04 L.z * step ax 0.18)
        let zip ← v (smooth 0.009 0.006 ax * front)
        let teeth ← v (lineAt 0.47 (L.y * 141.0))
        let yoke ← v (smooth 1.389 1.397 (L.y + ax * 0.19))
        let shield ← v (band 0.062 0.151 L.x * band 1.29 1.344 L.y * front)
        let thread ← v (noise3 (L * vec3 270 400 290))
        let dye ← v (sel (vICol.y <. 0) cloth tp)
        let seam ← v (band 0.129 0.14 (ax + (1.32 - L.y) * 0.085))
        let ribbed ← v (lineAt 0.28 (L.y * 76.0))
        dye *≔ 1.0 - 0.26 * seam - 0.18 * ribbed * step 0.16 ax
        iff (act.z ==. 3) do
          let lapel ← v (smooth 0.008 0.002 (abs (L.x + (1.31 - L.y) * 0.55)))
          dye ≔ mix (dye * 1.55) (vec3 0.035 0.024 0.052) (step (0.55 * (L.y - 1.31)) L.x * front)
          dye +≔ vec3 0.58 0.31 0.067 * (lapel * front)
          shield ≔ (0 : E .f)
          zip ≔ (0 : E .f)
        iff (act.z ==. 7) do
          dye ≔ vec3 0.024 0.035 0.059 * (0.61 + 0.41 * lineAt 0.72 (L.y * 19.0))
        iff (act.z ==. 4) do
          dye ≔ mix dye (vec3 0.045 0.018 0.054) (band 0.114 0.2 (L.x + 0.62 * (L.y - 1.31)))
          shield ≔ (0 : E .f)
        s.alb ≔ mix dye (vec3 0.023 0.035 0.058) (0.81 * yoke)
        s.alb ≔ mix s.alb (vec3 0.024 0.026 0.038 + 0.19 * teeth) zip
        s.alb ≔ mix s.alb (vec3 0.83 0.89 0.95 * (0.19 + 0.81 * lineAt 0.42 (L.x * 81.0))) shield
        s.alb *≔ (1.0 - panel * 0.65) * (0.89 + 0.22 * thread)
        s.n ≔ bump n0 (fold * 0.62 - panel * 0.002 + thread * 0.00054 * fine) vW
        s.rough ≔ mix (0.52 : E .f) 0.29 yoke
        s.metal ≔ zip * 0.65
        s.emi ≔ dye * (0.072 + night * 0.11)
    -- A grazing sheen on hair, skin and textiles separates the silhouette from the street.
    let edge ← v (pow (1.0 - sat (dot n0 V)) 3)
    s.emi +≔ mix (vec3 0.10 0.23 0.32) (vec3 0.56 0.23 0.091) (smooth (-0.4) 0.5 (dot n0 sunDir)) * (edge * fine * (0.22 + 0.28 * night))

def surfFS (k : Kind) : Sh Unit := do
  let isP := k == .plant || k == .static
  let toCam ← v <| camPos - vW
  let dist ← v <| length toCam
  let V ← v <| toCam / dist
  let n0 ← v <| normalize vN
  -- leaves are lit from both sides
  if isP then iff (not frontFacing) do n0 ≔ -n0
  let s : Surf := { alb := ← v vCol.xyz, rough := ← v (0.8 : E .f), metal := ← v (0 : E .f), n := n0, emi := ← v (0 : E .v3), trans := ← v (0 : E .f) }
  let mt ← v vMat.x
  let is (n : Nat) : E .b := eq mt (lit .f n.toFloat)
  -- plain colours are stored in sRGB
  s.alb ≔ s.alb * s.alb
  match k with
  | .static => do
    ifel (is 29) (display s) do
    ifel (is mFacade) (facade s V dist) do
    ifel (is mRoad) (road s dist) do
    ifel (is mGround) (ground s dist) do
    ifel (is mShop) (shop s V) do
    ifel (is mWalk) (do
      let w ← v vW.xz
      let g ← v <| max (lineAt 0.012 (w.x / 1.5)) (lineAt 0.012 (w.y / 1.5))
      s.alb ≔ s.alb * (0.78 + 0.35 * fbm2 (w * 0.9) + 0.12 * (hash21 (floor (w / 1.5)) - 0.5)) * (1.0 - 0.45 * g) * (1.0 - 0.35 * wet)
      let gum ← v <| smooth 0.12 0.05 (length (fract (w * 1.3) - 0.5) + 0.3 * step (hash21 (floor (w * 1.3))) 0.9)
      s.alb *≔ 1.0 - 0.3 * gum * smooth 40 10 dist
      s.rough ≔ mix (0.85 : E .f) (0.18 + 0.19 * hash21 (floor (w / 1.5))) wet
      s.n ≔ bump s.n (-g * 0.006) vW) do
    ifel (is mRoof) (do
      let w ← v vW.xz
      s.alb ≔ s.alb * (0.7 + 0.5 * fbm2 (w * 0.8) + 0.25 * (noise2 (w * 17.0) - 0.5))
      s.rough ≔ (0.95 : E .f)) do
    ifel (is mGlyph) (do
      let a ← v <| (tex tFont vUV).x
      iff (a <. 0.4) discard
      s.emi ≔ s.alb * (0.5 + 5.5 * night)) do
    ifel (is mCorr) (do
      let u ← v <| vUV.x * 22.0
      let q ← v <| smooth 1.6 0.5 (fwidth u)
      s.alb *≔ (1.0 - 0.2 * q * (0.5 + 0.5 * sin u)) * (0.8 + 0.3 * fbm2 (vUV * 0.8))
      s.alb ≔ mix s.alb (vec3 0.2 0.09 0.045) (smooth 0.58 0.8 (fbm2 (vUV * vec2 1.3 0.5 + vMat.z)) * 0.8)
      s.rough ≔ (0.6 : E .f)
      s.n ≔ bump s.n (sin u * 0.02 * q) vW) do
    ifel (is mTile) (do
      let r ← v <| vUV.y / 0.32
      let u ← v <| vUV.x / 0.3 + 0.5 * mod (floor r) 2
      s.alb *≔ (0.75 + 0.45 * hash21 (vec2 (floor u) (floor r))) * (0.7 + 0.3 * smooth 0 0.25 (fract r))
      s.n ≔ bump s.n ((1.0 - fract r) * 0.03 + 0.02 * abs (sin (u * 3.14159))) vW) do
    ifel (is mFence) (do
      let q ← v <| vec2 (vUV.x + vUV.y) (vUV.x - vUV.y) / 0.12
      let l ← v <| max (lineAt 0.13 q.x) (lineAt 0.13 q.y)
      iff (l <. 0.35 + 0.25 * hash21 fragCoord.xy) discard
      s.alb ≔ vec3 0.42 0.43 0.44
      s.metal ≔ (0.7 : E .f)
      s.rough ≔ (0.45 : E .f)) do
    shared s is dist
  | .plant => do
    ifel (is mLeaf) (do
      -- leaflets are cut out of each card
      let q ← v <| vUV * vMat.y
      let c ← v <| floor q
      let r ← v <| hash22 (c + vMat.z)
      let p ← v <| fract q - 0.5 + (r - 0.5) * 0.35
      let a ← v <| r.x * 6.28
      let e ← v <| vec2 (p.x * cos a - p.y * sin a) (p.x * sin a + p.y * cos a)
      let far ← v <| smooth 30 130 dist
      let body ← v <| length (e * vec2 1.0 2.1)
      iff (body >. mix 0.43 0.62 far) discard
      let edge ← v <| length (vUV - 0.5) * 2.0
      iff (edge >. 0.7 + 0.35 * r.y) discard
      s.alb ≔ s.alb * vICol.xyz * (0.65 + 0.7 * r.y) * (1.0 - 0.25 * smooth 0.05 0 (abs e.y))
      s.rough ≔ (0.55 : E .f)
      s.trans ≔ (0.85 : E .f)) do
    ifel (is mBark) (do
      s.alb *≔ 0.55 + 0.8 * noise2 (vec2 (vUV.x * 14.0) (vUV.y * 2.2))
      s.n ≔ bump s.n (noise2 (vec2 (vUV.x * 14.0) (vUV.y * 2.2)) * 0.03) vW) do
    shared s is dist
  | .inst => do
    ifel (is mPaint) (do
      let base ← v <| mix (vICol.xyz * vICol.xyz) s.alb vCol.w
      -- flakes under a clear coat, then dirt and scratches from damage
      let fl ← v <| hash31 (floor (vLoc * 320.0)) * smooth 14 3 dist
      let dirt ← v <| smooth 0.55 0.1 vLoc.y * 0.35 * noise3 (vLoc * 5.0) + vIPar.x * 0.5 * smooth 0.45 0.7 (noise3 (vLoc * 3.1))
      s.alb ≔ mix (base * (0.9 + 0.25 * fl)) (vec3 0.12 0.1 0.08) dirt
      s.metal ≔ vICol.w * (1.0 - dirt)
      s.rough ≔ mix (0.16 : E .f) 0.75 (dirt + 0.0)
      -- Paired graphite stripes on the muscle car, masked off the shoulders.
      let stripe ← v (band 0.045 0.217 (abs vLoc.x) + band 0.24 0.255 (abs vLoc.x))
      let decal ← v (sat stripe * vIPar.z * smooth 0.89 0.95 vLoc.y)
      s.alb ≔ mix s.alb (vec3 0.017 0.023 0.034) decal
      s.rough ≔ mix s.rough 0.31 decal
      -- panel gaps drawn by the mesh in uv.x
      let gap ← v <| smooth 0.5 1.0 vUV.x
      s.alb *≔ 1.0 - 0.85 * gap
      s.rough ≔ mix s.rough 0.9 gap) do
    ifel (is mGlass) (do
      s.alb ≔ vec3 0.14 0.19 0.23
      s.metal ≔ (1 : E .f)
      s.rough ≔ (0.04 : E .f)
      let ck ← v <| smooth 0.5 0.0 (abs (noise3 (vLoc * 9.0) - 0.5) * 9.0) * smooth 0.35 0.6 vIPar.x
      s.alb ≔ mix s.alb (vec3 0.7 0.72 0.74) ck
      s.rough ≔ mix s.rough 0.6 ck
      let wire ← v (lineAt 0.026 (vLoc.z * 10.0) * smooth 12 4 dist * step 0.26 s.n.y)
      s.alb *≔ 1.0 - 0.44 * wire
      s.emi ≔ ambCol * 0.006) do
    ifel (is mHead) (do
      s.alb ≔ vec3 0.75 0.78 0.8
      s.metal ≔ (0.8 : E .f)
      s.rough ≔ (0.12 : E .f)
      s.emi ≔ vec3 1 0.93 0.8 * (mod vIPar.y 2 * 16.0)) do
    ifel (is mPlate) (do
      -- Stable per-car registration from the existing instance seed and font atlas.
      let u ← v (vUV.x * 6.6 - 0.3)
      let i ← v (floor u)
      let digit ← v (floor (hash21 (vec2 vIPar.w i) * 10.0))
      let ch ← v (sel (i <. 1) (51 : E .f) (sel (i <. 2) 44 (16.0 + digit)))
      let cell ← v (vec2 (mod ch 16) (floor (ch / 16.0)))
      let tc ← v (vec2 (0.08 + fract u * 0.46) (0.84 - vUV.y * 0.86))
      let ink ← v ((texL tFont ((cell + tc) / vec2 16 12) 0).x * band 0 6 u * smooth 24 8 dist)
      s.alb ≔ mix (mix (vec3 0.88 0.86 0.73) (vec3 0.9 0.095 0.02) (step 0.84 vUV.y)) (vec3 0.01 0.018 0.045) ink
      s.emi ≔ s.alb * (0.085 + night * 0.17)
      s.rough ≔ (0.38 : E .f)) do
    ifel (is mTail) (do
      s.alb ≔ vec3 0.42 0.012 0.012
      s.rough ≔ (0.14 : E .f)
      s.emi ≔ vec3 1 0.012 0.004 * (0.42 + mod vIPar.y 2 * 1.9 + mod (floor (vIPar.y / 2.0)) 2 * 9.0)) do
    ifel (is mSiren) (do
      let on ← v <| mod (floor (vIPar.y / 4.0)) 2
      let side ← v <| step 0 vLoc.x
      let ph ← v <| step 0.5 (fract (time * 2.2 + side * 0.5)) * (0.4 + 0.6 * step 0.5 (fract (time * 11.0)))
      s.alb ≔ mix (vec3 0.02 0.05 0.5) (vec3 0.5 0.02 0.02) side
      s.rough ≔ (0.2 : E .f)
      s.emi ≔ mix (vec3 0.05 0.2 1) (vec3 1 0.04 0.03) side * (on * ph * 26.0)) do
    ifel (is mRubber) (do
      s.alb ≔ vec3 0.022 0.022 0.024 * (0.8 + 0.4 * noise3 (vLoc * 30.0))
      s.rough ≔ (0.86 : E .f)) do
    ifel (is mCorr) (do
      s.alb *≔ vICol.xyz * (0.85 + 0.15 * sin (vUV.x * 22.0))
      s.rough ≔ (0.55 : E .f)) do
    ifel (is mGlow) (do
      s.emi ≔ s.alb * vIPar.z
      s.alb ≔ s.alb * 0.6) do
      iff (not (is mChrome)) do s.alb *≔ vICol.xyz
      shared s is dist
  | .ped => personMaterial s V dist n0
  -- write the geometry buffer
  outp 0 .v4 "g0" ≔ v3w (sqrt (sat s.alb)) s.trans
  outp 1 .v4 "g1" ≔ v22 (octE s.n) (vec2 (clamp s.rough 0.03 1) s.metal)
  outp 2 .v3 "g2" ≔ s.emi
  let vp := vIn .v3 "vPrev"
  let vc := vIn .v3 "vCur"
  outp 3 .v2 "g3" ≔ (vc.xy / vc.z - vp.xy / vp.z) * 0.5
where
  shared (s : Surf) (is : Nat → E .b) (dist : E .f) : Sh Unit := do
    ifel (is mGlow) (do
      s.emi ≔ s.alb * (vMat.y * 0.1 * mix (vMat.z / 255.0) 1 night)) do
    ifel (is mConc) (do
      s.alb *≔ 0.72 + 0.42 * fbm2 (vW.xz * 0.7 + vW.y * 0.9) + 0.1 * noise2 (vW.xy * 9.0)
      s.rough ≔ mix (0.88 : E .f) 0.4 (wet * 0.7 * s.n.y)) do
    ifel (is mBrick) (do
      let r ← v <| vUV.y / 0.085
      let b ← v <| vec2 (vUV.x / 0.24 + 0.5 * mod (floor r) 2) r
      let mo ← v <| max (lineAt 0.05 b.x) (lineAt 0.14 b.y)
      s.alb ≔ mix (s.alb * (0.78 + 0.5 * hash21 (floor b))) (vec3 0.45 0.43 0.4) (mo * 0.7)
      s.n ≔ bump s.n (-mo * 0.006) vW) do
    ifel (is mWood) (do
      let g ← v <| noise2 (vec2 (vUV.x * 3.0) (vUV.y * 40.0))
      s.alb *≔ (0.7 + 0.5 * g) * (1.0 - 0.6 * lineAt 0.06 (vUV.y / 0.18))) do
    ifel (is mChrome) (do
      s.metal ≔ (1 : E .f)
      s.rough ≔ vMat.y / 255.0) do
    ifel (is mDark) (do
      s.alb ≔ (0.012 : E .v3)
      s.rough ≔ (0.7 : E .f)) do
      let _ := dist
      s.rough ≔ sel (vMat.y >. 0) (vMat.y / 255.0) (0.75 : E .f)
      s.metal ≔ vMat.z / 255.0

/-! ## Shadow pass -/
def uSM : E .m4 := uni .m4 "uSM"
def shadowVS (k : Kind) : Sh Unit := do
  let (w, _, _) ← place k
  if k == .plant || k == .static then
    vOut .v2 "vUV" ≔ aUV
    fOut .v4 "vMat" ≔ aMat
  glPosition ≔ uSM * v3w w 1
  -- casters behind the light's near plane still count
  glPosition.z ≔ max glPosition.z (-glPosition.w)
def shadowFS (k : Kind) : Sh Unit := do
  if k == .plant then
    iff (vMat.x ==. 9) do
      let q ← v <| vUV * vMat.y * 0.5
      iff (hash21 (floor q + vMat.z) <. 0.3) discard
      iff (length (vUV - 0.5) >. 0.47) discard
  if k == .static then
    iff (vMat.x ==. 17) do
      let q ← v <| fract (vec2 (vUV.x + vUV.y) (vUV.x - vUV.y) / 0.12)
      iff (min q.x q.y >. 0.16) discard
    iff (vMat.x ==. 7) discard
end Sh

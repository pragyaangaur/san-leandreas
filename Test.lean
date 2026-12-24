import Wasm.Mem
/-! A program that exercises the backend: structures, closures, arrays, strings and loops. -/
@[extern "js_log"] opaque jsLog (s : @& String) : BaseIO Unit
@[extern "js_sin"] opaque jsSin (x : Float) : Float
@[extern "js_logf"] opaque jsLogF (x : Float) : BaseIO Unit

structure V where
  x : Float
  y : Float
structure Body where
  p : V
  v : V
  name : String
  id : Nat
  alive : Bool
inductive Tree | leaf | node (l : Tree) (v : Nat) (r : Tree)
def Tree.insert (t : Tree) (k : Nat) : Tree := match t with
  | leaf => node leaf k leaf
  | node l v r => if k < v then node (l.insert k) v r else node l v (r.insert k)
def Tree.toList : Tree → List Nat
  | leaf => []
  | node l v r => l.toList ++ [v] ++ r.toList
inductive Kind | a | b | c | d deriving Repr, BEq
def Kind.val : Kind → Nat | a => 10 | b => 20 | c => 30 | d => 40
def stepB (dt : Float) (b : Body) : Body := { b with p := ⟨b.p.x + b.v.x * dt, b.p.y + b.v.y * dt⟩, id := b.id + 1 }
def table : Array Nat := (Array.range 10).map (· ^ 2)

namespace Export
def test (n : UInt32) : BaseIO Float := do
  let n := n.toNat
  let mut bs : Array Body := #[]
  for i in [0:n] do
    bs := bs.push { p := ⟨i.toFloat, 0⟩, v := ⟨1.5, -2⟩, name := s!"body {i}", id := i, alive := i % 2 == 0 }
  for _ in [0:100] do bs := bs.map (stepB 0.01)
  let mut s := 0.0
  for b in bs do
    if b.alive then s := s + b.p.x + b.p.y
  jsLog s!"{(bs.map (·.name)).toList} {bs.foldl (· + ·.id) 0}"
  let t := [5, 2, 8, 1, 9, 3].foldl Tree.insert .leaf
  jsLog s!"{t.toList} {table} {[Kind.a, .b, .c, .d].map Kind.val} {(table.filter (· > 10)).size}"
  let mut fa : FloatArray := .empty
  for i in [0:5] do fa := fa.push (jsSin i.toFloat)
  let sorted := #[3, 1, 2].qsort (· < ·)
  jsLog s!"{sorted} {fa.size}"
  jsLogF (fa.foldl (· + ·) 0)
  Mem.storeF32 100 1.25
  return s + (← Mem.loadF32 100)
end Export

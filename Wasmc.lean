import Wasm.Emit
/-! `wasmc Module out.wasm` compiles every definition in the namespace `Export` of a module to WebAssembly. -/
open Lean

def main (args : List String) : IO UInt32 := do
  let [mod, out] := args | IO.eprintln "usage: wasmc Module out.wasm"; return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }, { module := `Wasm.Rt }, { module := mod.toName }] {} (loadExts := false)
  let roots := env.constants.fold (init := #[]) fun acc n _ =>
    match n with
    | .str (.str .anonymous "Export") s => if (IR.findEnvDecl env n).isSome then acc.push (s, n) else acc
    | _ => acc
  if roots.isEmpty then IO.eprintln "no definitions in namespace Export"; return 1
  match Wasm.compile env roots with
  | .error e => IO.eprintln e; return 1
  | .ok (bytes, info) =>
    IO.FS.writeBinFile out bytes
    IO.println s!"{out}: {bytes.size} bytes, {info}"
    return 0

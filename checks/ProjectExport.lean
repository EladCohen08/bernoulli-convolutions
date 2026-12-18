import Lean
import LeanExport.Basic

/-!
Use the same exporter as the toolchain's leanexport, selecting every
theorem in each project module by its actual Lean name. Writing a list
of segments preserves private names, numeric fields and escaped text.
-/
open Lean

private def segments : Name → List Json
  | .anonymous => []
  | .str pre s => segments pre ++ [toJson s]
  | .num pre i => segments pre ++ [toJson i]

def main (args : List String) : IO Unit := do
  let [output] := args | throw <| IO.userError "Expected an output path for the list of names"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Audit}] {}
  let wanted := ((← IO.FS.readFile "modules").splitOn "\n").filter (!·.isEmpty)
  let mut targets : Array Name := #[]
  let mut n : Nat := 0
  let file ← IO.FS.Handle.mk output .write
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless wanted.contains mod.toString do continue
    n := n + 1
    for c in data.constants do
      unless c.isTheorem do continue
      targets := targets.push c.name
      file.putStrLn (Json.arr #[toJson mod.toString, toJson (segments c.name)]).compress
  file.flush
  if n != wanted.length || targets.isEmpty then
    throw <| IO.userError "Missing project modules or no targets"
  LeanExport.dumpEnv env (some targets.toList)

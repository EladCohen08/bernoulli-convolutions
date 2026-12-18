import Lean
import Overlap.Statements
import Renyi.CExamples
import Renyi.FiExamples
import Renyi.MErgodic
import Renyi.NPeak
import Renyi.OExamples
import Renyi.PlaneFull
import Renyi.RVWindow
import Renyi.XInterval

/- Check every theorem declaration, including helpers. This file belongs to
the verification harness. No project theorem imports it. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let expected := ((← IO.FS.readFile "modules").splitOn "\n").filter (!·.isEmpty)
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless expected.contains mod.toString do continue
    modules := modules + 1
    let mut counts : Nat := 0
    for c in data.constants do
      if let .axiomInfo _ := c then throwError "Project axiom {c.name}"
      unless c.isTheorem do continue
      for dep in (← Lean.collectAxioms c.name) do
        unless allowed.contains dep do
          throwError "Unapproved axiom {dep} in {c.name}"
      counts := counts + 1
    checked := checked + counts
    logInfo m!"Audited {mod} {counts}"
  if modules != expected.length then throwError "Expected {expected.length} modules, got {modules}"
  if checked == 0 then throwError "No theorems checked"
  logInfo m!"Axiom audit passed for {checked} theorem declarations in {modules} modules."

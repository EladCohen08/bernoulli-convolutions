import Audit

/-!
A module can request the same generated equation or congruence lemma as
another one. Check every theorem record against the environment by name,
including the type and proof term. Do this separately from counting names.
-/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let wanted := ((← IO.FS.readFile "modules").splitOn "\n").filter (!·.isEmpty)
  let mut seen : NameSet := {}
  let mut records : Nat := 0
  let mut different : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless wanted.contains mod.toString do continue
    for c in data.constants do
      let .thmInfo source := c | continue
      let some (.thmInfo canonical) := env.find? c.name | throwError "Missing theorem {c.name}"
      unless source.levelParams == canonical.levelParams && source.type == canonical.type do
        throwError "Type differs for {c.name} in {mod}"
      unless source.value == canonical.value do
        throwError "Proof differs for {c.name} in {mod}"
      records := records + 1
      if seen.contains c.name then
        logInfo m!"Repeated {c.name} in {mod}"
      else
        different := different + 1
        seen := seen.insert c.name
  logInfo m!"Matched types and proof terms for {records} records under {different} distinct names."

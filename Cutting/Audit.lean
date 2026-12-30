module

import Cutting
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the public declarations imported
via `Cutting.lean`. Imported proofs can be opaque, so inspect every declaration
in the namespace regardless of how Lean represents it. -/

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in (← getEnv).constants do
    if (`Cutting).isPrefixOf name then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on the unexpected axiom {ax}"
  if count == 0 then throwError "No Cutting declarations were found"
  logInfo m!"Checked axiom dependencies of {count} declarations in Cutting."

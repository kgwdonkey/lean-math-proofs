import Lean
import Lean.Replay

open Lean

/-- Recheck the compiled declarations in a fresh environment containing only
    the module's dependencies, without importing the proof itself. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData "PrescribedFailures.olean"
  let env ← importModules data.imports {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for ci in data.constants do
    -- Skip code-generation artifacts exactly as Lean.Environment.replay does.
    if ci.isUnsafe || ci.isPartial then continue
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"Unexpected axiom: {ci.name}"
    if env.contains ci.name then
      throw <| IO.userError s!"Unexpected existing constant: {ci.name}"
    decls := decls.insert ci.name ci
  let checked ← Environment.replay decls env
  for name in [`Egyptian.prescribed_failures, `Egyptian.prescribed_pattern,
      `Egyptian.not_eventually_greedy, `Egyptian.first_failure] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing: {name}"
  IO.println s!"Kernel replay passed for PrescribedFailures ({decls.size} module declarations)."

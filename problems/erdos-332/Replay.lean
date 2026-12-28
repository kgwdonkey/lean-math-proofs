import Lean
import Lean.Replay

open Lean

/-- Recheck the compiled declarations in a fresh environment containing only
    the module's dependencies, without importing the proof itself. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData "Erdos332.olean"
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
  for name in [
    `Erdos332.erdos_332,
    `Erdos332.erdos_332_iff,
    `Erdos332.exact_radius,
    `Erdos332.banach_iff,
    `Erdos332.banach_all_iff,
    `Erdos332.unrestricted_iff,
    `Erdos332.sparse_thick,
    `Erdos332.obstruction_iff,
    `Erdos332.universal_words,
    `Erdos332.countable_tests_fail,
    `Erdos332.gaps_iff,
    `Erdos332.gaps_sharp,
    `Erdos332.covers_perturb,
    `Erdos332.bounded_perturb_iff,
    `Erdos332.universal_perturbation,
    `Erdos332.perturbation_sharp,
    `Erdos332.original_target,
    `Erdos332.qualitative_iff,
    `Erdos332.of_not_null,
    `Erdos332.jump_threshold,
    `Erdos332.perturbation_threshold,
    `Erdos332.saw_syndetic,
    `Erdos332.saw_sparse] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing: {name}"
  IO.println s!"Kernel replay passed for Erdos332 ({decls.size} module declarations)."

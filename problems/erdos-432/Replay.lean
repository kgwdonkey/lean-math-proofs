import Lean
import Lean.Replay

open Lean

/-- Recheck the compiled declarations in a fresh environment containing only
    the module's dependencies, without importing the proof itself. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData "Erdos432Balance.olean"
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
    `Erdos432.Fourier.replace_cells,
    `Erdos432.Fourier.freeze_telescope,
    `Erdos432.Fourier.prime_occurrence,
    `Erdos432.Fourier.spectator_bound,
    `Erdos432.Fourier.signed_local,
    `Erdos432.Fourier.half_coset_second,
    `Erdos432.Fourier.independent_pairs,
    `Erdos432.Large.full_large_sieve,
    `Erdos432.Large.sieve,
    `Erdos432.Large.force_balance,
    `Erdos432.Large.power_gap,
    `Erdos432.Leak.uniform_truncated,
    `Erdos432.Leak.tests_truncated,
    `Erdos432.Large.mirrors_card,
    `Erdos432.Large.reflected_step,
    `Erdos432.Large.energy_saving,
    `Erdos432.Large.truncation_decay,
    `Erdos432.Lower.divisor_moment,
    `Erdos432.Lower.l1_of_raw,
    `Erdos432.Split.quadratic_bound,
    `Erdos432.Popular.log_lower,
    `Erdos432.Large.front,
    `Erdos432.Large.obstruction] do
    unless checked.contains name do
      throw <| IO.userError s!"Missing: {name}"
  IO.println s!"Kernel replay passed for Erdos432Balance ({decls.size} module declarations)."

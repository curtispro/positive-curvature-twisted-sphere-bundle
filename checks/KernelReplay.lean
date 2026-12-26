import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Recheck the project declarations in a separate kernel environment whose only
import is Mathlib. Extra command-line arguments name additional project modules.
This test uses Lean's own kernel again, rather than a second implementation.
-/
open Lean
set_option autoImplicit false

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Mathlib }] {} (trustLevel := 0)
  let toRead := (`SumPositive :: args.map String.toName).toArray
  let project ← importModules (toRead.map fun n => { module := n }) {} (trustLevel := 0)
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut nRuntime := 0
  let mut nTheorems := 0
  for (n, ci) in project.constants do
    if (base.checked.get.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then
        -- Compiler implementations of recursive functions are not kernel proofs.
        IO.println s!"Runtime-only declaration: {n}"
        nRuntime := nRuntime + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected additional axiom {n}"
      if let .thmInfo _ := ci then
        nTheorems := nTheorems + 1
      fresh := fresh.insert n ci
  IO.println s!"Runtime-only declarations outside the replay: {nRuntime}"
  IO.println s!"Replaying {fresh.size} declarations, including {nTheorems} theorem declarations."
  -- Keep independent modules' private names in their own elaboration scopes.
  -- Only the accumulated checked kernel environment passes to the next step.
  let mut replayed := base
  let mut nModules := 0
  for data in project.header.moduleData do
    let mut part : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames do
      if let some ci := fresh[n]? then
        if (replayed.checked.get.find? n).isNone then
          part := part.insert n ci
    unless part.isEmpty do
      let checked ← Environment.replay part replayed
      replayed := Environment.ofKernelEnv checked.toKernelEnv
      nModules := nModules + 1
  IO.println s!"Checked {nModules} modules over Mathlib."
  for (n, _) in fresh do
    unless (replayed.checked.get.find? n).isSome do
      throw <| IO.userError s!"Missing after replay: {n}"
  let names := [`Twisted.positiveSectionalCurvature, `Twisted.positiveSectionalCurvature_intrinsic,
    `Twisted.positiveSectionalCurvature_riemann,
    `Twisted.Incidence.Metric.positiveSectionalCurvature,
    `Twisted.Incidence.SumModel.twistedDiffeomorph,
    `Twisted.Incidence.SumModel.positiveSectionalCurvature,
    `verifiedConnectedSum, `verifiedSmoothMetric, `verifiedTangentMetric,
    `verifiedBlowUpMetric, `verifiedTwistedCoordinateGoal, `ReleaseSanity.occupied,
    `ReleaseSanity.dimensions, `ReleaseSanity.allTangentPairs, `ReleaseSanity.sanity,
    `ReleaseSanity.allCharts, `Twisted.Incidence.SumModel.radial_orientation]
  for n in names do
    unless fresh.contains n do throw <| IO.userError s!"Expected project theorem {n}"
    let (_, s) := ((CollectAxioms.collect n).run replayed).run {}
    for ax in s.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"Disallowed dependency {ax} of {n}"
    IO.println s!"Replayed {n} with axioms {s.axioms}"
  let walk : CollectAxioms.M Unit := fresh.toList.forM (fun p => CollectAxioms.collect p.1)
  let (_, allDeps) := (walk.run replayed).run {}
  for ax in allDeps.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Disallowed dependency {ax} in replayed declarations"
  IO.println s!"Transitive axioms of all {fresh.size} replayed declarations: {allDeps.axioms}"
  IO.println "Kernel replay succeeded."

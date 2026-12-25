import Section13
import Lean.Util.CollectAxioms
#print Twisted.Weighted.Patch
#print Twisted.Weighted.Source
#check @Twisted.Weighted.source_limit
#print axioms Twisted.Weighted.Coeff.converges
#print axioms Twisted.Weighted.Coframe.loss_bound
#print axioms Twisted.Weighted.Pointwise.regular
#print axioms Twisted.Weighted.Source.radial
#print axioms Twisted.Weighted.source_limit
-- Lean obtains transitive dependencies from the checked environment.
-- Rejection is an elaboration error. A missing declaration also fails.
set_option maxHeartbeats 0 in
run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Lean.Name := [
    ``Twisted.Weighted.size_smul,
    ``Twisted.Weighted.compact_coercivity,
    ``Twisted.Weighted.Patch.joint,
    ``Twisted.Weighted.Patch.continuous_gap,
    ``Twisted.Weighted.Patch.loss_le,
    ``Twisted.Weighted.Patch.regularAt,
    ``Twisted.Weighted.Pointwise.regular,
    ``Twisted.Weighted.row_square,
    ``Twisted.Weighted.Coframe.loss_bound,
    ``Twisted.Weighted.Coeff.entries_continuous,
    ``Twisted.Weighted.Coeff.continuous_value,
    ``Twisted.Weighted.Coeff.converges,
    ``Twisted.Weighted.Coeff.Controlled.bound,
    ``Twisted.Weighted.Source.at_regular,
    ``Twisted.Weighted.Source.radial,
    ``Twisted.Weighted.source_limit]
  for decl in roots do
    let deps ← Lean.collectAxioms decl
    for dep in deps do
      unless allowed.contains dep do
        throwError "Rejected dependency {dep} in {decl}"
  Lean.logInfo m!"Axiom audit passed for {roots.length} declarations."

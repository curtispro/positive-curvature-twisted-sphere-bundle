import Section10
import Lean.Util.CollectAxioms
#print Twisted.Longitude.passage
#print Twisted.Longitude.kernel
#check @Twisted.Longitude.passage_eq
#check @Twisted.Longitude.solve_passage
#check @Twisted.Longitude.both_signs
#print axioms Twisted.Longitude.angle_ratios
#print axioms Twisted.Longitude.both_signs
#print axioms Twisted.Longitude.integral_eq_arccos
#print axioms Twisted.Longitude.passage_eq
#print axioms Twisted.Longitude.passage_smooth
#print axioms Twisted.Longitude.solve_passage
-- Lean obtains transitive dependencies from the checked environment.
-- Rejection is an elaboration error. A missing declaration also fails.
set_option maxHeartbeats 0 in
run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Lean.Name := [
    ``Twisted.Longitude.argument_sq,
    ``Twisted.Longitude.argument_range,
    ``Twisted.Longitude.argument_derivative,
    ``Twisted.Longitude.angle_derivative,
    ``Twisted.Longitude.angle_continuous,
    ``Twisted.Longitude.angle_self,
    ``Twisted.Longitude.integrable_endpoint,
    ``Twisted.Longitude.integral_endpoint,
    ``Twisted.Longitude.integrable,
    ``Twisted.Longitude.integral_eq_arccos,
    ``Twisted.Longitude.integral_eq_angle,
    ``Twisted.Longitude.cos_angle,
    ``Twisted.Longitude.sin_angle,
    ``Twisted.Longitude.cos_integral,
    ``Twisted.Longitude.sin_integral,
    ``Twisted.Longitude.integral_one,
    ``Twisted.Longitude.angle_ratios,
    ``Twisted.Longitude.modes_smooth,
    ``Twisted.Longitude.modes_one,
    ``Twisted.Longitude.modes_trig,
    ``Twisted.Longitude.kernel_smooth,
    ``Twisted.Longitude.kernel_diagonal,
    ``Twisted.Longitude.realize,
    ``Twisted.Longitude.increment_eq,
    ``Twisted.Longitude.phase_formula,
    ``Twisted.Longitude.passage_eq,
    ``Twisted.Longitude.passage_smooth,
    ``Twisted.Longitude.passage_diagonal,
    ``Twisted.Longitude.solve_passage,
    ``Twisted.Longitude.both_signs]
  for decl in roots do
    let deps ← Lean.collectAxioms decl
    for dep in deps do
      unless allowed.contains dep do
        throwError "Rejected dependency {dep} in {decl}"
  Lean.logInfo m!"Axiom audit passed for {roots.length} declarations."

import Section6
import Lean.Util.CollectAxioms
#print Twisted.Polar.Matching
#print Twisted.Polar.HarmonicGauge
#print Twisted.Polar.CollarError
#check @Twisted.Polar.standard_of_harmonic_gauge
#print Twisted.Polar.GaugeAt
#check @Twisted.Polar.standard_of_gauge
#check @Twisted.Polar.standard_of_matching
#check @Twisted.Polar.normalized_moments
#check @Twisted.Polar.radial_gain
#print axioms Twisted.Polar.Matching.period
#print axioms Twisted.Polar.normalized_moments
#print axioms Twisted.Polar.radial_gain
#print axioms Twisted.Polar.standard_of_gauge
#print axioms Twisted.Polar.standard_of_harmonic_gauge
#print axioms Twisted.Polar.standard_of_matching
#print axioms Twisted.Radial.Scaled.J_time
#print axioms Twisted.Radial.Scaled.slope_eq
-- Lean obtains transitive dependencies from the checked environment.
-- Rejection is an elaboration error. A missing declaration also fails.
set_option maxHeartbeats 0 in
run_cmd do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Lean.Name := [
    ``Twisted.Radial.Scaled.radial_zero,
    ``Twisted.Radial.Scaled.radial_pi,
    ``Twisted.Radial.Scaled.radial_den,
    ``Twisted.Radial.Scaled.radial_reflection,
    ``Twisted.Radial.Scaled.radial_interior,
    ``Twisted.Radial.Scaled.radial_closed,
    ``Twisted.Radial.Scaled.orbit_a,
    ``Twisted.Radial.Scaled.orbit_b,
    ``Twisted.Radial.Scaled.radial_deriv,
    ``Twisted.Radial.Scaled.dot_radial,
    ``Twisted.Radial.Scaled.radial_cont,
    ``Twisted.Radial.Scaled.speed_cont,
    ``Twisted.Radial.Scaled.density_cont,
    ``Twisted.Radial.Scaled.radialH_formula,
    ``Twisted.Radial.Scaled.radialH_ae,
    ``Twisted.Radial.Scaled.radialH_int,
    ``Twisted.Radial.Scaled.time_integral,
    ``Twisted.Radial.Scaled.J_time,
    ``Twisted.Radial.Scaled.time_gain,
    ``Twisted.Radial.Scaled.remove_zero,
    ``Twisted.Radial.Scaled.slope_continuous,
    ``Twisted.Radial.Scaled.slope_eq,
    ``Twisted.Radial.Scaled.slope_left,
    ``Twisted.Radial.Scaled.slope_right,
    ``Twisted.Polar.reflected,
    ``Twisted.Polar.mean_int,
    ``Twisted.Polar.mean_mass,
    ``Twisted.Polar.collar_error,
    ``Twisted.Polar.radial_gain,
    ``Twisted.Polar.exact_reference,
    ``Twisted.Polar.both_weights,
    ``Twisted.Polar.normalized_moments,
    ``Twisted.Polar.Matching.error,
    ``Twisted.Polar.Matching.gain,
    ``Twisted.Polar.Matching.facts,
    ``Twisted.Polar.standard_of_matching,
    ``Twisted.Polar.Matching.period,
    ``Twisted.Polar.standard_of_gauge,
    ``Twisted.Polar.cos_mass,
    ``Twisted.Polar.sin_mass,
    ``Twisted.Polar.harmonic_mean,
    ``Twisted.Polar.HarmonicGauge.average,
    ``Twisted.Polar.CollarError.matching,
    ``Twisted.Polar.standard_of_harmonic_gauge]
  for decl in roots do
    let deps ← Lean.collectAxioms decl
    for dep in deps do
      unless allowed.contains dep do
        throwError "Rejected dependency {dep} in {decl}"
  Lean.logInfo m!"Axiom audit passed for {roots.length} declarations."

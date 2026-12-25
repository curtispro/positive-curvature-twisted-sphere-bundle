"""Regenerate or compare the two Lean entry points and list the public theorems."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
order = ["Target", "Standard", "Geometry", "Overlap", "Gram", "Manifold", "Intrinsic", "MetricOpen", "Cylinder", "Radial",
         "FixedReference", "IntegralProof", "RadialIntegral", "RadialPolynomial", "Background", "Interpolation", "Band", "Moments",
         "BlockBounds", "UniformBand", "Assembly", "RadialFTC", "TimeFTC", "Bumps",
         "Filling", "Trim", "SmoothAverage", "LocalTrim", "SmoothCorrection", "Conformal",
         "MovingJet", "DerivativeData", "Linearization", "LiftComponents", "Construction", "StandardBridge"]
order += ['SpinFlow', 'HopfCoords', 'RoundCylinder', 'OrbitMetric', 'PolarExtension', 'RoundCharts', 'RoundFrame', 'AtanSquare', 'CoreDepth', 'SmoothLift', 'CoreJet', 'CoreHessian', 'AngularCharts', 'ScalarJet', 'ScaledTaylor', 'CompactTaylor', 'EndTransfer', 'BandRealization', 'BandBridge', 'Prepared', 'CurvatureJet', 'CoreShift', 'CoreGain', 'CompactFrames', 'FrameNormalization', 'JointSection', 'CoreTrace', 'FixedFrames', 'Abel', 'CoreControl', 'LocalGeometry', 'GraphLines', 'UnitRemainder', 'ChartTensors', 'ChartLinear', 'ChartQuadratic', 'ChartPullback', 'ChartCurvature', 'FrameCover', 'Geometric', 'Perturbation', 'GaugeMoment', 'AbelRegularity']
found = {p.stem for p in (root/"Twisted").glob("*.lean") if p.stem != "Solution"}
if set(order) != found or len(order) != len(found):
    sys.exit("Review the list of modules: " + str(found ^ set(order)))
parts = ["""import Mathlib
import Lean.Util.CollectAxioms

/-!
# Positive sectional curvature on the twisted sphere bundle

Standalone conditional development for Draft III with an axiom check.
Lean and Mathlib v4.24.0. This source does not
prove the closed goal Twisted.Atlas.StandardTarget. The key result
Twisted.standard_of_limit takes explicit hypotheses on the reference
coefficient and the sequence of perturbed metrics.
-/
"""]
seen = {"Mathlib"}
public = []
private = []
for name in order:
    code = (root / "Twisted" / (name + ".lean")).read_text(encoding="utf-8")
    imports = re.findall(r"^import (\S+)", code, re.M)
    if not imports or not set(imports).issubset(seen):
        sys.exit("Out of order dependency in " + name)
    seen.add("Twisted." + name)
    body = re.sub(r"^import .*\n", "", code, flags=re.M).strip()
    clean = re.sub(r"/-.*?-/", "", body, flags=re.S)
    clean = re.sub(r"--[^\n]*", "", clean)
    if re.search(r"\b(sorry|sorryAx|admit|axiom|axioms|native_decide|unsafe|extern|implemented_by|run_tac|run_cmd|opaque)\b", clean):
        sys.exit("Review proof placeholder or trust boundary in " + name)
    stack = []
    for line in clean.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line in ("noncomputable section", "section"):
            stack.append("")
        elif line == "end" or line.startswith("end "):
            if not stack or stack.pop() != line[3:].strip():
                sys.exit("Unbalanced section in " + name)
        m = re.match(r"^(?:@\[[^]]*\] )?(private )?(?:theorem|lemma) (\S+)", line)
        if m:
            target = ".".join(filter(None,stack+[m[2]]))
            (private if m[1] else public).append(target)
    if stack:
        sys.exit("Unclosed section in " + name)
    parts.append("-- Twisted/" + name + ".lean\n\n" + body + "\n")
if len(public) != len(set(public)) or "Twisted.standard_of_estimates" not in public:
    sys.exit("The public theorem list is incomplete or ambiguous")
roots = ["Twisted.Atlas.StandardTarget", "Twisted.Atlas.Target", "Twisted.RemainingGoal"] + public
intro = """set_option autoImplicit false

-- The types and ordinary premises must be inspected separately from the axiom audit.
#print Twisted.Atlas.StandardTarget
#print Twisted.Atlas.Compatible
#print Twisted.Atlas.sectionalAt
#print Twisted.Atlas.curvature
#print Twisted.Atlas.IsMetric
#print Twisted.Atlas.Frame
#print Twisted.RemainingGoal
#print Twisted.Construction
#print Twisted.Cylinder
#print Twisted.Data
#print Twisted.Background.Model
#print Twisted.Reference
#print Twisted.ReferenceFacts
#print Twisted.Radial.IntegralBounds
#print Twisted.Budget
#print Twisted.Angular
#print Twisted.MomentFacts
#print Twisted.Lift
#print Twisted.Filling
#print Twisted.Collar
#print Twisted.DualBumps
#print Twisted.TimeEquation
#print Twisted.RadialEquation
#print Twisted.Linearization
#print Twisted.InputBounds
#print Twisted.PointwiseFacts
#print Twisted.smallPrefixes
#print Twisted.TrimControl
#print Twisted.ConformalData
#print Twisted.RegularAverages
#print Twisted.CutoffData
#print Twisted.ComponentData
#print Twisted.Atlas.Variation
#print Twisted.RegularSource
#print Twisted.Cylinder.RegularInjective
#print Twisted.BandRegularity
#print Twisted.DerivativeData
#print Twisted.MovingJets
#print Twisted.Motion.ThirdOrder
#print Twisted.Motion.Far
#print Twisted.Motion.Core
#print Twisted.Motion.OnGraph
#print Twisted.Motion.GraphPath
#print Twisted.Perturbation
#print Twisted.PerturbationsAt
#print Twisted.Motion.LocalGeometry
#print Twisted.Motion.Direction
#print Twisted.BandRealization.Isotopy.BandData
#print Twisted.RoundLimit
#print Twisted.Completion
#print Twisted.Remainder
#check @Twisted.construction_estimate
#check @Twisted.target_of_remaining
#check @Twisted.standard_of_estimates
#print axioms Twisted.Atlas.StandardTarget
#print axioms Twisted.Atlas.IsMetric.gram_pos
#print axioms Twisted.Radial.certified_reference_gain
#print axioms Twisted.Fill.exists_filling
#print axioms Twisted.Atlas.chartQuotient_compact
#print axioms Twisted.linearization_of_components
#print axioms Twisted.remainder_of_movingJets
#print axioms Twisted.Atlas.surface_smooth
#print axioms Twisted.Atlas.surface_t2
#print axioms Twisted.Atlas.surface_dimension
#print axioms Twisted.Atlas.surface_pathConnected
#print axioms Twisted.Atlas.IsMetric.open_family
#print axioms Twisted.Atlas.IsMetric.smoothMetric
#print axioms Twisted.Atlas.IsMetric.smoothMetric_pullback
#print axioms Twisted.Atlas.IsMetric.coeffs_eq
#print axioms Twisted.Atlas.StandardTarget.intrinsic
#print axioms Twisted.RegularSource.trimmed
#print axioms Twisted.SmoothTrimmed.smoothRadial
#print axioms Twisted.SmoothTrimmed.smoothTime
#print axioms Twisted.Data.canonical_components
#print axioms Twisted.Conformal.prepare
#print axioms Twisted.Radial.certified_integral_gain
#print axioms Twisted.Radial.Scaled.orbit_gain
#print axioms Twisted.intrinsic_of_construction
#print axioms Twisted.standard_of_estimates
#print axioms Twisted.Atlas.core_trace_gain
#print axioms Twisted.Atlas.choose_core_constant
#print axioms Twisted.Motion.LocalGeometry.remainder
#print axioms Twisted.geometric_estimate
#print axioms Twisted.Abel.solve
#print axioms Twisted.Hopf.regularCharts
#print axioms Twisted.Hopf.AngularCharts.regular_of_chosen
#print axioms Twisted.Motion.chartCovariance
#print axioms Twisted.Abel.solve_smooth
#print axioms Twisted.periodMean_of_gauge
#print axioms Twisted.standard_of_limit
#check @Twisted.geometric_estimate
#check @Twisted.standard_of_limit
"""
rules = (root / "checks" / "union.in").read_text(encoding="utf-8")
gate = rules.replace("PROOF_NAMES", ",\n    ".join(chr(96)*2 + n for n in roots))
audit = intro + "\n" + gate
parts.append(audit)
artifacts = {
    "TwistedStandard.lean": "\n".join(parts),
    "Audit.lean": "import Twisted\nimport Lean.Util.CollectAxioms\n\n"+audit,
    "checks/theorems.txt": "\n".join(public)+"\n",
}
if sys.argv[1:] not in ([],["--write"]):
    sys.exit("Usage: python3 checks/assemble.py [--write]")
for name, content in artifacts.items():
    target = root/name
    if sys.argv[1:]:
        target.write_text(content,encoding="utf-8")
    if not target.exists() or target.read_text(encoding="utf-8") != content:
        sys.exit("Stale " + name + ". Regenerate with python3 checks/assemble.py --write")
print(f"{len(order)} modules, {len(public)} public theorem names, {len(private)} private helpers.")
print("Standalone, audit and theorem list agree with the modular sources. This is a source check.")

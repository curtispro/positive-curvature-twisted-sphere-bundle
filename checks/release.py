"""Create the final audit module only once an actual Solution.lean is present."""
from pathlib import Path
import sys
root = Path(__file__).resolve().parents[1]
if not (root/"Twisted/Solution.lean").is_file():
    sys.exit("No closed proof. The project does not provide Twisted/Solution.lean. "
             "The theorem standard_of_estimates has hypotheses.")
gate = (root/"checks/axioms.in").read_text()
print("""import Twisted.Solution
import Lean.Util.CollectAxioms
set_option autoImplicit false

-- The @ disables implicit insertion. A theorem of the form P → Target fails.
theorem verifiedTwistedCoordinateGoal : Twisted.Atlas.StandardTarget :=
  @Twisted.positiveSectionalCurvature

#print Twisted.Atlas.StandardTarget
#check @Twisted.positiveSectionalCurvature
#print axioms verifiedTwistedCoordinateGoal
#check @Twisted.positiveSectionalCurvature_intrinsic
#print axioms Twisted.positiveSectionalCurvature_intrinsic
""")
print(gate.replace("PROOF_NAMES", "``Twisted.Atlas.StandardTarget, ``Twisted.positiveSectionalCurvature, ``verifiedTwistedCoordinateGoal, ``Twisted.positiveSectionalCurvature_intrinsic"))

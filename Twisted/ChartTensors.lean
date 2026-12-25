import Twisted.Intrinsic
import Twisted.CurvatureJet

/-! Directional forms for the curvature calculation in a single chart. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas

-- Cache the standard nested operator-space instances locally to this namespace.
scoped instance coordNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
scoped instance coordSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
scoped instance coordNorm2 : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
scoped instance coordSpace2 : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

def firstD (g : Tensor) (c : Chart) (p a b w : X) : ℝ :=
  fderiv ℝ (coordinateForm g c) p w a b

def secondD (g : Tensor) (c : Chart) (p a b w z : X) : ℝ :=
  fderiv ℝ (fderiv ℝ (coordinateForm g c)) p z w a b

def mixedGamma (g : Tensor) (c : Chart) (p i j a : X) : ℝ :=
  (firstD g c p j a i + firstD g c p i a j - firstD g c p i j a) / 2

def raiseVec (h : Tensor) (c : Chart) (p : X) (F : X → ℝ) : X :=
  fun i => ∑ j : I4, h c p i j * F (e j)

def gammaVec (g h : Tensor) (c : Chart) (p i j : X) : X :=
  raiseVec h c p (mixedGamma g c p i j)

def gammaPair (g h : Tensor) (c : Chart) (p i j k l : X) : ℝ :=
  mixedGamma g c p i j (gammaVec g h c p k l)

def curvLin (g : Tensor) (c : Chart) (p i j k l : X) : ℝ :=
  (secondD g c p j k i l + secondD g c p i l j k -
   secondD g c p j l i k - secondD g c p i k j l) / 2

def curvQuad (g h : Tensor) (c : Chart) (p i j k l : X) : ℝ :=
  gammaPair g h c p i l j k - gammaPair g h c p i k j l

end Twisted.Atlas
end

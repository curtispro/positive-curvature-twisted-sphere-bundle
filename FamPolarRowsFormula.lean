import FamPolarFirstResult
import FamCoreBackResult
/- The actual derivative of covariant curvature only requires a first
jet of the background. No second derivative of a moving cutoff appears. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreRow (R Four tang Param sign)

abbrev M := I4 → I4 → ℝ
abbrev D := I4 → I4 → I4 → ℝ
abbrev J := M × D

def jet (g : Atlas.Tensor) (c : Chart) (x : X) : J := (g c x, dg g c x)
def Γ (d : D) (i j k : I4) := (d j k i + d i k j - d i j k)/2

def mat (g h : J) (s : ℝ) : Matrix I4 I4 ℝ :=
  Matrix.of fun i j => g.1 i j + s*h.1 i j

def gamma (g h : J) (s : ℝ) (i j k : I4) := Γ g.2 i j k + s*Γ h.2 i j k

def paired (g h : J) (s : ℝ) (i j k l : I4) :=
  ∑ a : I4, ∑ b : I4, gamma g h s i j a * (mat g h s)⁻¹ a b * gamma g h s k l b

def lin (d : Four) (i j k l : I4) :=
  (d j k i l + d i l j k - d j l i k - d i k j l)/2

def entry (g h : J) (d : Four) (s : ℝ) (i j k l : I4) :=
  s * lin d i j k l + paired g h s i l j k - paired g h s i k j l

def H (g h : Atlas.Tensor) (c : Chart) (x : X) : Four :=
  fun i j k l => deriv (fun s => R g h c x s i j k l) 0

variable {g h : Atlas.Tensor} (hg : Variation g) (hh : Variation h) (c : Chart) (x : X)

include hg hh in
theorem contract_formula (s : ℝ) (i j k l : I4) :
    contract (family g h 0 s) (inverseField (family g h 0 s)) c x i j k l =
      paired (jet g c x) (jet h c x) s i j k l := by
  have hm : matrixAt (family g h 0 s) c x = mat (jet g c x) (jet h c x) s := by
    ext a b
    simp [matrixAt,family,mat,jet]
  have hz (i j k : I4) : christoffel 0 c x i j k = 0 := by simp [christoffel,dg,partialD]
  simp only [contract,christoffel_family hg hh zero_variation,hz,mul_zero,add_zero,inverseField,hm]
  rfl

include hg hh in
theorem curvature_formula (s : ℝ) (i j k l : I4) :
    R g h c x s i j k l = lin (ddg g c x) i j k l +
      entry (jet g c x) (jet h c x) (ddg h c x) s i j k l := by
  have hz (i j k l : I4) : ddg 0 c x i j k l = 0 := by simp [ddg,dg,partialD]
  simp only [R,curvature,ddg_family hg hh zero_variation,hz,mul_zero,add_zero,
    contract_formula hg hh,entry,lin]
  ring

include hg hh in
theorem derivative_formula (i j k l : I4) :
    H g h c x i j k l =
      deriv (fun s => entry (jet g c x) (jet h c x) (ddg h c x) s i j k l) 0 := by
  simp only [H,curvature_formula hg hh,deriv_const_add]

theorem germ_jets {h k : Atlas.Tensor} {c : Chart} {x : X}
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = k c y i j) :
    jet h c x = jet k c x ∧ ddg h c x = ddg k c x := by
  have hd (i j k' : I4) : (fun y => dg h c y i j k') =ᶠ[𝓝 x] (fun y => dg k c y i j k') := by
    have hi : (fun y => h c y i j) =ᶠ[𝓝 x] (fun y => k c y i j) := he.mono fun _ hy => hy i j
    filter_upwards [hi.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L : X →L[ℝ] ℝ => L (Atlas.e k')) hy
  refine ⟨Prod.ext (funext fun i => funext (he.self_of_nhds i)) ?_,?_⟩
  · exact funext fun i => funext fun j => funext fun k' => (hd i j k').eq_of_nhds
  funext i j k' l
  exact congrArg (fun L : X →L[ℝ] ℝ => L (Atlas.e l)) ((hd i j k').fderiv_eq (𝕜:=ℝ))

end Twisted.Metric10.PolarRows
end

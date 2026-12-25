import FamCollarSection
import FamReference

/-! Recover the limiting probe from the actual round graph jet. Every
component except the four entries paired with the flat wedge drops out
of this minimization. We retain the four entries in a symmetric matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace Twisted.FamCollar
open Geo PolarCalculation ScaledBlocks Weighted LabelExtension

def bil (B : Blocks) (u v : Vec) :=
  B.A₁*u 1*v 1 + B.B₁*(u 1*v 0+u 0*v 1) + B.R₁*u 0*v 0 +
  B.A₂*u 2*v 2 + B.B₂*(u 2*v 4+u 4*v 2) + B.R₂*u 4*v 4 + B.A₃*u 3*v 3

def polarized (B : Blocks) : Quadratic where
  toFun u := {
    toFun := bil B u
    map_add' := by intro v w; simp only [bil,Pi.add_apply]; ring
    map_smul' := by
      intro r v
      simp only [bil,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }
  map_add' := by intro u v; ext w; simp [bil]; ring
  map_smul' := by intro r u; ext w; simp [bil]; ring

theorem polarized_symm (B : Blocks) (u v : Vec) : polarized B u v = polarized B v u := by
  change bil B u v = bil B v u
  unfold bil
  ring

theorem polarized_value (B : Blocks) (v : Vec) : polarized B v v = B.value v := by
  change bil B v v = _
  unfold bil Blocks.value ScaledBlocks.form
  ring

theorem actual_polar (t : ℝ) :
    polarized (interiorBlocks t) = Probe.polar t (interiorBlocks t).A₃ := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [Probe.polar_apply]
  change bil (interiorBlocks t) u v = _
  simp only [bil,interiorBlocks,cyclic,ang₁,ang₂,off₁,off₂,curv₁,curv₂,curv₃,
    lam₁,lam₂,lam₃,d₁,d₂,d₃]
  ring

variable {t : ℝ} (δ : ℝ) (ht : regular t) (q : Label)

def roundProbe := Probe.actualReference δ (interiorBlocks t).A₃ ht q

theorem roundProbe_B : (roundProbe δ ht q).B = polarized (interiorBlocks t) :=
  (actual_polar t).symm

theorem roundProbe_pos : (roundProbe δ ht q).definite := by
  intro v hv
  rw [roundProbe_B,polarized_value]
  exact interior_pos ht _ hv

theorem roundProbe_jet (v : Vec) (hv : v 3 = 0) :
    let P := roundProbe δ ht q
    P.fixed+P.B v v+2*mixedRow P.H v = physicalJet δ ht q (-v 2) (v 1) (v 0) (v 4) :=
  Probe.eval_reference t (interiorBlocks t).A₃ _ _ _ _ _ v hv

theorem roundProbe_value : (roundProbe δ ht q).value = Geo.coefficient δ t q := by
  rw [roundProbe,Probe.actual_minimum _ (third_pos ht),geometricQ_eq]

/-- A concrete reference for the probe sequence on regular labels. -/
def referenceProbe (z : Probe.Domain) : Probe := by
  classical
  exact if h : z ∈ regularLabels then roundProbe First9.width h.1 ⟨z.2,h.2⟩
    else ⟨0,0,0⟩

theorem reference_definite (z : Probe.Domain) (hz : z ∈ regularLabels) :
    (referenceProbe z).definite := by
  rw [referenceProbe,dif_pos hz]
  exact roundProbe_pos _ _ _

theorem reference_value (t : ℝ) (h : regular t) (p : Label) :
    Probe.source referenceProbe t p = Geo.base.Q t p := by
  have hz : (t,p.val) ∈ regularLabels := ⟨h,p.property⟩
  rw [Probe.source,referenceProbe,dif_pos hz]
  exact roundProbe_value First9.width h p

end Twisted.FamCollar
end




import FamPassKoszulJets
import FamEndFrameAtlas
import FamPolarFirstWindow

/-! The three angular coefficients in the unscaled frame. The bound
comes from the original smooth pole tensors on the compact sphere.
Rotating either the frame or the normal angle costs no growing factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Glide End8 Filter Topology Schedule Spin
open scoped ContDiff Pole

def branchH (j : Bool) : Side := if j then .plus else .minus
def argH (θ : ℝ) (i : I4) : Pole.Pair :=
  Pole.rotate (-(2*θ)) ![Atlas.e i 3,Atlas.e i 2]
def angularH (j : Bool) (L : X → ℝ) (i k : I4) (y : X) :=
  Pass.poleTensor (branchH j) (rotateI (-L y) y) Pole.axis (argH (-L y) i) (argH (-L y) k)

theorem angularH_eq (j : Bool) (L : X → ℝ) (i k : I4) (q : Label) :
    angularH j L i k q.val =
      Pass.pole (branchH j) (spinI (-L q.val) q) Pole.axis
        (argH (-L q.val) i) (argH (-L q.val) k) := by
  rw [angularH,show rotateI (-L q.val) q.val = (spinI (-L q.val) q).val from rfl,
    Pass.poleTensor_eq,Pole.asContinuous_apply]

theorem argH_smooth (i : I4) : ContDiff ℝ ∞ (fun θ => argH θ i) := by
  apply contDiff_pi.mpr
  intro l
  fin_cases l <;> simp [argH,Pole.rotate] <;> fun_prop

theorem angularH_smooth (j : Bool) {L : X → ℝ} (h : ContDiff ℝ ∞ L) (i k : I4) :
    ContDiff ℝ ∞ (angularH j L i k) := by
  have hv := ((Pass.poleTensor_smooth (branchH j)).comp
    (rotateI_smooth.comp (h.neg.prodMk contDiff_id))).clm_apply (contDiff_const (c:=Pole.axis))
  exact (hv.clm_apply ((argH_smooth i).comp h.neg)).clm_apply ((argH_smooth k).comp h.neg)

theorem argH_zero (θ : ℝ) (i : I4) (hi : i = 0 ∨ i = 1) : argH θ i = 0 := by
  funext m
  rcases hi with rfl|rfl <;> fin_cases m <;> simp [argH,Atlas.e,Pole.rotate]

theorem argH_norm (θ : ℝ) (i : I4) : argH θ i ∈ Metric.closedBall (0:Pole.Pair) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  fin_cases i <;> fin_cases l <;>
    simp [argH,Pole.rotate,Atlas.e,Real.norm_eq_abs,Real.abs_sin_le_one,Real.abs_cos_le_one]

theorem angularH_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j L i k (q : Label), |angularH j L i k q.val| ≤ C := by
  letI : CompactSpace Label := compact_labels
  let S := (Set.univ : Set Label) ×ˢ
    (Metric.closedBall (0:Pole.Pair) 1 ×ˢ Metric.closedBall (0:Pole.Pair) 1)
  have hc : IsCompact S := isCompact_univ.prod ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _))
  let f := fun z : Label × Pole.Pair × Pole.Pair => fun j : Bool =>
    Pass.poleTensor (branchH j) z.1.val Pole.axis z.2.1 z.2.2
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    exact ((((Pass.poleTensor_smooth (branchH j)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_const).clm_apply
        continuous_snd.fst).clm_apply continuous_snd.snd
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro j L i k q
  let z := (spinI (-L q.val) q,argH (-L q.val) i,argH (-L q.val) k)
  have hz : z ∈ S := ⟨Set.mem_univ _,argH_norm _ _,argH_norm _ _⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f z) j).trans ((hC z hz).trans (le_max_left _ _))

variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) (n : ℕ) (j : Bool) (c : Chart) {x : X}

def radiusH (x : X) := (pole e n j c x).1
def entryH (i k : I4) (x : X) := angularH j (shift Y j n) i k (pole e n j c x).2

theorem entryH_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
      (e : Y.Active) n j c (x : X), Atlas.w x ≠ 0 → ∀ i k, |entryH e n j c i k x| ≤ C := by
  obtain ⟨C,hC,h⟩ := angularH_bound
  refine ⟨C,hC,?_⟩
  intro u ρ K F Y e n j c x hx i k
  rw [entryH,pole_eq e n j c hx]
  exact h _ _ _ _ _

end Twisted.EndFrame
end


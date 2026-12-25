import FamPoleSpin

/- Extension of the two Abel profiles by zero on all of the physical spin sphere. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Real Resonant
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {p : Choice} {ρ u : ℝ}

def field (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X) : ℂ :=
  pos n x * P.f i true (h x) + neg n x * P.f i false (h x)

lemma spin (P : Profiles (n+3) p ρ u) (i : Side) (t : ℝ) (x : Atlas.X) :
    field P i (rotateI t x) = wave t * field P i x := by
  have he : h (rotateI t x) = h x := by rw [h,h,z_I]
  rw [field,field,pos_spin,neg_spin,he,mul_add,mul_assoc,mul_assoc (wave t)]

lemma h_left (t : ℝ) (x : Atlas.X) : h (left t x) = h x := by rw [h,h,z_left]

lemma h_continuous : Continuous h := by unfold h z; fun_prop

lemma zero (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X)
    (hx : h x ∉ Set.Ioo (u/2) (1-ρ/4)) : field P i x = 0 := by
  have hz (e : Bool) : P.f i e (h x) = 0 := by
    by_contra hh
    exact hx (P.support i e (subset_tsupport _ hh))
  simp [field,hz]

lemma south (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X)
    (hx : z x ≤ 0) : field P i x = 0 := by
  apply zero
  rw [h,max_eq_right hx]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,sqrt_one]
  exact fun h => by linarith [h.2]

lemma cap (hu : 0 < u) (P : Profiles (n+3) p ρ u) (i : Side) (x : Atlas.X)
    (hx : 1 ≤ z x) : field P i x = 0 := by
  apply zero
  rw [h,max_eq_left (by linarith : 0 ≤ z x),Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
  exact fun h => by linarith [h.1]

lemma factors {x : Atlas.X} (h₁ : 0 < z x) (h₂ : z x < 1) (n : ℕ) :
    ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ (pos n) x ∧ ContDiffAt ℝ ∞ (neg n) x := by
  have hz : ContDiffAt ℝ ∞ z x := by unfold z; fun_prop
  have hp : 0 < 1-z x ^ 2 := by nlinarith
  have hh : ContDiffAt ℝ ∞ h x := by
    apply ((contDiffAt_const.sub (hz.pow 2)).sqrt hp.ne').congr_of_eventuallyEq
    filter_upwards [hz.continuousAt.eventually (lt_mem_nhds h₁)] with r hr
    rw [h,max_eq_left (le_of_lt hr)]
  have hg : ContDiffAt ℝ ∞ g x := (contDiffAt_const.add hz).sqrt (by linarith)
  have hk : ContDiffAt ℝ ∞ k x := (contDiffAt_const.sub hz).sqrt (by linarith)
  have hu : ContDiffAt ℝ ∞ lon x  := by
    unfold lon; simp only [div_eq_mul_inv]
    exact (U_smooth.contDiffAt.mul V_smooth.contDiffAt).mul (
      (Complex.ofRealCLM.contDiff.comp_contDiffAt x hh).inv (Complex.ofReal_ne_zero.mpr
      (by rw [h,max_eq_left h₁.le]; exact (sqrt_pos.mpr hp).ne')))
  have hf : ContDiffAt ℝ ∞ (fun t => U t / (g t : ℂ)) x :=
    by simp only [div_eq_mul_inv]; exact U_smooth.contDiffAt.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt x hg).inv (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by linarith : 0 < 1+z x)).ne'))
  have hb : ContDiffAt ℝ ∞ (fun t => V t / (k t : ℂ)) x :=
    by simp only [div_eq_mul_inv]; exact V_smooth.contDiffAt.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt x hk).inv (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by linarith : 0 < 1-z x)).ne'))
  exact ⟨hh,hf.mul (hu.pow _),Complex.conjCLE.contDiff.comp_contDiffAt x (hb.mul (hu.pow _))⟩

lemma smooth (hu : 0 < u) (hρ : 0 < ρ) (P : Profiles (n+3) p ρ u) (i : Side) :
    ContDiff ℝ ∞ (field P i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : h x ∈ Set.Icc (u/2) (1-ρ/4)
  · have h₁ : 0 < z x := by
      by_contra! hx'
      have he : h x = 1 := by simp [h,max_eq_right hx']
      linarith [hx.2]
    have h₂ : z x < 1 := by
      by_contra! hx'
      have he : h x = 0 := by rw [h,max_eq_left h₁.le,Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
      linarith [hx.1]
    obtain ⟨ha,hb,hc⟩ := factors h₁ h₂ n
    exact (hb.mul ((P.smooth i true).comp_contDiffAt x ha)).add
      (hc.mul ((P.smooth i false).comp_contDiffAt x ha))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [h_continuous.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)]
      with y hy
    exact zero P i y (fun hm => hy (Set.Ioo_subset_Icc_self hm))

end Twisted.Schedule.Spin.BandJet
end

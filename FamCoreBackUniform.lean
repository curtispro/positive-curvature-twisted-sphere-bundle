import FamCoreBackContinuous
/- The strict center inequality persists simultaneously in every chart
   point and for every choice of cutoff widths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate

open ScaledBlocks (Vec)

def Safe (a p : ℝ) (c : Chart) (x : X) :=
  0 < disc a p c x ∧ detB a p c x ≠ 0

theorem safe_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ c : Chart, ∀ x ∈ Metric.closedBall (0:X) 1,
      Atlas.w x=0 → Safe a (amplitude n) c x := by
  apply eventually_all.mpr
  intro c
  have hk : IsCompact (Metric.closedBall (0:X) 1 ∩ {x | Atlas.w x=0}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_eq w_smooth.continuous continuous_const)
  have he : ∀ᶠ p in 𝓝 (0:ℝ), ∀ x ∈ Metric.closedBall (0:X) 1 ∩ {x | Atlas.w x=0},
      Safe a p c x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hz : Atlas.w x=0 := hx.2
    have hh (i : I4) := (CoreRow.horiz_joint ha c (Atlas.e i)).continuous
    have hb : Continuous (fun z : ℝ × X => detB a z.1 c z.2) := by
      unfold detB area
      simp only [baseLinear,LinearMap.coe_mk,AddHom.coe_mk]
      fun_prop
    have hn : detB a 0 c x ≠ 0 := by
      intro h
      have h' := det_sq a c x
      rw [h] at h'
      nlinarith [sq_pos_of_pos (fpos x)]
    exact ((disc_cont ha c (t:=(0,x)) hz).eventually (lt_mem_nhds (disc_pos ha c hz))).and
      ((hb.continuousAt (x:=(0,x))).eventually_ne hn)
  filter_upwards [decays.eventually he] with n hn x hx hw
  exact hn x ⟨hx,hw⟩

def chartForm (a p : ℝ) (c : Chart) (x : X) (M N : ℝ) :=
  37*K c x*N^2 + tensor a p c x 0 1 0 1*M^2 - 3*curl a p c 0 1 x*M*N

def block (a p : ℝ) (c : Chart) (x : X) (ξ : Vec) :=
  chartForm a p c x (ξ 1/detB a p c x) (ξ 0/scale c x)

lemma form_positive {a p : ℝ} {c : Chart} {x : X} (h : Safe a p c x) (M N : ℝ) :
    kappa*((scale c x*N)^2 + (detB a p c x*M)^2) ≤ chartForm a p c x M N := by
  have hd := h.1
  have hu : 0 ≤ (2*left c x*N - 3*curl a p c 0 1 x*M)^2 + disc a p c x*M^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ)<4 by norm_num) (left_pos c x))
  have he : chartForm a p c x M N-kappa*((scale c x*N)^2+(detB a p c x*M)^2) =
    left c x*N^2 + right a p c x*M^2 -3*curl a p c 0 1 x*M*N := by
    unfold chartForm left right;ring
  unfold disc at hu
  rw [← sub_nonneg,← mul_sub,he]
  linear_combination hu

lemma block_positive {a p : ℝ} {c : Chart} {x : X} (h : Safe a p c x) (ξ : Vec) :
    kappa*((ξ 0)^2+(ξ 1)^2) ≤ block a p c x ξ := by
  have hh := form_positive h (ξ 1/detB a p c x) (ξ 0/scale c x)
  rwa [mul_div_cancel₀ _ (scale_pos c x).ne',mul_div_cancel₀ _ h.2] at hh

end Twisted.Metric10.CoreBack
end

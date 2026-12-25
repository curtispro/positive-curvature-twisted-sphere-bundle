import FamPolarRowsMoving
/- Uniform norm estimates for unit vectors and for the vertical
coordinates of vectors orthogonal to the affine fiber. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreBack (scale)
def directions (L : ℝ) : Set T :=
  (Set.Icc 0 1 ×ˢ (ball ∩ {x | Atlas.w x=0})) ×ˢ
    (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L)

lemma observe_bound {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ directions L, ∀ r : ℝ, 0 < r → r < δ →
    ∀ c : Chart, ∀ v ∈ Metric.sphere (0:X) 1,
    |(pairAt (gjet a c (r,t)).1 v v)⁻¹| ≤ C ∧
    ∀ k : I4, 2 ≤ k.val → pairAt (gjet a c (r,t)).1 (Atlas.e k) v = 0 → |v k| ≤ C*r := by
  have hK : IsCompact (directions L) :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
      (isClosed_eq w_smooth.continuous continuous_const))).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let f := fun q : ℝ × T × X => fun c : Chart => observation a c q
  have hf (t : T × X) (ht : t ∈ directions L ×ˢ Metric.sphere (0:X) 1) :
      ContDiffAt ℝ 1 f (0,t) := by
    apply contDiffAt_pi.mpr; intro c
    apply observe_smooth (t:=t.1) (v:=t.2) ha c ht.1.1.2.2
    have h := ht.2
    rw [Metric.mem_sphere,dist_zero_right] at h
    exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  obtain ⟨C,hC,δ,hδ,he⟩ := compact_bound (hK.prod (isCompact_sphere _ _)) f hf
  refine ⟨C,hC,δ,hδ,?_⟩
  intro t ht r hr hr' c v hv
  obtain ⟨h₁,h₂⟩ := he (t,v) ⟨ht,hv⟩ r (by rwa [abs_of_pos hr])
  have hb := (norm_le_pi_norm (f (r,t,v)) c).trans h₁
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hb
  refine ⟨hb.1,?_⟩
  intro k hk hz
  have h' := (norm_le_pi_norm (f (r,t,v)-f (0,t,v)) c).trans h₂
  rw [Prod.norm_def,max_le_iff,abs_of_pos hr] at h'
  have h := (norm_le_pi_norm _ k).trans h'.2
  change ‖pairAt (gjet a c (r,t)).1 (Atlas.e k) v / scale c t.1.2 -
    pairAt (gjet a c (0,t)).1 (Atlas.e k) v / scale c t.1.2‖ ≤ _ at h
  have hu : (gjet a c (0,t)).1 = conn a t.1.1 c t.1.2 := by simp [gjet,path,jet]
  rw [hz,zero_div,zero_sub,norm_neg,hu,normal_read ha c ht.1.2.2 _ _ hk,Real.norm_eq_abs] at h
  exact h

lemma normalize {g : M} {C r : ℝ} (hC : 0 ≤ C)
    (h : ∀ v ∈ Metric.sphere (0:X) 1,
      |(pairAt g v v)⁻¹| ≤ C ∧
      ∀ k : I4, 2 ≤ k.val → pairAt g (Atlas.e k) v = 0 → |v k| ≤ C*r)
    (hr : 0 < r) {v : X} (hv : pairAt g v v = 1) :
    ‖v‖ ≤ Real.sqrt C ∧
    ∀ k : I4, 2 ≤ k.val → pairAt g (Atlas.e k) v = 0 → |v k| ≤ (Real.sqrt C*C)*r := by
  have hn : v ≠ 0 := by intro he; simp [he,pairAt] at hv
  have hp := norm_pos_iff.mpr hn
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0:X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right];exact norm_smul_inv_norm (𝕜:=ℝ) hn
  have hl (w : X) : pairAt g w u = ‖v‖⁻¹ * pairAt g w v := by
    simp only [pairAt,u,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hd : pairAt g u v = ‖v‖⁻¹ * pairAt g v v := by
    simp only [pairAt,u,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨ha,hb⟩ := h u hu
  rw [hl,hd,hv,mul_one,← sq,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg _)] at ha
  have hs := (Real.le_sqrt hp.le hC).mpr ha
  refine ⟨hs,?_⟩
  intro k hk hz
  have he := hb k hk (by rw [hl,hz,mul_zero])
  change |‖v‖⁻¹ * v k| ≤ C*r at he
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right hs (mul_nonneg hC hr.le))

end Twisted.Metric10.PolarRows
end

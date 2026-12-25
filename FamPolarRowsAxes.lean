import FamPolarRowsObserve
/- An inverse coframe has exact vertical first two columns. Its
horizontal columns are orthogonal to every vertical coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreRow (Axes flip sign)
open EndFrame (frame frame_dot)
open Schedule.Spin

structure Adapted (g : M) (W : Axes) : Prop where
  unit : ∀ i, pairAt g (W i) (W i) = 1
  vertical : ∀ i : I4, i.val < 2 → W i 0 = 0 ∧ W i 1 = 0
  horizontal : ∀ i k : I4, 2 ≤ i.val → 2 ≤ k.val → pairAt g (Atlas.e k) (W i) = 0

lemma adapted {u ρ B ε b : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
    (n : ℕ) (ho : ∀ t : ℝ, ∀ q : Label, 0 < orient
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val))
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hw : Atlas.w x ≠ 0) (hd : chartDepth c x < 1/2) (W : Axes)
    (hW : ∀ i, frame c.2 (e.basis n ε b c x (W i)) = Atlas.e i) :
    Adapted (e.background n ε b c x) W := by
  have ht := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg := plan_strict (Y.x n) (Adaptive.Active.bound Y n)
  have hm := normalized (sq_pos_of_pos Y.hu) _ (e.diffeo n).2 hε hb ho
  let L := fun v => frame c.2 (e.basis n ε b c x v)
  have hl (i : I4) : L (W i) = Atlas.e i := hW i
  have hv (v : X) : (L v 2 = 0 ∧ L v 3 = 0) ↔ v 0 = 0 ∧ v 1 = 0 :=
    vert_iff (e.diffeo n).2 ht hg ho ε b hw hd v
  have hp (v w : X) : pairAt (e.background n ε b c x) v w = PureTrace.dot (L v) (L w) :=
    (hm.metric c x v w).symm.trans (frame_dot c.2 _ _).symm
  constructor
  · intro i
    rw [hp,hl]
    fin_cases i <;> simp [PureTrace.dot,Atlas.e]
  · intro i hi
    apply (hv _).mp
    rw [hl]
    fin_cases i <;> simp at hi <;> simp [Atlas.e]
  intro i k hi hk
  have hz := (hv (Atlas.e k)).mpr (by fin_cases k <;> simp at hk <;> simp [Atlas.e])
  rw [hp,hl]
  fin_cases i <;> simp at hi <;> simp [PureTrace.dot,Atlas.e,hz.1,hz.2]

def projection (W : Axes) : Axes := fun i =>
  if i.val < 2 then W i else foot (W i)

lemma projection_compatible {g : M} {W : Axes} (h : Adapted g W) :
    CompatibleAxes (projection W) := by
  intro i
  have h₀ := h.vertical 0 (by decide)
  have h₁ := h.vertical 1 (by decide)
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [projection,foot,pack,Atlas.z,CoreRow.flip_apply,sign,h₀.1,h₀.2,h₁.1,h₁.2]

lemma projection_bounds {g : M} {W : Axes} (h : Adapted g W) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hB : ∀ v ∈ Metric.sphere (0:X) 1,
      |(pairAt g v v)⁻¹| ≤ C ∧
      ∀ k : I4, 2 ≤ k.val → pairAt g (Atlas.e k) v = 0 → |v k| ≤ C*r) :
    ‖projection W‖ ≤ Real.sqrt C ∧ ‖W - projection W‖ ≤ (Real.sqrt C * C)*r := by
  have ht (i : I4) := normalize hC hB hr (h.unit i)
  constructor
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [projection]
    split
    · exact (ht i).1
    have ha := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mp (ht i).1
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro k
    fin_cases k
    · exact ha 0
    · exact ha 1
    · change ‖(0:ℝ)‖ ≤ _;rw [norm_zero];positivity
    · change ‖(0:ℝ)‖ ≤ _;rw [norm_zero];positivity
  have hn : 0 ≤ (Real.sqrt C * C)*r := by positivity
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  rw [Pi.sub_apply,projection]
  split
  · rw [sub_self,norm_zero]; exact hn
  next hi =>
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro k
    fin_cases k
    · simpa [foot,pack,Atlas.z] using hn
    · simpa [foot,pack,Atlas.z] using hn
    · change ‖W i 2 - (0:ℝ)‖ ≤ _
      rw [sub_zero,Real.norm_eq_abs]
      exact (ht i).2 _ (by decide) (h.horizontal i _ (by omega) (by decide))
    · change ‖W i 3 - (0:ℝ)‖ ≤ _
      rw [sub_zero,Real.norm_eq_abs]
      exact (ht i).2 _ (by decide) (h.horizontal i _ (by omega) (by decide))

end Twisted.Metric10.PolarRows
end

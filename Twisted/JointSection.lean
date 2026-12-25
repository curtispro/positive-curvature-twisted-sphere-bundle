import Twisted.CurvatureJet
import Twisted.CompactTaylor

/-!
# Joint regularity of sectional curvature on a chart

The point, the two vectors and the family parameter can all move.
The denominator and the determinant are checked at the single point
where smoothness is asserted. The same statements apply at the
endpoints of a compact interval using ordinary two-sided derivatives.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

variable {g h k b : Tensor} {c : Chart}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : E → ℝ} {p u v : E → X} {x : E} {n : ℕ}

theorem Variation.dg_contDiff (hg : Variation g) (c : Chart) (i j r : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => dg g c p i j r) := by
  exact ((hg.smooth c i j (n+1)).fderiv_right (m := n) (by simp)).clm_apply
    (contDiff_const (c := e r))

theorem Variation.ddg_contDiff (hg : Variation g) (c : Chart) (i j r t : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => ddg g c p i j r t) := by
  exact ((hg.dg_contDiff c i j r (n+1)).fderiv_right (m := n) (by simp)).clm_apply
    (contDiff_const (c := e t))

theorem Variation.christoffel_contDiff (hg : Variation g) (c : Chart) (i j r : I4) (n : ℕ) :
    ContDiff ℝ n (fun p => christoffel g c p i j r) :=
  (((hg.dg_contDiff c j r i n).add (hg.dg_contDiff c i r j n)).sub
    (hg.dg_contDiff c i j r n)).div_const 2

private theorem combine_smooth {f₀ f₁ f₂ : X → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x) :
    ContDiffAt ℝ n (fun y => f₀ (p y) + s y * f₁ (p y) + (s y)^2 * f₂ (p y)) x :=
  ((h₀.contDiffAt.comp x hp).add (hs.mul (h₁.contDiffAt.comp x hp))).add
    ((hs.pow 2).mul (h₂.contDiffAt.comp x hp))

private theorem joint_entry (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x) (c : Chart) (i j : I4) :
    ContDiffAt ℝ n (fun y => family g h k (s y) c (p y) i j) x :=
  combine_smooth (hg.smooth c i j n) (hh.smooth c i j n) (hk.smooth c i j n) hs hp

theorem joint_inverse (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0) (i j : I4) :
    ContDiffAt ℝ n (fun y => inverseField (family g h k (s y)) c (p y) i j) x :=
  inverse_contDiffAt (M := fun y => matrixAt (family g h k (s y)) c (p y))
    (joint_entry hg hh hk hs hp c) hd i j

private theorem joint_contract (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0) (i j r t : I4) :
    ContDiffAt ℝ n (fun y => contract (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) i j r t) x := by
  have hΓ (a d l : I4) : ContDiffAt ℝ n
      (fun y => christoffel (family g h k (s y)) c (p y) a d l) x := by
    simp only [christoffel_family hg hh hk]
    exact combine_smooth (hg.christoffel_contDiff c a d l n) (hh.christoffel_contDiff c a d l n)
      (hk.christoffel_contDiff c a d l n) hs hp
  unfold contract
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro d _
  exact ((hΓ i j a).mul (joint_inverse hg hh hk hs hp hd a d)).mul (hΓ r t d)

theorem joint_curvature (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0) (i j r t : I4) :
    ContDiffAt ℝ n (fun y => curvature (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) i j r t) x := by
  have hdd (a d l m : I4) : ContDiffAt ℝ n
      (fun y => ddg (family g h k (s y)) c (p y) a d l m) x := by
    simp only [ddg_family hg hh hk]
    exact combine_smooth (hg.ddg_contDiff c a d l m n) (hh.ddg_contDiff c a d l m n)
      (hk.ddg_contDiff c a d l m n) hs hp
  exact ((((((hdd j r i t).add (hdd i t j r)).sub (hdd j t i r)).sub
    (hdd i r j t)).div_const 2).add (joint_contract hg hh hk hs hp hd i t j r)).sub
      (joint_contract hg hh hk hs hp hd i r j t)

private theorem joint_eval (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) (c : Chart) :
    ContDiffAt ℝ n (fun y => eval (family g h k (s y)) c (p y) (u y) (v y)) x := by
  unfold eval
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((joint_entry hg hh hk hs hp c i j).mul (contDiffAt_pi.mp hu i)).mul
    (contDiffAt_pi.mp hv j)

/-- The two scalar nonvanishing conditions are sufficient even if one
does not have a metric on the whole atlas. -/
theorem sectionalAt_contDiffAt_of_ne (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (hd : (matrixAt (family g h k (s x)) c (p x)).det ≠ 0)
    (ha : areaSquared (family g h k (s x)) c (p x) (u x) (v x) ≠ 0) :
    ContDiffAt ℝ n (fun y => sectionalAt (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) (u y) (v y)) x := by
  unfold sectionalAt
  apply ContDiffAt.div
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro r _
    apply ContDiffAt.sum
    intro t _
    exact ((((joint_curvature hg hh hk hs hp hd i j r t).mul (contDiffAt_pi.mp hu i)).mul
      (contDiffAt_pi.mp hv j)).mul (contDiffAt_pi.mp hu r)).mul (contDiffAt_pi.mp hv t)
  · exact ((joint_eval hg hh hk hs hp hu hu c).mul (joint_eval hg hh hk hs hp hv hv c)).sub
      ((joint_eval hg hh hk hs hp hu hv c).pow 2)
  · exact ha

/-- Joint regularity for smooth choices of the point, frame and parameter
in any real normed space. The metric is tested only at the specified time. -/
theorem sectionalAt_contDiffAt (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (hs : ContDiffAt ℝ n s x) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) (c : Chart)
    (hm : IsMetric (family g h k (s x)) b)
    (hi : ∃ i j : I4, u x i * v x j ≠ u x j * v x i) :
    ContDiffAt ℝ n (fun y => sectionalAt (family g h k (s y)) (inverseField (family g h k (s y)))
      c (p y) (u y) (v y)) x := by
  apply sectionalAt_contDiffAt_of_ne hg hh hk hs hp hu hv
  · apply Matrix.det_ne_zero_of_right_inverse (B := matrixAt b c (p x))
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    exact hm.inverse c (p x) i j
  · exact (hm.gram_pos ⟨c, p x, u x, v x, hi⟩).ne'

/-- Partial differentiation with respect to the last real coordinate
preserves joint regularity, losing one derivative. -/
theorem final_deriv_contDiffAt {m : ℕ} {F : E × ℝ → ℝ} {z : E × ℝ}
    (hF : ContDiffAt ℝ n F z) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun w : E × ℝ => deriv (fun t => F (w.1,t)) w.2) z := by
  let f : E × ℝ → ℝ → ℝ := fun w t => F (w.1,t)
  have he : ContDiffAt ℝ n (Function.uncurry f) (z,z.2) :=
    hF.comp (f := fun x : (E × ℝ) × ℝ => (x.1.1,x.2)) (z,z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (he.fderiv (f := f) (g := Prod.snd) (m := m) contDiffAt_snd
    (by exact_mod_cast hm)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- A point and an ordered pair of vectors in one chart. Independence
is required only at the parameter where the jet is being evaluated. -/
def frameSection (g h k : Tensor) (c : Chart) (q : X × X × X) (s : ℝ) : ℝ :=
  sectionalAt (family g h k s) (inverseField (family g h k s)) c q.1 q.2.1 q.2.2

theorem frameSection_joint (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (c : Chart) {q : X × X × X} {t : ℝ} (hm : IsMetric (family g h k t) b)
    (hi : ∃ i j : I4, q.2.1 i * q.2.2 j ≠ q.2.1 j * q.2.2 i) (n : ℕ) :
    ContDiffAt ℝ n (Function.uncurry (frameSection g h k c)) (q,t) :=
  sectionalAt_contDiffAt hg hh hk (n := n) (x := (q,t)) contDiffAt_snd
    contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd c hm hi

/-- All three coefficients vary smoothly with the frame, including at
s = 0, where the initial curvature may be zero. -/
theorem frameSection_jet_smooth (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (c : Chart) {q : X × X × X} {t : ℝ} (hm : IsMetric (family g h k t) b)
    (hi : ∃ i j : I4, q.2.1 i * q.2.2 j ≠ q.2.1 j * q.2.2 i) (n : ℕ) :
    ContDiffAt ℝ n (fun r => frameSection g h k c r t) q ∧
    ContDiffAt ℝ n (fun r => deriv (frameSection g h k c r) t) q ∧
    ContDiffAt ℝ n (fun r => deriv (deriv (frameSection g h k c r)) t) q := by
  have h₀ := frameSection_joint hg hh hk c hm hi n
  have h₁ := final_deriv_contDiffAt (m := n) (frameSection_joint hg hh hk c hm hi (n+1)) le_rfl
  have h₂ := final_deriv_contDiffAt (m := n) (final_deriv_contDiffAt (m := n+1)
    (frameSection_joint hg hh hk c hm hi (n+1+1)) le_rfl) le_rfl
  have hq : ContDiffAt ℝ n (fun r : X × X × X => (r,t)) q :=
    contDiffAt_id.prodMk contDiffAt_const
  have restrict {F : (X × X × X) × ℝ → ℝ} (hf : ContDiffAt ℝ n F (q,t)) :
      ContDiffAt ℝ n (fun r => F (r,t)) q :=
    hf.comp (f := fun r => (r,t)) (g := F) q hq
  exact ⟨restrict h₀, restrict h₁, restrict h₂⟩

theorem frameSection_jet_zero (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    (c : Chart) {q : X × X × X}
    (hi : ∃ i j : I4, q.2.1 i * q.2.2 j ≠ q.2.1 j * q.2.2 i) :
    ContinuousAt (fun r => frameSection g h k c r 0) q ∧
    ContinuousAt (fun r => deriv (frameSection g h k c r) 0) q ∧
    ContinuousAt (fun r => deriv (deriv (frameSection g h k c r)) 0) q := by
  have hm : IsMetric (family g h k 0) b := by rw [family_at_zero]; exact hg
  obtain ⟨h₀,h₁,h₂⟩ := frameSection_jet_smooth hg.variation hh hk c hm hi 0
  exact ⟨h₀.continuousAt, h₁.continuousAt, h₂.continuousAt⟩

open Filter Topology

/-- A continuous family of actual Atlas frames. A change of chart is
allowed as long as the chart index is locally constant. -/
theorem sectionalFamily_jet_continuousAt (hg : IsMetric g b) (hh : Variation h) (hk : Variation k)
    {Y : Type*} [TopologicalSpace Y] {f : Y → Frame} {y : Y}
    (hc : ∀ᶠ z in 𝓝 y, (f z).chart = (f y).chart)
    (hp : ContinuousAt (fun z => (f z).point) y)
    (hu : ContinuousAt (fun z => (f z).u) y) (hv : ContinuousAt (fun z => (f z).v) y) :
    ContinuousAt (fun z => sectionalFamily g h k (f z) 0) y ∧
    ContinuousAt (fun z => deriv (sectionalFamily g h k (f z)) 0) y ∧
    ContinuousAt (fun z => deriv (deriv (sectionalFamily g h k (f z))) 0) y := by
  let q : Y → X × X × X := fun z => ((f z).point, (f z).u, (f z).v)
  have hq : ContinuousAt q y := hp.prodMk_nhds (hu.prodMk_nhds hv)
  obtain ⟨h₀,h₁,h₂⟩ := frameSection_jet_zero hg hh hk (f y).chart
    (q := q y) (f y).independent
  have he : ∀ᶠ z in 𝓝 y, sectionalFamily g h k (f z) =
      frameSection g h k (f y).chart (q z) := by
    filter_upwards [hc] with z hz
    rw [← hz]
    rfl
  refine ⟨(h₀.comp hq).congr_of_eventuallyEq ?_, (h₁.comp hq).congr_of_eventuallyEq ?_,
    (h₂.comp hq).congr_of_eventuallyEq ?_⟩
  all_goals
    filter_upwards [he] with z hz
    rw [hz]
    rfl

/-- A compact family of parameter lines in a single chart. The paths
of points, vectors and metric times are arbitrary jointly C³ functions.
All differentiability and joint continuity fields follow from the
coordinate calculation. -/
def compactSectionalLines (hg : Variation g) (hh : Variation h) (hk : Variation k)
    (c : Chart) {D : Set E} {R : ℝ} (hD : IsCompact D)
    (s : E × ℝ → ℝ) (p u v : E × ℝ → X)
    (hs : ∀ z ∈ D ×ˢ Set.Icc 0 R, ContDiffAt ℝ 3 s z)
    (hp : ∀ z ∈ D ×ˢ Set.Icc 0 R, ContDiffAt ℝ 3 p z)
    (hu : ∀ z ∈ D ×ˢ Set.Icc 0 R, ContDiffAt ℝ 3 u z)
    (hv : ∀ z ∈ D ×ˢ Set.Icc 0 R, ContDiffAt ℝ 3 v z)
    (hm : ∀ z ∈ D ×ˢ Set.Icc 0 R, IsMetric (family g h k (s z))
      (inverseField (family g h k (s z))))
    (hi : ∀ z ∈ D ×ˢ Set.Icc 0 R, ∃ i j : I4, u z i * v z j ≠ u z j * v z i) :
    Motion.CompactLines E R :=
  Motion.CompactLines.ofJoint hD
    (fun z => sectionalAt (family g h k (s z)) (inverseField (family g h k (s z)))
      c (p z) (u z) (v z))
    (fun z hz => sectionalAt_contDiffAt hg hh hk (n := 3) (hs z hz) (hp z hz)
      (hu z hz) (hv z hz) c (hm z hz) (hi z hz))

end Twisted.Atlas
end

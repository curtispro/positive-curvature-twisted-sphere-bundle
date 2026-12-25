import FamPolarRowsModel
/- Direction-dependent Cartesian axes may move by any bounded multiple of
the radius. Their limiting frame only needs to respect the normal splitting. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreRow (Param Four Axes sign flip lead tail quad)
open Weighted (Six)

abbrev Matrix6 := Six → Six → ℝ
abbrev Source := T × Axes × Axes
abbrev Domain := ℝ × Source

def coordinates (W : Four) (A : Axes) : Matrix6 :=
  fun i j => quad W (A (lead i)) (A (tail i)) (A (lead j)) (A (tail j))

def CompatibleAxes (A : Axes) := ∀ i, flip (A i) = (-sign i) • A i

lemma mixed_zero {W : Four}
    (ht : ∀ i j k l, sign i * sign j * sign k * sign l * W i j k l = -W i j k l)
    {A : Axes} (ha : CompatibleAxes A)
    (i j : Six) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) : coordinates W A i j = 0 := by
  have he := CoreRow.quad_odd ht (A (lead i)) (A (tail i)) (A (lead j)) (A (tail j))
  rw [ha,ha,ha,ha,CoreRow.quad_scalar,mul_assoc _ (-sign (lead j)),
    CoreRow.mixed_sign i hi,CoreRow.mixed_sign j hj] at he
  unfold coordinates
  linarith

def axesPath (q : Domain) := q.2.2.1 + q.1 • q.2.2.2

def rows (a : ℝ) (c : Chart) (q : Domain) : Matrix6 :=
  coordinates (model a c (q.1,q.2.1)) (axesPath q)

lemma coordinates_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {W : E → Four} {A : E → Axes}
    (hw : ContDiffAt ℝ 1 W x) (ha : ContDiffAt ℝ 1 A x) :
    ContDiffAt ℝ 1 (fun z => coordinates (W z) (A z)) x := by
  have he (i j : I4) := contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j
  have hd (i j k l : I4) := contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp (contDiffAt_pi.mp hw i) j) k) l
  apply contDiffAt_pi.mpr; intro r
  apply contDiffAt_pi.mpr; intro s
  unfold coordinates quad
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    ContDiffAt.sum fun l _ =>
      ((((hd i j k l).mul (he (lead r) i)).mul (he (tail r) j)).mul (he (lead s) k)).mul
        (he (tail s) l)

lemma rows_smooth {a : ℝ} (ha : 0 < a) (c : Chart) {t : Source}
    (hx : Atlas.w t.1.1.2=0) : ContDiffAt ℝ 1 (rows a c) (0,t) := by
  have h : ContDiff ℝ 1 axesPath := by unfold axesPath; fun_prop
  have hq : ContDiff ℝ 1 (fun q : Domain => (q.1,q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  exact coordinates_smooth ((model_smooth (t:=t.1) ha c hx).comp
    (f:=fun q : Domain => (q.1,q.2.1)) (0,t) hq.contDiffAt) h.contDiffAt

def domain (L : ℝ) : Set Source :=
  ((Set.Icc 0 1 ×ˢ (Metric.closedBall 0 1 ∩ {x | Atlas.w x = 0})) ×ˢ
    (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L)) ×ˢ
      (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L)

theorem domain_compact (L : ℝ) : IsCompact (domain L) :=
  (isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_eq w_smooth.continuous continuous_const)) |>.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem bound {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ domain L, ∀ r : ℝ, |r| < δ →
      ∀ c : Chart, ∀ i j, |rows a c (r,t) i j| ≤ C ∧
        |rows a c (r,t) i j - rows a c (0,t) i j| ≤ C * |r| := by
  let f := fun q : Domain => fun c => rows a c q
  have hf (t : Source) (ht : t ∈ domain L) : ContDiffAt ℝ 1 f (0,t) :=
    contDiffAt_pi.mpr fun c => rows_smooth (t:=t) ha c ht.1.1.2.2
  obtain ⟨C,hC,δ,hδ,he⟩ := compact_bound (domain_compact L) f hf
  refine ⟨C,hC,δ,hδ,?_⟩
  intro t ht r hr c i j
  have hb {g : Chart → Matrix6} {B : ℝ} (h : ‖g‖ ≤ B) : |g c i j| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (g c i) j).trans ((norm_le_pi_norm (g c) i).trans
      ((norm_le_pi_norm g c).trans h))
  exact ⟨hb (he t ht r hr).1,hb (he t ht r hr).2⟩

end Twisted.Metric10.PolarRows
end

import Twisted.PolarExtension

noncomputable section
set_option autoImplicit false
namespace Twisted.OrbitCoordinates
open Atlas Filter
open scoped Topology
variable {b : Cylinder} (r : OrbitCoordinates b)

theorem near_core (h : r.CoreCharts) (c : Chart) (p : X) (hp : r.read c p = none)
    {u : ℝ} (hu : 0 < u) : ∀ᶠ y in 𝓝 p, |r.depth c y| < u := by
  have h₀ : r.depth c p = 0 := by simp [depth, radialTime, hp, Real.pi_pos.le]
  have ha := (h c p hp 1).continuousAt
  have hb : (fun y => (r.depth c y)^2) p < u^2 := by
    dsimp
    rw [h₀, zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_pos hu
  filter_upwards [ha.eventually (gt_mem_nhds hb)] with y hy
  change (r.depth c y)^2 < u^2 at hy
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hy hu.le)

theorem square_zero (h : r.CoreCharts) (g : Tensor) (U : OrbitPoint → X)
    {v : FieldOnCylinder} (hv : InteriorSupport v) (c : Chart) (p : X)
    (hp : r.read c p = none) : ∀ᶠ y in 𝓝 p, ∀ i j, r.square g U v c y i j = 0 := by
  obtain ⟨u,hu,he⟩ := hv
  filter_upwards [r.near_core h c p hp hu] with y hy
  intro i j
  cases hr : r.read c y with
  | none => simp [square, hr]
  | some a =>
    have hm := (abs_lt.mp hy).2
    simp only [depth, radialTime, hr, min_lt_iff] at hm
    have hv' := he a.t a.q (hm.imp_right (by intro h'; linarith))
    simp only [square, hr, hv', zero_mul]

theorem smooth_potential (h : r.CoreCharts) (ho : r.RegularCharts)
    (B : ℝ) {u : ℝ} (hu : 0 < u) (hs : 2*u < Real.pi) (c : Chart) (n : ℕ) :
    ContDiff ℝ n (fun y => Conformal.potential B hu (r.radialTime c y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : r.read c p = none
  · have hd : ContDiffAt ℝ n (fun y => -B * (r.depth c y)^2 / 2) p :=
      (contDiffAt_const.mul (h c p hp n)).div_const _
    apply hd.congr_of_eventuallyEq
    filter_upwards [r.near_core h c p hp (half_pos hu)] with y hy
    unfold depth at hy ⊢
    rcases le_total (r.radialTime c y) (Real.pi-r.radialTime c y) with hl | hl
    · rw [min_eq_left hl] at hy ⊢
      exact Conformal.potential_left B hu hs hy
    · rw [min_eq_right hl] at hy ⊢
      rw [abs_sub_comm] at hy
      exact Conformal.potential_right B hu hs hy
  obtain ⟨a,hr,ha⟩ := ho c p hp
  apply ((Conformal.potential_smooth B hu n).contDiffAt.comp p (ha n).1).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simp only [Function.comp_apply, radialTime, hy]

theorem smooth_dual {g : Tensor} (hg : Variation g) {n : ℕ} {p : X} {U : X → X}
    (hu : ContDiffAt ℝ n U p) (c : Chart) (j : I4) :
    ContDiffAt ℝ n (fun y => dualRow g c y (U y) j) p := by
  unfold dualRow
  apply ContDiffAt.sum
  intro i _
  have hei : ContDiff ℝ n (fun z : X => z i) := by fun_prop
  exact (hg.smooth c i j n).contDiffAt.mul (hei.contDiffAt.comp p hu)

theorem square_smooth (h : r.CoreCharts) (ho : r.RegularCharts) {g : Tensor}
    (hg : Variation g) (U : OrbitPoint → X) (hU : U = OrbitPoint.T ∨ U = OrbitPoint.X)
    {v : FieldOnCylinder} (hv : SmoothField v) (hs : InteriorSupport v)
    (c : Chart) (i j : I4) (n : ℕ) :
    ContDiff ℝ n (fun y => r.square g U v c y i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : r.read c p = none
  · have hz : ContDiffAt ℝ n (fun _ : X => (0:ℝ)) p := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [r.square_zero h g U hs c p hp] with y hy
    exact hy i j
  obtain ⟨a,hr,ha⟩ := ho c p hp
  obtain ⟨f,hf,he⟩ := hv
  have hu : ContDiffAt ℝ n (fun y => U (a y)) p := by
    rcases hU with rfl | rfl
    · exact (ha n).2.2.1
    · exact (ha n).2.2.2
  have h₁ := (hf n).contDiffAt.comp p ((ha n).1.prodMk (ha n).2.1)
  apply ((h₁.mul (smooth_dual hg hu c i)).mul (smooth_dual hg hu c j)).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simp only [square, hy, Function.comp_apply, he]

theorem square_symm (g : Tensor) (U : OrbitPoint → X) (v : FieldOnCylinder)
    (c : Chart) (p : X) (i j : I4) :
    r.square g U v c p i j = r.square g U v c p j i := by
  cases hr : r.read c p <;> simp only [square, hr]
  ring


/-- This identity holds on a neighborhood of each core point. Thus the
entire germ used in the curvature computation is independent of the filling. -/
def CoreFormula (r : OrbitCoordinates b) (g band k : Tensor) (scale B : ℝ) : Prop :=
  ∀ c p, r.read c p = none → ∀ᶠ y in 𝓝 p, ∀ i j,
    k c y i j = scale * band c y i j - B * (r.depth c y)^2 * g c y i j

theorem extend_second {d : Data} (s : OrbitCoordinates d.b)
    (h : s.CoreCharts) (ho : s.RegularCharts) (hg : Variation d.g) (hk : Variation d.kBand)
    {T B u : ℝ} {v : FieldOnCylinder} (hu : 0 < u) (hs : 2*u < Real.pi)
    (hf : d.F = Conformal.potential B hu)
    (ht : SmoothField (timeCorrection d T)) (ht' : InteriorSupport (timeCorrection d T))
    (hv : SmoothField (d.radialPrimitive T v)) (hv' : InteriorSupport (d.radialPrimitive T v)) :
    Variation (second d (s.lift d.g) T v) ∧
    s.CoreFormula d.g d.kBand (second d (s.lift d.g) T v) d.scale B := by
  refine ⟨⟨?_,?_,s.second_compatible hg.transition hk.transition T v⟩,?_⟩
  · intro c i j n
    have hp : ContDiff ℝ n (fun y => d.F (s.radialTime c y)) := by
      rw [hf]
      exact s.smooth_potential h ho B hu hs c n
    exact (((contDiff_const.mul (hk.smooth c i j n)).add
      (contDiff_const.mul (hp.mul (hg.smooth c i j n)))).add
      (s.square_smooth h ho hg _ (.inl rfl) ht ht' c i j n)).add
      (s.square_smooth h ho hg _ (.inr rfl) hv hv' c i j n)
  · intro c p i j
    simp only [second, lift]
    rw [hk.symmetry c p i j, hg.symmetry c p i j, s.square_symm _ _ _ c p i j,
      s.square_symm _ OrbitPoint.X _ c p i j]
  · intro c p hp
    filter_upwards [s.square_zero h d.g OrbitPoint.T ht' c p hp,
      s.square_zero h d.g OrbitPoint.X hv' c p hp,
      s.near_core h c p hp (half_pos hu)] with y hy hz hw
    intro i j
    simp only [second, lift, hy i j, hz i j, hf, add_zero]
    unfold depth at hw ⊢
    rcases le_total (s.radialTime c y) (Real.pi-s.radialTime c y) with hl | hl
    · rw [min_eq_left hl] at hw ⊢
      rw [Conformal.potential_left B hu hs hw]
      ring
    · rw [min_eq_right hl] at hw ⊢
      rw [abs_sub_comm] at hw
      rw [Conformal.potential_right B hu hs hw]
      ring

end Twisted.OrbitCoordinates
end

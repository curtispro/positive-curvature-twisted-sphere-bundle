import Twisted.RoundCylinder
import Twisted.PolarExtension

/-!
# Local smoothness of the regular inverse cylinder coordinates

Show that the canonical readout agrees with explicit functions on each
finite chart, including the two tangent vectors. The reciprocal charts
then follow by differentiating the fiber inversion.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf
open Atlas Filter
open scoped Topology ContDiff ComplexConjugate
open Complex (I)

theorem coordinates_known (c : Chart) {p : X} (hw : w p ≠ 0) :
    coordinates.read c p =
      some (OrbitCoordinates.inChart cylinder c (time c p, label c p hw)) :=
  OrbitCoordinates.readAt_known cylinder_injective
    (a := (time c p, label c p hw)) ⟨time_regular c hw, cover c hw⟩

theorem coordinates_none {c : Chart} {p : X} :
    coordinates.read c p = none ↔ w p = 0 := by
  constructor
  · intro h
    by_contra hw
    rw [coordinates_known c hw] at h
    contradiction
  · intro hw
    have he : ¬∃ x, OrbitCoordinates.liesOver cylinder c p x := by
      rintro ⟨⟨t,q⟩,ht,hs⟩
      change SamePoint (chart q) (point (ρ t) q) c p at hs
      have h : overlap (chart q) ((chart q).1, !c.2) (point (ρ t) q) :=
        ⟨fun h => False.elim (h rfl), fun _ => point_nonzero (ρ_pos ht) q⟩
      exact ((hs.overlap_iff _).mp h).2 (by simp) hw
    change OrbitCoordinates.readAt cylinder c p = none
    rw [OrbitCoordinates.readAt, dif_neg he]

theorem coordinates_time {c : Chart} {p : X} (hw : w p ≠ 0) :
    coordinates.radialTime c p = time c p := by
  rw [OrbitCoordinates.radialTime, coordinates_known c hw]
  rfl

theorem source_spin_ne {c : Bool} {q : Label} (h : source c q ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), source c (spin s q) ≠ 0 := by
  have hc : ContinuousAt (fun s => source c (spin s q)) 0 := by
    cases c
    · exact (a_hasDerivAt q).continuousAt
    · exact (b_hasDerivAt q).continuousAt
  exact hc.eventually_ne (by simpa only [spin_zero] using h)

theorem patch_rep {c : Bool} {q : Label} (h : source c q ≠ 0) (t : ℝ) :
    SamePoint (chart q) (point (ρ t) q) (c,false) (patch c t q) := by
  cases c
  · exact first (q := q) h (ρ t)
  · exact second (q := q) h (ρ t)

theorem patch_change {c d : Bool} {q : Label}
    (hc : source c q ≠ 0) (hd : source d q ≠ 0) (t : ℝ) :
    chartChange (c,false) (d,false) (patch c t q) = patch d t q :=
  (samePoint_iff_change.mp ((patch_rep hc t).symm.trans (patch_rep hd t))).2

theorem patch_overlap {c d : Bool} {q : Label}
    (hc : source c q ≠ 0) (hd : source d q ≠ 0) (t : ℝ) :
    overlap (c,false) (d,false) (patch c t q) :=
  (samePoint_iff_change.mp ((patch_rep hc t).symm.trans (patch_rep hd t))).1

theorem radial_change {c d : Bool} {q : Label}
    (hc : source c q ≠ 0) (hd : source d q ≠ 0) {t : ℝ} (ht : regular t) :
    fderiv ℝ (chartChange (c,false) (d,false)) (patch c t q) (radial c t q) =
      radial d t q := by
  have h := (chartChange_differentiable (patch_overlap hc hd t)).hasFDerivAt
  have h' := h.comp_hasDerivAt t (radial_deriv c ht q)
  exact (h'.congr_of_eventuallyEq (f₁ := fun s => patch d s q)
    (Eventually.of_forall fun s => (patch_change hc hd s).symm)).unique (radial_deriv d ht q)

theorem angular_change {c d : Bool} {q : Label}
    (hc : source c q ≠ 0) (hd : source d q ≠ 0) (t : ℝ) :
    fderiv ℝ (chartChange (c,false) (d,false)) (patch c t q) (angular c t q) =
      angular d t q := by
  have h : DifferentiableAt ℝ (chartChange (c,false) (d,false)) (patch c t (spin 0 q)) := by
    rw [spin_zero]
    exact chartChange_differentiable (patch_overlap hc hd t)
  have h' := h.hasFDerivAt.comp_hasDerivAt 0 (angular_deriv t hc)
  have he : (fun s => patch d t (spin s q)) =ᶠ[𝓝 0]
      chartChange (c,false) (d,false) ∘ (fun s => patch c t (spin s q)) := by
    filter_upwards [source_spin_ne hc, source_spin_ne hd] with s hs hs'
    exact (patch_change hs hs' t).symm
  simpa only [spin_zero] using (h'.congr_of_eventuallyEq he).unique (angular_deriv t hd)

theorem coordinates_patch {c : Bool} {q : Label} (hc : source c q ≠ 0)
    {t : ℝ} (ht : regular t) :
    coordinates.read (c,false) (patch c t q) =
      some ⟨t,q,radial c t q,angular c t q⟩ := by
  have h : coordinates.read (c,false) (patch c t q) =
      some (OrbitCoordinates.inChart cylinder (c,false) (t,q)) :=
    OrbitCoordinates.readAt_known cylinder_injective (a := (t,q)) ⟨ht,patch_rep hc t⟩
  rw [h]
  have hc' : chart q = ((chart q).1, false) := Prod.ext rfl (chart_fiber q)
  have hT := radial_change (source_ne q) hc ht
  have hX := angular_change (source_ne q) hc t
  rw [← hc',patch_eq] at hT hX
  simp only [OrbitCoordinates.inChart, OrbitPoint.move, cylinder, hT, hX]

theorem label_source_ne (c : Chart) {p : X} (hw : w p ≠ 0) :
    source c.1 (label c p hw) ≠ 0 := by
  have he : (radius c p : ℂ) * source c.1 (label c p hw) = w (affine c p) := by
    obtain ⟨ha,hb⟩ := scaled_label c hw
    cases h : c.1
    · simpa only [vector,blowdown,h,Bool.false_eq_true,if_false] using ha
    · simpa only [vector,blowdown,h,if_true] using hb
  exact fun hz => affine_ne c hw (by rw [← he,hz,mul_zero])

theorem coordinates_finite (u : Bool) {p : X} (hw : w p ≠ 0) :
    coordinates.read (u,false) p =
      some ⟨time (u,false) p,label (u,false) p hw,
        radial u (time (u,false) p) (label (u,false) p hw),
        angular u (time (u,false) p) (label (u,false) p hw)⟩ := by
  have h := label_source_ne (u,false) hw
  have hp := samePoint_in_chart.mp
    ((patch_rep h (time (u,false) p)).symm.trans (cover (u,false) hw))
  have he := coordinates_patch h (time_regular (u,false) hw)
  rw [hp] at he
  exact he

private theorem pack_smooth_at {p : X} {n : ℕ} {f g : X → ℂ}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun y => pack (f y) (g y)) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p hf
  · exact Complex.imCLM.contDiff.contDiffAt.comp p hf
  · exact Complex.reCLM.contDiff.contDiffAt.comp p hg
  · exact Complex.imCLM.contDiff.contDiffAt.comp p hg

private theorem finite_le (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)

private theorem fields_smooth {p : X} {n : ℕ} {q : X → Label} {t : X → ℝ}
    {u : Bool} (hq : ContDiffAt ℝ n (fun y => (q y).val) p)
    (ht : ContDiffAt ℝ n t p) (hrt : regular (t p)) (hu : source u (q p) ≠ 0) :
    ContDiffAt ℝ n (fun y => radial u (t y) (q y)) p ∧
      ContDiffAt ℝ n (fun y => angular u (t y) (q y)) p := by
  have ha : ContDiffAt ℝ n (fun y => a (q y)) p :=
    (z_smooth.of_le (finite_le n)).contDiffAt.comp p hq
  have hb : ContDiffAt ℝ n (fun y => b (q y)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p
      ((w_smooth.of_le (finite_le n)).contDiffAt.comp p hq)
  have hρ : ContDiffAt ℝ n (fun y => ρ (t y)) p := (ρ_smooth hrt n).comp p ht
  have hr : ContDiffAt ℝ n (fun y => (ρ (t y) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hρ
  have hs : ContDiffAt ℝ n (fun y => (slope (t y) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((contDiffAt_const.add (hρ.pow 2)).div_const 2)
  cases u
  · change a (q p) ≠ 0 at hu
    have hz : ContDiffAt ℝ n (fun y => -I / (a (q y))^2) p := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul ((ha.pow 2).inv (pow_ne_zero 2 hu))
    exact ⟨pack_smooth_at contDiffAt_const (hs.mul ha),
      pack_smooth_at hz
        (hr.mul (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp p hb)))⟩
  · change b (q p) ≠ 0 at hu
    have hz : ContDiffAt ℝ n (fun y => I / (b (q y))^2) p := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul ((hb.pow 2).inv (pow_ne_zero 2 hu))
    exact ⟨pack_smooth_at contDiffAt_const (hs.mul hb),
      pack_smooth_at hz
        (hr.mul (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp p ha)))⟩

private def localRegular (c : Chart) (p : X) : Prop :=
  ∃ l : X → OrbitPoint, (∀ᶠ y in 𝓝 p, coordinates.read c y = some (l y)) ∧
    ∀ n : ℕ, ContDiffAt ℝ n (fun y => (l y).t) p ∧
      ContDiffAt ℝ n (fun y => (l y).q.val) p ∧
      ContDiffAt ℝ n (fun y => (l y).T) p ∧
      ContDiffAt ℝ n (fun y => (l y).X) p

private theorem finite_regular (u : Bool) {p : X} (hw : w p ≠ 0) :
    localRegular (u,false) p := by
  let c : Chart := (u,false)
  let q : X → Label := fun y => if h : w y ≠ 0 then label c y h else label c p hw
  have h₀ : ∀ᶠ y in 𝓝 p, w y ≠ 0 := w_smooth.continuous.continuousAt.eventually_ne hw
  have hq : (fun y => (q y).val) =ᶠ[𝓝 p] labelValue c := by
    filter_upwards [h₀] with y hy
    simp only [q,dif_pos hy,label]
  refine ⟨fun y => ⟨time c y, q y, radial u (time c y) (q y), angular u (time c y) (q y)⟩,
    ?_,?_⟩
  · filter_upwards [h₀] with y hy
    simp only [q,dif_pos hy]
    exact coordinates_finite u hy
  · intro n
    have ht := (time_smooth c hw).of_le (finite_le n)
    have hv := ((labelValue_smooth c hw).of_le (finite_le n)).congr_of_eventuallyEq hq
    have hu : source u (q p) ≠ 0 := by
      simp only [q,dif_pos hw]
      exact label_source_ne c hw
    exact ⟨ht,hv,fields_smooth (q := q) hv ht (time_regular c hw) hu⟩

private theorem reciprocal_regular (u : Bool) {p : X} (hw : w p ≠ 0) :
    localRegular (u,true) p := by
  have hf := changeFiber_smooth hw
  have hw' := fiber_preserves_fiber p hw
  obtain ⟨l,he,hs⟩ := finite_regular u hw'
  refine ⟨fun y => OrbitPoint.move (fderiv ℝ changeFiber (changeFiber y)) (l (changeFiber y)),
    ?_,?_⟩
  · filter_upwards [hf.continuousAt.eventually he, w_smooth.continuous.continuousAt.eventually_ne hw]
      with y hy hy'
    have h := coordinates.fiber u false (changeFiber y) (fiber_preserves_fiber y hy')
    rw [fiber_twice,hy] at h
    exact h
  · intro n
    obtain ⟨ht,hq,hT,hX⟩ := hs n
    have hf' := hf.of_le (finite_le n)
    have hd : ContDiffAt ℝ n (fderiv ℝ changeFiber) (changeFiber p) :=
      (changeFiber_smooth hw').fderiv_right (by simpa using finite_le (n+1))
    exact ⟨ht.comp p hf', hq.comp p hf',
      (hd.clm_apply hT).comp p hf', (hd.clm_apply hX).comp p hf'⟩

theorem regularCharts : coordinates.RegularCharts := by
  intro c p h
  have hw := mt coordinates_none.mpr h
  rcases c with ⟨u,_|_⟩
  · exact finite_regular u hw
  · exact reciprocal_regular u hw

end Twisted.Hopf
end

import StepKernel

/-!
# Smooth fields on the regular cylinder

The radial coordinate ranges over (0,π). An ambient representative for
a field is required to agree with it only at regular times. This allows
the gauge terms to have poles at the two ends. The tensor itself must
still be checked in charts at both cores.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Kernel9
open Filter Topology Atlas Hopf
open scoped ContDiff

def RegularField (v : FieldOnCylinder) : Prop :=
  ∃ F : ℝ × Atlas.X → ℝ, (∀ p, regular p.1 → ContDiffAt ℝ ∞ F p) ∧
    ∀ t (q : Label), regular t → F (t,q.val) = v t q

namespace RegularField
variable {f g : FieldOnCylinder}

theorem of_smooth (h : SmoothField f) : RegularField f := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F, fun _ _ => (contDiff_infty.mpr hF).contDiffAt, fun t q _ => h t q⟩

theorem const (c : ℝ) : RegularField (fun _ _ => c) :=
  ⟨fun _ => c,fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩

theorem add (hf : RegularField f) (hg : RegularField g) : RegularField (f + g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F+G,fun p h => (hF p h).add (hG p h),
    fun t q h => congrArg₂ (· + ·) (ef t q h) (eg t q h)⟩

theorem sub (hf : RegularField f) (hg : RegularField g) : RegularField (f - g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F-G,fun p h => (hF p h).sub (hG p h),
    fun t q h => congrArg₂ (· - ·) (ef t q h) (eg t q h)⟩

theorem mul (hf : RegularField f) (hg : RegularField g) : RegularField (f * g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F*G,fun p h => (hF p h).mul (hG p h),
    fun t q h => congrArg₂ (· * ·) (ef t q h) (eg t q h)⟩

theorem neg (hf : RegularField f) : RegularField (-f) := by
  obtain ⟨F,hF,ef⟩ := hf
  exact ⟨-F,fun p h => (hF p h).neg,fun t q h => congrArg Neg.neg (ef t q h)⟩

theorem div_const (hf : RegularField f) (d : ℝ) :
    RegularField (fun t q => f t q / d) := by
  obtain ⟨F,hF,ef⟩ := hf
  exact ⟨fun p => F p / d,fun p h => (hF p h).div_const d,
    fun t q h => congrArg (· / d) (ef t q h)⟩

theorem radial {u : ℝ → ℝ} (hu : ∀ t, regular t → ContDiffAt ℝ ∞ u t) :
    RegularField (fun t _ => u t) :=
  ⟨fun p => u p.1,fun p h => (hu p.1 h).comp p contDiffAt_fst,fun _ _ _ => rfl⟩

theorem radial_of_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    RegularField (fun t _ => u t) := radial (fun _ _ => hu.contDiffAt)

theorem label {u : Label → ℝ} (hu : SmoothLabel u) :
    RegularField (fun _ q => u q) := by
  obtain ⟨U,hU,eu⟩ := hu
  exact ⟨fun p => U p.2,fun _ _ => ((contDiff_infty.mpr hU).comp contDiff_snd).contDiffAt,
    fun _ q _ => eu q⟩

theorem radial_deriv (hf : RegularField f) :
    RegularField (fun t q => deriv (fun u => f u q) t) := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨fun p => fderiv ℝ F p (1,0),
    fun p h => ((hF p h).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const,?_⟩
  intro t q ht
  have hc := (hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)
  have hd := ((hF (t,q.val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc
  have he : (fun u => F (u,q.val)) =ᶠ[𝓝 t] (fun u => f u q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using ef u q hu
  exact hd.deriv.symm.trans he.deriv_eq

theorem angular (hf : RegularField f) {φ : SpinFlow} {D : X → X}
    (h₀ : ∀ q, φ 0 q = q)
    (hd : ∀ q, HasDerivAt (fun t => (φ t q).val) (D q.val) 0) (hs : ContDiff ℝ ∞ D) :
    RegularField (fun t => along φ (f t)) := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨fun p => fderiv ℝ F p (0,D p.2),
    fun p h => ((hF p h).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk (hs.comp contDiff_snd).contDiffAt),?_⟩
  intro t q ht
  have hc := (hasDerivAt_const (0:ℝ) t).prodMk (hd q)
  have ha := ((hF (t,(φ 0 q).val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hh (u : ℝ) := ef t (φ u q) ht
  simpa only [along,Function.comp_def,hh,h₀] using ha.deriv.symm

theorem chart {f : FieldOnCylinder} (hf : RegularField f)
    (c : Chart) {p : X} (hw : w p ≠ 0) : ContDiffAt ℝ ∞ (value f c) p := by
  obtain ⟨G,hG,he⟩ := hf
  have hs := (hG (ambientCoords c p) (time_regular c hw)).comp p (coord_smooth c hw)
  apply hs.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [value,dif_pos hy,← he _ _ (time_regular c hy)]
  rfl

end RegularField

structure Coeffs.Regular (a : Coeffs) : Prop where
  tt : RegularField a.tt
  tk : RegularField a.tk
  ti : RegularField a.ti
  tj : RegularField a.tj
  kk : RegularField a.kk
  ki : RegularField a.ki
  kj : RegularField a.kj
  ii : RegularField a.ii
  ij : RegularField a.ij
  jj : RegularField a.jj

theorem ofMixed_regular {Fm Fp : Label → ℝ} (hm : SmoothLabel Fm) (hp : SmoothLabel Fp)
    {ti tj ki kj ii jj : FieldOnCylinder} (hti : RegularField ti) (htj : RegularField tj)
    (hki : RegularField ki) (hkj : RegularField kj) (hii : RegularField ii) (hjj : RegularField jj) :
    (Coeffs.ofMixed Fm Fp ti tj ki kj ii jj).Regular := by
  have h0 : RegularField (fun _ _ => 0) := RegularField.const 0
  exact ⟨.of_smooth (kTT_smooth hm hp), h0, hti, htj, .of_smooth (kXX_smooth hm hp), hki, hkj, hii, h0, hjj⟩

theorem pair_regular_field (d e : Direction) {f : FieldOnCylinder} (hf : RegularField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => pair d e f c y i j) p :=
  ((RegularField.chart hf c hp).mul (form_smooth d c hp (Pi.single i 1))).mul
    (form_smooth e c hp (Pi.single j 1))

theorem cross_regular_field (d e : Direction) {f : FieldOnCylinder} (hf : RegularField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => cross d e f c y i j) p :=
  (pair_regular_field d e hf c hp i j).add (pair_regular_field e d hf c hp i j)

theorem Coeffs.Regular.regular {a : Coeffs} (h : a.Regular) (c : Chart)
    {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => a.tensor c y i j) p := by
  have htt := pair_regular_field .radial .radial h.tt c hp i j
  have htk := cross_regular_field .radial .angular h.tk c hp i j
  have hti := cross_regular_field .radial .first h.ti c hp i j
  have htj := cross_regular_field .radial .second h.tj c hp i j
  have hkk := pair_regular_field .angular .angular h.kk c hp i j
  have hki := cross_regular_field .angular .first h.ki c hp i j
  have hkj := cross_regular_field .angular .second h.kj c hp i j
  have hii := pair_regular_field .first .first h.ii c hp i j
  have hij := cross_regular_field .first .second h.ij c hp i j
  have hjj := pair_regular_field .second .second h.jj c hp i j
  exact (((((((((htt.add htk).add hti).add htj).add hkk).add hki).add hkj).add hii).add hij).add hjj)

theorem Coeffs.Regular.variation {a : Coeffs} (h : a.Regular)
    (hcore : ∀ c p, w p = 0 → ∀ i j, ContDiffAt ℝ ∞ (fun y => a.tensor c y i j) p) :
    Variation a.tensor := by
  refine ⟨?_,a.symmetry,a.compatible⟩
  intro c i j n
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hw : w p = 0
  · exact contDiffAt_infty.mp (hcore c p hw i j) n
  · exact contDiffAt_infty.mp (h.regular c hw i j) n

end Twisted.Kernel9
end

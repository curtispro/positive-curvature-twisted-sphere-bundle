import FamPolarRowsShift
/- Implicit differentiation of the physical normal angle. Derivatives
of the inverse gluing map are eliminated before estimating. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

variable {a p : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label}
    (hi : SmoothInverse A) (he : Ends A G) (hs : Slow G) (j : Bool)

include he in
lemma implicit_angle (q : Label) :
    angle G A j q.val =
      -l G j (rotateI (-angle G A j q.val) q.val) := by
  obtain ⟨r,rfl⟩ := (A (time₀ j)).surjective q
  rw [angle_eq,turn_at he j]
  change shift G j r = -l G j (spinI _ (spinI _ _)).val
  rw [← spinI_add,neg_add_cancel,spinI_zero]
  rfl

include he hs in
lemma angle_abs (q : Label) : |angle G A j q.val| ≤ 1 := by
  rw [implicit_angle he j q,abs_neg]
  exact (hs j (spinI _ q)).1

include he hs hi in
lemma angle_path {f : ℝ → X} {v : X} (hf : HasDerivAt f v 0)
    (hu : ∀ᶠ s in 𝓝 (0:ℝ), ∃ q : Label, f s = q.val) :
    |fderiv ℝ (angle G A j) (f 0) v| ≤ ‖v‖ := by
  let θ := angle G A j
  let k := fderiv ℝ θ (f 0) v
  have hθ : HasDerivAt (fun s => θ (f s)) k 0 :=
    ((angle_smooth G hi j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hf
  have hl : ContDiff ℝ 1 (l G j) := by
    cases j
    · exact G.leftSmooth 1
    · exact G.rightSmooth 1
  have hv := (hl.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0 (rotD_path hf hθ.neg)
  have ht : k = -fderiv ℝ (l G j) (rotateI (-θ (f 0)) (f 0))
      (rotD (-θ (f 0)) (-k) (f 0) v) := by
    apply hθ.unique
    apply hv.neg.congr_of_eventuallyEq
    filter_upwards [hu] with s hh
    obtain ⟨q,hq⟩ := hh
    change θ (f s) = -l G j (rotateI (-θ (f s)) (f s))
    rw [hq]
    exact implicit_angle he j q
  obtain ⟨q,hq⟩ := hu.self_of_nhds
  let d := rotD (-θ (f 0)) (-k) (f 0) v
  have h₁ : |k| ≤ 1/8 * ‖d‖ := by
    conv_lhs => rw [ht,abs_neg]
    unfold d
    rw [hq]
    exact (hs j (spinI _ q)).2 _
  have h₂ : ‖d‖ ≤ 2*‖v‖ + 2*|k| := by
    unfold d
    rw [hq]
    simpa only [abs_neg] using rotD_bound (-θ q.val) (-k) q v
  change |k| ≤ ‖v‖
  linarith [norm_nonneg v]

lemma line {x v : X} : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

lemma label_path {c : Chart} {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    HasDerivAt (fun t : ℝ => labelValue c (x + t • v)) (fderiv ℝ (labelValue c) x v) 0 ∧
    ∀ᶠ t : ℝ in 𝓝 0, ∃ q : Label, labelValue c (x + t • v) = q.val := by
  have h := line (x:=x) (v:=v)
  have hn : Atlas.w (x + (0:ℝ) • v) ≠ 0 := by simpa
  constructor
  · simpa only [Function.comp_def,zero_smul,add_zero] using
      ((labelValue_smooth c hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h
  filter_upwards [h.continuousAt.eventually (w_smooth.continuous.continuousAt.eventually_ne hn)]
    with t ht
  exact ⟨label c _ ht,rfl⟩


end Twisted.Metric10.PolarRows
end

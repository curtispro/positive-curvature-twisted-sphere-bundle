import FamPolarFirstInverse
/- The full first tensor in independent base and normal variables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarFirst
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Return7 Kernel9
open scoped ContDiff ComplexConjugate

open Schedule.Spin
open scoped Pole

lemma pack_smooth : ContDiff ℝ ∞ (fun z : ℂ => pack z 1) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff
  · exact contDiff_const (c:=Complex.re 1)
  · exact contDiff_const (c:=Complex.im 1)

def extended (a p : ℝ) (c : Chart) (x v w : X) (ν : Pole.Pair) :=
  CoreRow.endTensor c (Core.sectionLabel c x) ν
    (Lift.horizontal a p c x v) (Lift.horizontal a p c x w)

lemma joint_aux {a : ℝ} (ha : 0 < a) (c : Chart) (v w : X) :
    ContDiff ℝ ∞ (fun t : (ℝ × X) × Pole.Pair => extended a t.1.1 c t.1.2 v w t.2) := by
  have hT : ∃ B : X → Pole.CTensor, ContDiff ℝ ∞ B ∧
      ∀ q : Label, B q.val = Pole.asContinuous (CoreRow.endTensor c q) := by
    unfold CoreRow.endTensor
    split
    · exact tensorPlus_smooth
    · exact tensorMinus_smooth
  obtain ⟨B,hB,he⟩ := hT
  have eq : (fun t : (ℝ × X) × Pole.Pair => extended a t.1.1 c t.1.2 v w t.2) = fun t =>
      B (Core.sectionValue c t.1.2) t.2
        (Lift.horizontal a t.1.1 c t.1.2 v) (Lift.horizontal a t.1.1 c t.1.2 w) := by
    funext t
    rw [Core.sectionValue,he]
    rfl
  rw [eq]
  exact ((((hB.comp (Core.section_smooth c)).comp (contDiff_snd.comp contDiff_fst)).clm_apply
      contDiff_snd).clm_apply ((CoreRow.horiz_joint ha c v).comp contDiff_fst)).clm_apply
      ((CoreRow.horiz_joint ha c w).comp contDiff_fst)

theorem coeff_smooth {a : ℝ} (ha : 0 < a) (c : Chart) (v w : X) :
    ContDiff ℝ ∞ (fun t : ℝ × ℂ × Pole.Pair => coeff a t.1 c t.2.1 v w t.2.2) := by
  let F := fun t : ℝ × ℂ × Pole.Pair => ((t.1,pack t.2.1 1),t.2.2)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_fst.prodMk (pack_smooth.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)
  change ContDiff ℝ ∞ (fun t => extended a (F t).1.1 c (F t).1.2 v w (F t).2)
  exact (joint_aux ha c v w).comp hF

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem chart_eval (n : ℕ) (c : Chart) (z : ℂ) {ν : Pole.Pair} (hν : radius ν ≤ First9.width)
    (v w : X) : eval (e.first n) c (point c z ν) v w =
    coeff (u^2) (amplitude n) c z v w ν := by
  have hp : radius ν < Real.pi := by linarith [Real.pi_gt_three,First9.width_spec.2.1]
  have hx : chartDepth c (point c z ν) ≤ First9.width := (point_depth c z hp).trans_le hν
  rw [eval_at e n c hx,point_z,point_normal c z hp]

theorem chart_germ (n : ℕ) (c : Chart) (z : ℂ) {ν : Pole.Pair} (hν : radius ν < First9.width)
    (v w : X) :
    (fun η => eval (e.first n) c (point c z η) v w) =ᶠ[𝓝 ν]
      (coeff (u^2) (amplitude n) c z v w) := by
  filter_upwards [radius_cont.continuousAt.eventually (gt_mem_nhds hν)] with η hη
  exact chart_eval e n c z hη.le v w

theorem normal_derivative (n : ℕ) (c : Chart) (z : ℂ) {ν : Pole.Pair}
    (hν : radius ν < First9.width) (v w : X) :
    fderiv ℝ (fun η => eval (e.first n) c (point c z η) v w) ν =
      (coeff (u^2) (amplitude n) c z v w).toContinuousLinearMap := by
  let L := (coeff (u^2) (amplitude n) c z v w).toContinuousLinearMap
  exact ((chart_germ e n c z hν v w).fderiv_eq (𝕜:=ℝ)).trans L.fderiv

theorem normal_second (n : ℕ) (c : Chart) (z : ℂ) {ν : Pole.Pair}
    (hν : radius ν < First9.width) (v w : X) :
    fderiv ℝ (fderiv ℝ (fun η => eval (e.first n) c (point c z η) v w)) ν = 0 := by
  let L := (coeff (u^2) (amplitude n) c z v w).toContinuousLinearMap
  have he : fderiv ℝ (fun η => eval (e.first n) c (point c z η) v w) =ᶠ[𝓝 ν] fun _ => L := by
    filter_upwards [radius_cont.continuousAt.eventually (gt_mem_nhds hν)] with η hη
    exact normal_derivative e n c z hη v w
  rw [he.fderiv_eq]
  simp

/-- A common closed strip strictly inside the prescribed profile window.
    Valid on all charts, with no need to restrict the affine base radius. -/
theorem uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ c : Chart, ∀ x : X, chartDepth c x ≤ δ →
      (∀ᶠ y in 𝓝 x, ∀ i j, e.first n c y i j =
        coeff (u^2) (amplitude n) c (Atlas.z y) (Atlas.e i) (Atlas.e j) (Core.normal c y)) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ (fun η =>
        eval (e.first n) c (point c (Atlas.z x) η) v w)) (Core.normal c x) = 0 := by
  refine ⟨First9.width/2,half_pos First9.width_spec.1,?_⟩
  intro n c x hx
  have hh := hx.trans_lt (half_lt_self First9.width_spec.1)
  exact ⟨entry_germ e n c hh,normal_second e n c _ ((radius_normal c x).trans_lt hh)⟩

end Twisted.Metric10.PolarFirst
end

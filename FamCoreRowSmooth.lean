import FamCoreRowDual
/- Joint smoothness in the return amplitude and chart coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate Pole

open RoundAtlas (denom denom_pos)
variable {a : ℝ}

abbrev Param := ℝ × X

lemma horiz_joint (ha : 0 < a) (c : Chart) (u : X) :
    ContDiff ℝ ∞ (fun t : Param => Lift.horizontal a t.1 c t.2 u) := by
  have hz := contDiff_infty.mpr (quotient_smooth ha)
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c u
  unfold Lift.horizontal warp
  have hu : ContDiff ℝ ∞ axisPair := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [axisPair,m,y] <;> fun_prop
  have hs : ContDiff ℝ ∞ Glide.z := by unfold Glide.z;fun_prop
  simp only [dotProduct,Fin.sum_univ_succ]
  fun_prop

lemma tang_joint (ha : 0 < a) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun t : Param => tang a t.1 c t.2 i j) := by
  have hT : ∃ B : X → Pole.CTensor, ContDiff ℝ ∞ B ∧
      ∀ q : Label, B q.val = Pole.asContinuous (endTensor c q) := by
    unfold endTensor
    split
    · exact tensorPlus_smooth
    · exact tensorMinus_smooth
  obtain ⟨B,hB,he⟩ := hT
  let u := (Pi.single i 1 : X)
  let v := (Pi.single j 1 : X)
  have eq : (fun t : Param => tang a t.1 c t.2 i j) = fun t =>
      B (Core.sectionValue c t.2) (Core.normal c t.2)
        (Lift.horizontal a t.1 c t.2 u) (Lift.horizontal a t.1 c t.2 v) := by
    funext t
    rw [Core.sectionValue,he]
    rfl
  rw [eq]
  exact ((((hB.comp (Core.section_smooth c)).comp contDiff_snd).clm_apply
      ((Core.normal_smooth c).comp contDiff_snd)).clm_apply
      (horiz_joint ha c u)).clm_apply (horiz_joint ha c v)

lemma spin_joint (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun t : Param => spinC a t.1 c t.2 v) := by
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c v
  have hm := contDiff_infty.mpr (smooth_m)
  have hz : ContDiff ℝ ∞ Glide.z := by unfold Glide.z; fun_prop
  have hy : ContDiff ℝ ∞ Glide.y := by unfold Glide.y; fun_prop
  have hq := contDiff_infty.mpr (quotient_smooth ha)
  have hc := contDiff_infty.mpr (cap_smooth a)
  have hp (p r : ℝ) : 1+p^2*cap a r ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _)
      (Real.smoothTransition.nonneg _))).ne'
  unfold spinC addSpin area
  simp only [axisPair,Matrix.cons_val_zero,Matrix.cons_val_one]
  fun_prop (disch := intro x; exact hp _ _)

lemma stretch_joint (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun t : Param => stretchTerm a t.1 c t.2 v) := by
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c v
  have hm := contDiff_infty.mpr (smooth_m)
  have hz : ContDiff ℝ ∞ Glide.z := by unfold Glide.z; fun_prop
  have hy : ContDiff ℝ ∞ Glide.y := by unfold Glide.y; fun_prop
  have hq := contDiff_infty.mpr (quotient_smooth ha)
  simp [stretchTerm,latitude,baseZ,dotProduct,Fin.sum_univ_succ,axisPair]
  fun_prop

lemma connLength_joint (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun t : Param => connLength a t.1 c v t.2) := by
  have hz := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom; fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hw := spin_joint ha c v
  obtain ⟨hi,hj,_⟩ := smooth_derivatives c v
  have hu := (((RoundAtlas.length_smooth c v).comp contDiff_snd).add (stretch_joint ha c v)).add
    ((((hz.add (contDiff_const (c := (4:ℝ)))).div hd hn).comp contDiff_snd).mul
    (((hz.comp contDiff_snd).mul (hw.pow 2)).sub
      ((((contDiff_const (c := (2:ℝ))).mul hi).comp contDiff_snd).mul hw)))
  exact hu.add (((hj.pow 2).div hd hn).comp contDiff_snd)

lemma conn_joint (ha : 0 < a) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun t : Param => conn a t.1 c t.2 i j) :=
  (((connLength_joint ha c (frameMix (Atlas.e i) (Atlas.e j) 1 1)).sub
    (connLength_joint ha c (Atlas.e i))).sub (connLength_joint ha c (Atlas.e j))).div_const _

end Twisted.Metric10.CoreRow
end

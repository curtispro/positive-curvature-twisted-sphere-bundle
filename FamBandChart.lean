import FamBandStrict
import FamBudgetDeck

/-!
# Smooth ambient representatives of the annular covering charts
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology Real
open scoped ContDiff

theorem smooth_meridian {u : ℝ} (hu : |u| < 1) (n : ℕ) :
    ContDiffAt ℝ n (fun x => (meridian x).val) u := by
  have h₁ := (abs_lt.mp hu).1
  have h₂ := (abs_lt.mp hu).2
  have hr : ContDiffAt ℝ n r u :=
    ((contDiffAt_const.add contDiffAt_id).div_const 2).sqrt (by
      change (1+u)/2 ≠ 0; linarith)
  have hs : ContDiffAt ℝ n s u :=
    ((contDiffAt_const.sub contDiffAt_id).div_const 2).sqrt (by
      change (1-u)/2 ≠ 0; linarith)
  have he : (fun x => (meridian x).val) =ᶠ[𝓝 u] fun x => (![r x,0,-s x,0]:Atlas.X) := by
    filter_upwards [continuous_id.abs.continuousAt.eventually (gt_mem_nhds hu)] with x hx
    simp [meridian,clamp_eq (show |x| < 1 from hx)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp <;> first | exact hr | exact hs.neg | exact contDiffAt_const

theorem smooth_point {a : ℝ} (ha : 0 < a) (p : ℝ) {z : Coord} (hz : |z.1| < 1) (n : ℕ) :
    ContDiffAt ℝ n (fun y => (point a p y).val) z := by
  have hs : ContDiffAt ℝ n (fun y : Coord => (flow a p y.2.2 (meridian y.1)).val) z :=
    (flow_smooth ha n).contDiffAt.comp z (f := fun y : Coord => (y.2.2,p,(meridian y.1).val))
      (contDiffAt_snd.snd.prodMk (contDiffAt_const.prodMk
        ((smooth_meridian hz n).comp z contDiffAt_fst)))
  exact (left_smooth n).contDiffAt.comp z (f := fun y : Coord =>
    (y.2.1/2,(flow a p y.2.2 (meridian y.1)).val)) ((contDiffAt_snd.fst.div_const 2).prodMk hs)

theorem smooth_arg {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have hc : ContDiffAt ℝ ∞ Complex.log w :=
    (Complex.contDiffAt_log hw (n := ∞)).restrict_scalars ℝ
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
    (Complex.imCLM.contDiff.contDiffAt.comp w hc)

theorem smooth_phase {w : ℂ} (hw : w ≠ 0) :
    ∃ f : ℂ → ℝ, ContDiffAt ℝ ∞ f w ∧ ∀ z : ℂ,
      ‖z‖ * cos (f z) = z.re ∧ ‖z‖ * sin (f z) = z.im := by
  by_cases hs : w ∈ Complex.slitPlane
  · exact ⟨Complex.arg,smooth_arg hs,fun z =>
      ⟨Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩⟩
  have hn : -w ∈ Complex.slitPlane := by
    change ¬(0 < w.re ∨ w.im ≠ 0) at hs
    push Not at hs
    have hl : w.re ≠ 0 := fun h => hw (Complex.ext h hs.2)
    exact Or.inl (by rw [Complex.neg_re]; linarith [lt_of_le_of_ne hs.1 hl])
  refine ⟨fun z => (-z).arg + π,((smooth_arg hn).comp w (f := fun z => -z)
    contDiffAt_id.neg).add contDiffAt_const,?_⟩
  intro z
  simp only [cos_add_pi,sin_add_pi,mul_neg]
  simpa using And.intro (congrArg Neg.neg (Complex.norm_mul_cos_arg (-z)))
    (congrArg Neg.neg (Complex.norm_mul_sin_arg (-z)))

def XA (x : Atlas.X) : ℂ := ⟨x 0,x 3⟩
def XB (x : Atlas.X) : ℂ := ⟨-x 2,x 1⟩

theorem XA_smooth (n : ℕ) : ContDiff ℝ n XA := by
  unfold XA
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0:Fin 4))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (3:Fin 4))).mul contDiff_const)

theorem XB_smooth (n : ℕ) : ContDiff ℝ n XB := by
  unfold XB
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (2:Fin 4)).neg).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1:Fin 4))).mul contDiff_const)

def chart (a p : ℝ) (f g : ℂ → ℝ) (x : Atlas.X) : Coord :=
  let t := (f (XA x)-g (XB x))/2
  let params := (p,(meridian (m x)).val)
  (m x,f (XA x)+g (XB x)-2*bend a t params,(clock a).time t params)

theorem smooth_chart {a : ℝ} (ha : 0 < a) (p : ℝ) {f g : ℂ → ℝ} {q : Label}
    (hq : |roundClairaut q| < 1) (hf : ContDiffAt ℝ ∞ f (A q)) (hg : ContDiffAt ℝ ∞ g (B q))
    (n : ℕ) : ContDiffAt ℝ n (chart a p f g) q.val := by
  have hx := (contDiffAt_infty.mp hf n).comp q.val (f := XA) (XA_smooth n).contDiffAt
  have hy := (contDiffAt_infty.mp hg n).comp q.val (f := XB) (XB_smooth n).contDiffAt
  have hm := (smooth_meridian hq n).comp q.val (f := m) (smooth_m n).contDiffAt
  let Z := fun x => ((f (XA x)-g (XB x))/2,p,(meridian (m x)).val)
  have hz : ContDiffAt ℝ n Z q.val :=
    ((hx.sub hy).div_const 2).prodMk (contDiffAt_const.prodMk hm)
  exact (smooth_m n).contDiffAt.prodMk
    (((hx.add hy).sub (contDiffAt_const.mul
      ((elapsed_smooth (drift_smooth ha) n).contDiffAt.comp q.val (f := Z) hz))).prodMk
      ((elapsed_smooth (clock a).smooth n).contDiffAt.comp q.val (f := Z) hz))


theorem exists_chart {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label)
    (hq : |roundClairaut q| < 1) :
    ∃ U : Atlas.X → Coord, (∀ n : ℕ, ContDiffAt ℝ n U q.val) ∧
      ∀ y : Label, |roundClairaut y| < 1 →
        (U y.val).1 = roundClairaut y ∧ point a p (U y.val) = y := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hq
  have hA : A q ≠ 0 := norm_pos_iff.mp (by
    rw [normA,r]; exact Real.sqrt_pos.mpr (by linarith))
  have hB : B q ≠ 0 := norm_pos_iff.mp (by
    rw [normB,s]; exact Real.sqrt_pos.mpr (by linarith))
  obtain ⟨f,hf,hf'⟩ := smooth_phase hA
  obtain ⟨g,hg,hg'⟩ := smooth_phase hB
  exact ⟨chart a p f g,smooth_chart ha p hq hf hg,
    fun y hy => ⟨rfl,unwrap_point a p hf' hg' y hy⟩⟩

end Twisted.Schedule.Spin
end

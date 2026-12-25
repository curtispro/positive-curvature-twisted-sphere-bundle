import FamPassPush
import FamRealMetricFamily

/-! Six moving covectors of the nonround background. Their derivatives
up to order two include third derivatives of the gluing maps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul
open scoped ContDiff

abbrev Six := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev SixArgs := ℝ × Domain × Domain × Atlas.X × Atlas.X × ℝ × ℝ

def evalSix (a : ℝ) (w : SixArgs) : Six :=
  let x := w.2.1.2
  let v := w.2.2.1
  let y := w.2.2.2.1
  let u := w.2.2.2.2.1
  (v.1, alpha a w.1 x v.2, beta a w.1 x v.2, omega a w.1 x v.2 / 2 + w.2.2.2.2.2.1,
    beta a w.1 y u, omega a w.1 y u / 2 + w.2.2.2.2.2.2)

theorem evalSix_smooth {a : ℝ} (ha : 0 < a) (k : ℕ) : ContDiff ℝ k (evalSix a) := by
  have hK := smooth_alpha ha k
  have hJ := smooth_beta ha k
  have hI := smooth_omega ha k
  have h₀ : ContDiff ℝ k (fun w : SixArgs => (w.1,w.2.1.2,w.2.2.1.2)) := by fun_prop
  have h₁ : ContDiff ℝ k (fun w : SixArgs => (w.1,w.2.2.2.1,w.2.2.2.2.1)) := by fun_prop
  exact contDiff_snd.snd.fst.fst.prodMk ((hK.comp h₀).prodMk ((hJ.comp h₀).prodMk
    ((((hI.comp h₀).div_const 2).add contDiff_snd.snd.snd.snd.snd.fst).prodMk
      ((hJ.comp h₁).prodMk (((hI.comp h₁).div_const 2).add contDiff_snd.snd.snd.snd.snd.snd)))))

def six (a p : ℝ) (P : Atlas.X → Atlas.X) (l r : Atlas.X → ℝ) (i : Idx) (w : Domain) : Six :=
  let v := velocity i w
  let y := P w.2
  let h := fderiv ℝ P w.2 v.2
  evalSix a (p,w,v,y,h,fderiv ℝ l w.2 v.2,fderiv ℝ r y h)

theorem velocity_all (i : Idx) (k : ℕ) : ContDiff ℝ k (velocity i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk ((Hopf.generator_smooth k).comp contDiff_snd)
  · apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [End8.generatorI] <;> fun_prop
  · apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [Gauge9.generatorJ] <;> fun_prop

theorem six_smooth {a : ℝ} (ha : 0 < a) (p : ℝ)
    {P : Atlas.X → Atlas.X} {l r : Atlas.X → ℝ}
    (hP : ∀ k : ℕ, ContDiff ℝ k P) (hl : ∀ k : ℕ, ContDiff ℝ k l)
    (hr : ∀ k : ℕ, ContDiff ℝ k r) (i : Idx) : ContDiff ℝ ∞ (six a p P l r i) := by
  have hv := contDiff_infty.mpr (velocity_all i)
  have hy := (contDiff_infty.mpr hP).comp (f:=(Prod.snd : Domain → Atlas.X)) contDiff_snd
  have hd := (((contDiff_infty.mpr hP).fderiv_right (m:=∞) (by simp)).comp
    contDiff_snd).clm_apply hv.snd
  have he := (((contDiff_infty.mpr hl).fderiv_right (m:=∞) (by simp)).comp
    contDiff_snd).clm_apply hv.snd
  have hf := (((contDiff_infty.mpr hr).fderiv_right (m:=∞) (by simp)).comp hy).clm_apply hd
  exact (contDiff_infty.mpr (evalSix_smooth ha)).comp
    (contDiff_const.prodMk (contDiff_id.prodMk (hv.prodMk (hy.prodMk (hd.prodMk (he.prodMk hf))))))

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def sixAt (n : ℕ) := six (u^2) (amplitude n) (rightMap Y n)
  ((Y.x n).normShift .minus (Y.τ n)) ((Y.x n).normShift .plus (Y.τ n))
def sixBase (a : ℝ) := six a 0 (rightBase a) (fun _ => 0) (fun _ => 0)

theorem sixAt_smooth (n : ℕ) (i : Idx) : ContDiff ℝ ∞ (sixAt Y n i) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact six_smooth (sq_pos_of_pos Y.hu) _ (rightMap_smooth Y n) G.leftSmooth G.rightSmooth i

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Domain} {p : J Domain}
    (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
    (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val)

include hN hz hs in
theorem six_moves (i : Idx) :
    Moves l z p (fun j => sixAt Y (N j) i) (sixBase (u^2) i) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  have hy := (right_moves Y hN hx.tends hs).comp hx
  have hs' : ∀ i, ∃ q : Label, rightMap Y (N i) (z i).1.1.2 = q.val := by
    intro i
    obtain ⟨q,hq⟩ := hs i
    refine ⟨(Y.x (N i)).glue 2 q,?_⟩
    rw [hq,rightMap_eq]
  have hw := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
  have hv := moves_fixed hz (velocity_smooth i)
  have hu := moves_fixed hz (velocity_smooth i).snd
  have hd := dright_moves Y hN hx hu hs
  have hl := dshift_moves Y hN hx hu hs .minus
  have hr := dshift_moves Y hN hy hd hs' .plus
  have H := ((moves_const (decays.comp hN)).prod
    (hw.prod (hv.prod (hy.prod (hd.prod (hl.prod hr)))))).map
    (evalSix_smooth (sq_pos_of_pos Y.hu) 2)
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  unfold sixAt sixBase six
  simp only [he,ContinuousLinearMap.zero_apply]
  exact H

end Twisted.Pass
end

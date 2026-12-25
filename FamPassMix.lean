import FamPassRing

/-! Mixed gauge additions on the physical cylinder. The regular coefficients
are held fixed, and the actual four covectors depend on the amplitude. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology
open scoped ContDiff

def covar (a : ℝ) (k i : Idx) (w : ℝ × Domain) :=
  let v := velocity i w.2
  ![v.1,alpha a w.1 w.2.2 v.2,-omega a w.1 w.2.2 v.2 / 2,beta a w.1 w.2.2 v.2] k

theorem covar_smooth {a : ℝ} (ha : 0 < a) (k i : Idx) :
    ContDiff ℝ ∞ (covar a k i) := by
  have hv := (contDiff_infty.mpr (velocity_all i)).comp (f:=(Prod.snd : ℝ × Domain → Domain)) contDiff_snd
  have hu := contDiff_fst.prodMk (contDiff_snd.snd.prodMk hv.snd)
  fin_cases k
  · exact hv.fst
  · exact (contDiff_infty.mpr (smooth_alpha ha)).comp hu
  · exact ((contDiff_infty.mpr (smooth_omega ha)).comp hu).neg.div_const 2
  · exact (contDiff_infty.mpr (smooth_beta ha)).comp hu

variable {a : ℝ} (ha : 0 < a)

def entry (p : ℝ) (k i : Idx) : R :=
  smoothR ((covar_smooth ha k i).comp (f:=fun z : Domain => (p,z))
    (contDiff_const.prodMk contDiff_id))

theorem entry_at {t : ℝ} (ht : regular t) (q : Label) (p : ℝ) (k i : Idx) :
    atR ht q (entry ha p k i) = covar a k i (p,t,q.val) := rfl

def mixForm (p δ : ℝ) : Form :=
  let f := entry ha p
  fun i j =>
    liftR First9.ti_regular * (f 0 i * f 2 j + f 2 i * f 0 j) +
    liftR First9.tj_regular * (f 0 i * f 3 j + f 3 i * f 0 j) +
    liftR (Mix.ki_regular δ) * (f 1 i * f 2 j + f 2 i * f 1 j) +
    liftR (Mix.kj_regular δ) * (f 1 i * f 3 j + f 3 i * f 1 j)

theorem mixForm_eq {t : ℝ} (ht : regular t) (q : Label) (p δ : ℝ) (i j : Idx) :
    atR ht q (mixForm ha p δ i j) =
      Mix.value a p δ (t,q.val) (frameVelocity q i) (frameVelocity q j) := by
  simp only [mixForm,map_mul,map_add,atR_lift,Mix.value_apply,LabelExtension.onLabel_eq]
  rfl

theorem mixForm_base {t : ℝ} (ht : regular t) (q : Label) (δ : ℝ) (i j : Idx) :
    atR ht q (mixForm ha 0 δ i j) =
      First9.ti t q * ((unitFrame i).dt * (unitFrame j).i + (unitFrame i).i * (unitFrame j).dt) +
      First9.tj t q * ((unitFrame i).dt * (unitFrame j).j + (unitFrame i).j * (unitFrame j).dt) +
      Mix.ki δ t q * ((unitFrame i).k * (unitFrame j).i + (unitFrame i).i * (unitFrame j).k) +
      Mix.kj δ t q * ((unitFrame i).k * (unitFrame j).j + (unitFrame i).j * (unitFrame j).k) := by
  rw [mixForm_eq]
  simp only [Mix.value_apply,LabelExtension.onLabel_eq,Mix.T_apply,Mix.K_round,Mix.I_round,
    Mix.J_round,← frameVelocity_frame q i,← frameVelocity_frame q j]
  rfl

variable {t : ℝ} (ht : regular t) (q : Label)

theorem entry_limit (k i : Idx) :
    ScalarJet ht q (fun n => entry ha (amplitude n) k i) (entry ha 0 k i) := by
  apply scalar_of_moves (G:=fun n w => covar a k i (amplitude n,w)) (g:=fun w => covar a k i (0,w))
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro r s
    have hz := moving_tangent (t:=t) q r s
    have hx := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
    exact ((moves_const (decays.comp tendsto_fst)).prod hx).map (contDiff_infty.mp (covar_smooth ha k i) 2)

theorem mix_limit (δ : ℝ) (i j : Idx) :
    ScalarJet ht q (fun n => mixForm ha (amplitude n) δ i j) (mixForm ha 0 δ i j) := by
  have h := entry_limit ha ht q
  have g (k l : Idx) := ((h k i).mul (h l j)).add ((h l i).mul (h k j))
  exact ((((fixed_scalar ht q (liftR First9.ti_regular)).mul (g 0 2)).add
      ((fixed_scalar ht q (liftR First9.tj_regular)).mul (g 0 3))).add
      ((fixed_scalar ht q (liftR (Mix.ki_regular δ))).mul (g 1 2))).add
      ((fixed_scalar ht q (liftR (Mix.kj_regular δ))).mul (g 1 3))

end Twisted.Pass
end

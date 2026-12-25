import FamPassEnds

/-! Tangential lift in the two end charts. The square-root stretch, tilted
label and differentiated tilt are retained at every finite deformation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Return7.Jets
open Geo Geo.Koszul Pole End8
open scoped ContDiff

def profile : Side → ℝ → ℝ
  | .minus => Kernel9.bMinus
  | .plus => Kernel9.bPlus

def pole : Side → Label → Pole.Tensor
  | .minus => tensorMinus
  | .plus => tensorPlus

theorem profile_smooth (s : Side) : ContDiff ℝ ∞ (profile s) := by
  cases s
  · exact Kernel9.bMinus_smooth
  · exact Kernel9.bPlus_smooth

theorem pole_smooth (s : Side) :
    ∃ H : Atlas.X → CTensor, ContDiff ℝ ∞ H ∧
      ∀ q : Label, H q.val = asContinuous (pole s q) := by
  cases s
  · exact tensorMinus_smooth
  · exact tensorPlus_smooth

def poleTensor (s : Side) := Classical.choose (pole_smooth s)

theorem poleTensor_smooth (s : Side) : ContDiff ℝ ∞ (poleTensor s) :=
  (Classical.choose_spec (pole_smooth s)).1

theorem poleTensor_eq (s : Side) (q : Label) :
    poleTensor s q.val = asContinuous (pole s q) := (Classical.choose_spec (pole_smooth s)).2 q

def distorted (a p : ℝ) (x y : Atlas.X) := warp a p x (Core.tangent x y)

theorem distorted_smooth {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun w : ℝ × Atlas.X × Atlas.X => distorted a w.1 w.2.1 w.2.2) := by
  have ht : ContDiff ℝ ∞ (fun w : ℝ × Atlas.X × Atlas.X => Core.tangent w.2.1 w.2.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Core.tangent,Hopf.σ₂,Hopf.σ₃] <;> fun_prop
  have hz : ContDiff ℝ ∞ (fun r : ℝ × Atlas.X × Atlas.X => quotient a (1-Glide.z r.2.1^2)) :=
    (contDiff_infty.mpr (quotient_smooth ha)).comp
      (f:=fun r : ℝ × Atlas.X × Atlas.X => 1-Glide.z r.2.1^2) (by unfold Glide.z; fun_prop)
  have hu : ContDiff ℝ ∞ (fun r : ℝ × Atlas.X × Atlas.X => axisPair r.2.1) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [axisPair,Glide.m,Glide.y] <;> fun_prop
  have hd : ContDiff ℝ ∞ (fun r : ℝ × Atlas.X × Atlas.X =>
      axisPair r.2.1 ⬝ᵥ Core.tangent r.2.1 r.2.2) := by
    unfold dotProduct
    apply ContDiff.sum
    intro i _
    exact (contDiff_pi.mp hu i).mul (contDiff_pi.mp ht i)
  exact ht.add ((((contDiff_fst.pow 2).mul hz).mul hd).smul hu)

abbrev PoleArgs := ℝ × ℝ × Atlas.X × Atlas.X × Atlas.X

def evalPole (a : ℝ) (s : Side) (w : PoleArgs) :=
  profile s w.1 * poleTensor s w.2.2.1 axis
    (distorted a w.2.1 w.2.2.1 w.2.2.2.1)
    (distorted a w.2.1 w.2.2.1 w.2.2.2.2)

theorem evalPole_smooth {a : ℝ} (ha : 0 < a) (s : Side) :
    ContDiff ℝ ∞ (evalPole a s) := by
  have h₁ := (distorted_smooth ha).comp (f:=fun w : PoleArgs => (w.2.1,w.2.2.1,w.2.2.2.1))
    (by fun_prop)
  have h₂ := (distorted_smooth ha).comp (f:=fun w : PoleArgs => (w.2.1,w.2.2.1,w.2.2.2.2))
    (by fun_prop)
  exact ((profile_smooth s).comp contDiff_fst).mul
    (((((poleTensor_smooth s).comp contDiff_snd.snd.fst).clm_apply contDiff_const).clm_apply h₁).clm_apply h₂)

def lifted (a p : ℝ) (s : Side) (P : Atlas.X → Atlas.X) (i j : Idx) (w : Domain) :=
  evalPole a s (w.1,p,P w.2,fderiv ℝ P w.2 (velocity i w).2,fderiv ℝ P w.2 (velocity j w).2)

theorem lifted_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (s : Side)
    {P : Atlas.X → Atlas.X} (hP : ContDiff ℝ ∞ P) (i j : Idx) :
    ContDiff ℝ ∞ (lifted a p s P i j) := by
  have hd := (hP.fderiv_right (m:=∞) (by simp)).comp (f:=(Prod.snd : Domain → Atlas.X)) contDiff_snd
  have hv k := hd.clm_apply (contDiff_infty.mpr (velocity_all k)).snd
  exact (evalPole_smooth ha s).comp (contDiff_fst.prodMk
    (contDiff_const.prodMk ((hP.comp contDiff_snd).prodMk ((hv i).prodMk (hv j)))))

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def liftAt (n : ℕ) (s : Side) := lifted (u^2) (amplitude n) s (poleMap Y s n)
def liftBase (a : ℝ) (s : Side) := lifted a 0 s (branchBase a s)

theorem liftAt_smooth (n : ℕ) (s : Side) (i j : Idx) : ContDiff ℝ ∞ (liftAt Y n s i j) :=
  lifted_smooth (sq_pos_of_pos Y.hu) _ s (poleMap_smooth Y s n) i j

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Domain} {p : J Domain}
    (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
    (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val)

include hN hz hs in
theorem lift_moves (s : Side) (i j : Idx) :
    Moves l z p (fun k => liftAt Y (N k) s i j) (liftBase (u^2) s i j) := by
  have ht := moves_fixed hz (show ContDiff ℝ 2 (Prod.fst : Domain → ℝ) from contDiff_fst)
  have hx := pole_moves Y hN hz hs s
  have hv := dpole_moves Y hN hz hs s
  exact (ht.prod ((moves_const (decays.comp hN)).prod
    (hx.prod ((hv i).prod (hv j))))).map
      (contDiff_infty.mp (evalPole_smooth (sq_pos_of_pos Y.hu) s) 2)

end Twisted.Pass
end

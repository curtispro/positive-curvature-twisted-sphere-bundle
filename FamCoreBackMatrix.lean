import FamCoreBackBase
/- Cartesian metric entries through second order, polarized once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10.CoreBack
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open RoundAtlas (B denom denom_pos)
open scoped ContDiff ComplexConjugate


def pol (a p : ℝ) : Atlas.Tensor := fun c x i j =>
  (tr a p c (Atlas.e i + Atlas.e j) x - tr a p c (Atlas.e i) x - tr a p c (Atlas.e j) x)/2

lemma pol_jets {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}
    (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hx : Atlas.w x = 0) :
    Jets (conn a p) (pol a p) c x := by
  have h (v : X) := taylor ha p c v hx (length_jet ha hi he hg hε hb c hx v).right
  intro i j
  let u := Atlas.e i
  let v := Atlas.e j
  have ht := (((h (u+v)).sub (h u)).sub (h v)).mul (JetEq.refl x (contDiff_const (c:=(2:ℝ)⁻¹)))
  have ha' : frameMix (Atlas.e i) (Atlas.e j) 1 1 = Atlas.e i + Atlas.e j := by ext; simp [frameMix]
  simpa only [pol,conn,div_eq_mul_inv,ha'] using ht

def base (a p : ℝ) (c : Chart) (i j : I4) (x : X) :=
  (horiz a p c x (Atlas.e i+Atlas.e j) - horiz a p c x (Atlas.e i) - horiz a p c x (Atlas.e j))/2
def P (c : Chart) (i : I4) (x : X) := scale c x * radial c x (Atlas.e i)
def Q (a p : ℝ) (c : Chart) (i : I4) (x : X) := scale c x * W a p c x (Atlas.e i)
def T (a p : ℝ) (c : Chart) (i j : I4) (x : X) := scale c x *
  (radial c x (Atlas.e i) * radial c x (Atlas.e j) + W a p c x (Atlas.e i)* W a p c x (Atlas.e j))
def K (c : Chart) (x : X) := (lam c x^2)^2

lemma base_expr (a p : ℝ) (c : Chart) (i j : I4) (x : X) :
    base a p c i j x =
    (Atlas.e i 0*Atlas.e j 0+Atlas.e i 1*Atlas.e j 1)/Core.D c x^4+
      latitude a p (Core.sectionValue c x)*baseZ c x (Atlas.e i)*baseZ c x (Atlas.e j) := by
  unfold base horiz round
  simp only [stretchTerm,Pi.add_apply,map_add]
  ring

lemma pol_expr (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    pol a p c x i j =
    base a p c i j x + T a p c i j x * norm2 x +
    (P c i x * innerF x (Atlas.e j) + Q a p c i x * areaF x (Atlas.e j)) +
    (P c j x * innerF x (Atlas.e i) + Q a p c j x * areaF x (Atlas.e i)) +
    (scale c x*innerF (Atlas.e i) (Atlas.e j) +
     K c x*(-15*norm2 x*innerF (Atlas.e i) (Atlas.e j)+7*innerF x (Atlas.e i)*innerF x (Atlas.e j))) := by
  unfold pol tr base coupling T P Q K norm2 innerF areaF
  simp only [Pi.add_apply,W_add,radial_add]
  ring

lemma pol_sym (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    pol a p c x j i = pol a p c x i j := by unfold pol;rw [add_comm (Atlas.e j)];ring

lemma pol_bb (a p : ℝ) (c : Chart) (x : X) {i j : I4} (hi : i.val < 2) (hj : j.val < 2) :
    pol a p c x i j = base a p c i j x + T a p c i j x * norm2 x := by
  rw [pol_expr]
  have h (k : I4) (hk : k.val < 2) : Atlas.e k 2 = 0 ∧ Atlas.e k 3=0 := by
    fin_cases k <;> simp [Atlas.e] at *
  simp only [innerF,areaF,(h i hi).1,(h i hi).2,(h j hj).1,(h j hj).2]
  ring

lemma pol_bn (a p : ℝ) (c : Chart) (x : X) {i j : I4} (hi : i.val < 2) (hj : 2 ≤ j.val) :
    pol a p c x i j =
      P c i x * innerF x (Atlas.e j) + Q a p c i x * areaF x (Atlas.e j) := by
  rw [pol_expr]
  have h : Atlas.e i 2 = 0 ∧ Atlas.e i 3=0 := by fin_cases i <;> simp [Atlas.e] at *
  have u : Atlas.e j 0 = 0 ∧ Atlas.e j 1=0 := by fin_cases j <;> simp [Atlas.e] at *
  simp [base_expr,T,P,Q,innerF,areaF,h.1,h.2,u.1,u.2,radial_zero c x hj,
    W_zero a p c x hj,baseZ_zero c x hj]

lemma pol_nn (a p : ℝ) (c : Chart) (x : X) {i j : I4} (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) :
    pol a p c x i j =
      scale c x*innerF (Atlas.e i) (Atlas.e j)+
      K c x*(-15*norm2 x*innerF (Atlas.e i) (Atlas.e j)+7*innerF x (Atlas.e i)*innerF x (Atlas.e j)) := by
  rw [pol_expr]
  have u : Atlas.e j 0 = 0 ∧ Atlas.e j 1=0 := by fin_cases j <;> simp [Atlas.e] at *
  simp [base_expr,T,P,Q,u.1,u.2,radial_zero c x hi,radial_zero c x hj,W_zero a p c x hi,
    W_zero a p c x hj,baseZ_zero c x hj]

end Twisted.Metric10.CoreBack
end

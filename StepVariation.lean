import StepGauge
import StepEnds
import StepPolar
import StepSum

/-! Explicit round reference variation, in the common moving frame T,K,I,J.
The right input is transported by the quaternion exp(kπ/4).
Only the two K-transverse coefficients are interpolated. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Twisted.First9
open Kernel9 End8 Spectral8 PolarCalculation Filter Topology

def P (q : Label) := Hopf.spin (Real.pi/4) q
def Fp (q : Label) := plus (P q)
def Hp' (q : Label) := Hp (P q)
def y₁ (q : Label) := realY plus (P q)
def y₂ : Label → ℝ := realY minus

theorem fp_continuous : Continuous Fp := by
  have hP : Continuous P := Hopf.spin_continuous.comp (f := fun q : Label => (Real.pi/4,q)) (continuous_const.prodMk continuous_id)
  exact plus_continuous.comp hP

theorem fp_odd : Kernel9.Odd Fp := by
  intro q
  unfold Fp P
  rw [← Hopf.spin_add,add_comm,Hopf.spin_add]
  exact plus_odd _ _ (Hopf.spin_half _)

theorem fm_odd : Kernel9.Odd minus := odd_iff_antipodal.mpr minus_odd

def cutoff (δ t : ℝ) := Real.smoothTransition (t/δ-1) *
  Real.smoothTransition ((Real.pi-t)/δ-1)

def li := Gauge9.LKI minus Fp y₁ y₂
def lj := Gauge9.LKJ minus Fp y₁ y₂
def ti := Gauge9.TI minus Fp y₁ y₂
def tj := Gauge9.TJ minus Fp y₁ y₂

def ki (δ : ℝ) : FieldOnCylinder := fun t q =>
  (1-cutoff δ t) * (-(bPlus t * Hp' q)) + cutoff δ t * (li t q + w₁ (y₁ q) t)

def kj (δ : ℝ) : FieldOnCylinder := fun t q =>
  (1-cutoff δ t) * (bMinus t * Hm q) + cutoff δ t * (lj t q + w₂ (y₂ q) t)

def ii : FieldOnCylinder := fun t q => -(bPlus t * Fp q)
def jj : FieldOnCylinder := fun t q => -(bMinus t * minus q)

def coeffs (δ : ℝ) : Coeffs := Coeffs.ofMixed minus Fp ti tj (ki δ) (kj δ) ii jj

theorem entries (δ : ℝ) : Entries (coeffs δ).tensor minus Fp :=
  ofMixed_entries _ _ _ _ _ _ _ _

theorem kernel (δ t : ℝ) (q : Label) (ht : regular t) :
    Hopf.cylinder.lin (coeffs δ).tensor t q = 0 :=
  (entries δ).kernel minus_continuous fm_odd fp_continuous fp_odd t q ht

variable {δ t : ℝ}

theorem cut_left (hδ : 0 < δ) (ht : t ≤ δ) : cutoff δ t = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).mpr ht)),
    zero_mul]

theorem cut_right (hδ : 0 < δ) (ht : Real.pi-t ≤ δ) : cutoff δ t = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).mpr ht)),
    mul_zero]

theorem cut_middle (hδ : 0 < δ) (hl : 2*δ ≤ t) (hr : 2*δ ≤ Real.pi-t) :
    cutoff δ t = 1 := by
  have h1 : 2 ≤ t/δ := (le_div_iff₀ hδ).mpr hl
  have h2 : 2 ≤ (Real.pi-t)/δ := (le_div_iff₀ hδ).mpr hr
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t/δ-1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (Real.pi-t)/δ-1),one_mul]

/-- The complete left pole jet in the common frame. -/
theorem left_jet (hδ : 0 < δ) (hd : δ < 1/4) (ht : regular t) (hl : t ≤ δ) (q : Label) :
    (coeffs δ).tt t q = 0 ∧ (coeffs δ).tk t q = 0 ∧ (coeffs δ).ti t q = 0 ∧
    (coeffs δ).tj t q = 0 ∧ (coeffs δ).kk t q = t * minus q ∧
    (coeffs δ).ki t q = 0 ∧ (coeffs δ).kj t q = t * Hm q ∧ (coeffs δ).ii t q = 0 ∧
    (coeffs δ).ij t q = 0 ∧ (coeffs δ).jj t q = -(t * minus q) := by
  have hh := hl.trans_lt hd
  obtain ⟨hx,_,ht'⟩ := left_collar minus Fp hh q
  obtain ⟨hi,hj⟩ := Gauge9.left_collar minus Fp y₁ y₂ ht hh q
  obtain ⟨hb,hp,_⟩ := left_profiles hh
  simp only [coeffs,Coeffs.ofMixed,ti,tj,ki,kj,ii,jj,ht',kTX,hx,hi,hj,cut_left hδ hl,
    hb,hp,zero_mul,sub_zero,one_mul,add_zero,neg_zero,and_self]

/-- The right jet uses the inward frame (-T,J,I,-K). -/
theorem right_jet (hδ : 0 < δ) (hd : δ < 1/4) (ht : regular t)
    (hr : Real.pi-t ≤ δ) (q : Label) :
    (coeffs δ).tt t q = 0 ∧ (coeffs δ).tk t q = 0 ∧ (coeffs δ).ti t q = 0 ∧
    (coeffs δ).tj t q = 0 ∧ (coeffs δ).kk t q = (Real.pi-t) * Fp q ∧
    (coeffs δ).ki t q = -((Real.pi-t) * Hp' q) ∧ (coeffs δ).kj t q = 0 ∧
    (coeffs δ).ii t q = -((Real.pi-t) * Fp q) ∧
    (coeffs δ).ij t q = 0 ∧ (coeffs δ).jj t q = 0 := by
  have hh : Real.pi-1/4 < t := by linarith
  obtain ⟨hx,_,ht'⟩ := right_collar minus Fp hh q
  obtain ⟨hi,hj⟩ := Gauge9.right_collar minus Fp y₁ y₂ ht hh q
  obtain ⟨hb,hp,_⟩ := right_profiles hh
  simp only [coeffs,Coeffs.ofMixed,ti,tj,ki,kj,ii,jj,ht',kTX,hx,hi,hj,cut_right hδ hr,
    hb,hp,zero_mul,sub_zero,one_mul,add_zero,neg_zero,and_self]

/-- The two fields after subtracting the gauge. -/
def u (δ : ℝ) (q : Label) (s t : ℝ) :=
  (coeffs δ).ki t (Hopf.spin s q) - li t (Hopf.spin s q)
def v (δ : ℝ) (q : Label) (s t : ℝ) :=
  (coeffs δ).kj t (Hopf.spin s q) - lj t (Hopf.spin s q)

theorem u_eq (hδ : 0 < δ) (hl : 2*δ ≤ t) (hr : 2*δ ≤ Real.pi-t) (q : Label) (s : ℝ) :
    u δ q s t = w₁ (y₁ (Hopf.spin s q)) t := by
  simp [u,coeffs,Coeffs.ofMixed,ki,cut_middle hδ hl hr]

theorem v_eq (hδ : 0 < δ) (hl : 2*δ ≤ t) (hr : 2*δ ≤ Real.pi-t) (q : Label) (s : ℝ) :
    v δ q s t = w₂ (y₂ (Hopf.spin s q)) t := by
  simp [v,coeffs,Coeffs.ofMixed,kj,cut_middle hδ hl hr]

end Twisted.First9
end

import GeoWeights

/-! The gauge change realized by the regular fields of the matched variation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo
open Kernel9 First9 PolarCalculation

private theorem U_radial {f : ℝ → ℝ} (hf : SmoothTime f) :
    U (liftR (RegularField.radial hf)) = 0 := by
  rw [U_lift]
  exact extR fun t _ _ => deriv_const (0 : ℝ) (f t)

def actual (δ : ℝ) : Change where
  a := liftR va_regular
  b := liftR vb_regular
  c := liftR vc_regular
  d := liftR vd_regular
  P := liftR (RegularField.radial Gauge9.f₁sq_smooth)
  Q := liftR (RegularField.radial Gauge9.f₂sq_smooth)
  w := liftR ((ki_regular δ).sub li_regular)
  v := liftR ((kj_regular δ).sub lj_regular)
  slope := by
    rw [D_lift, U_lift]
    apply extR
    intro t ht q
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left (Gauge9.TK End8.minus Fp
      End8.minus_continuous fm_odd fp_continuous fp_odd t q)
  pconst := U_radial Gauge9.f₁sq_smooth
  qconst := U_radial Gauge9.f₂sq_smooth

theorem actual_gauged (δ : ℝ) :
    (actual δ).gauged = bare (liftR ((ki_regular δ).sub li_regular))
      (liftR ((kj_regular δ).sub lj_regular)) := rfl

theorem actual_raw (δ : ℝ) : (actual δ).raw = physical δ := by
  simp only [Change.raw,Change.m,Change.n,actual,physical,Slice.mk.injEq,D_lift,U_lift,L_lift,M_lift]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply extR
    intro t ht q
    rw [map_mul,map_ofNat]
    exact Gauge9.TT End8.minus Fp t q
  · apply extR
    intro t ht q
    rw [map_mul,map_ofNat]
    exact Gauge9.KK End8.minus Fp End8.minus_continuous fm_odd fp_continuous fp_odd t q
  · apply extR
    intro t ht q
    rw [map_add,map_mul,add_comm]
    rfl
  · apply extR
    intro t ht q
    rw [map_add,map_mul,add_comm]
    rfl
  · apply extR
    intro t ht q
    simp only [map_add,map_mul,map_sub,map_ofNat,atR_lift,Pi.sub_apply,li,Gauge9.LKI,vb,vc,vd]
    ring
  · apply extR
    intro t ht q
    simp only [map_add,map_mul,map_sub,map_ofNat,atR_lift,Pi.sub_apply,lj,Gauge9.LKJ,vb,vc,vd]
    ring

theorem actual_llKK (δ : ℝ) : (actual δ).llKK = liftR (lieKK_regular δ) := by
  rw [Change.llKK,actual_raw]
  apply extR
  intro t ht q
  simp only [Change.flow,Change.m,Change.n,actual,physical,D_lift,U_lift,L_lift,M_lift,
    map_add,map_mul,map_sub,map_ofNat,atR_lift]
  rfl

theorem actual_llTT (δ : ℝ) : (actual δ).llTT = liftR lieTT_regular := by
  rw [Change.llTT,actual_raw]
  apply extR
  intro t ht q
  simp only [Change.flow,actual,physical,D_lift,U_lift,L_lift,M_lift,
    map_add,map_mul,map_ofNat,atR_lift]
  rfl

theorem actual_llTK (δ : ℝ) : (actual δ).llTK = liftR (lieTK_regular δ) := by
  rw [Change.llTK,actual_raw]
  apply extR
  intro t ht q
  simp only [Change.m,Change.n,actual,physical,D_lift,U_lift,
    map_add,map_mul,map_sub,map_ofNat,atR_lift]
  rfl

theorem actual_L (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (actual δ).twiceL =
      2 * X (T (lieTK δ)) t q - T (T (lieKK δ)) t q - X (X lieTT) t q := by
  simp only [Change.twiceL,actual_llKK,actual_llTT,actual_llTK,D_lift,U_lift,
    map_sub,map_mul,map_ofNat,atR_lift]
  rfl


theorem actual_P (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (actual δ).P = f₁ t ^ 2 := (f₁_sq ht).symm

theorem actual_Q (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (actual δ).Q = f₂ t ^ 2 := (f₁_sq (PolarCalculation.reflected_regular ht)).symm

theorem actual_mathAt (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    (actual δ).MathAt ht q :=
  Change.MathAt.of_weights (fun _ hr => actual_P δ hr q) (fun _ hr => actual_Q δ hr q) ht

theorem actual_DP (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (D (actual δ).P) = 2 * f₁ t * deriv f₁ t :=
  (actual_mathAt δ ht q).DP

theorem actual_DQ (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (D (actual δ).Q) = 2 * f₂ t * deriv f₂ t :=
  (actual_mathAt δ ht q).DQ

theorem actual_DDP (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (D (D (actual δ).P)) = 2 * f₁ t * deriv (deriv f₁) t + 2 * deriv f₁ t ^ 2 :=
  (actual_mathAt δ ht q).DDP

theorem actual_DDQ (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    atR ht q (D (D (actual δ).Q)) = 2 * f₂ t * deriv (deriv f₂) t + 2 * deriv f₂ t ^ 2 :=
  (actual_mathAt δ ht q).DDQ

end Twisted.Geo
end

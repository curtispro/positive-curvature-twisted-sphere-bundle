import GeoEndJets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology
@[simp] theorem at_two {t : ℝ} (ht : regular t) (q : Label) : atR ht q 2 = 2 := rfl
@[simp] theorem at_four {t : ℝ} (ht : regular t) (q : Label) : atR ht q 4 = 4 := rfl

theorem gamma_back_00 : gamma back 0 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_01 : gamma back 0 1 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_10 : gamma back 1 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_11 : gamma back 1 1 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_02 : gamma back 0 2 = ![0,0,D a,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_03 : gamma back 0 3 = ![0,0,0,D b] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_12 : gamma back 1 2 = ![0,0,0,2*(a+b-1)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp; poly_close

theorem gamma_back_13 : gamma back 1 3 = ![0,0,-2*(a+b-1),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp; poly_close

theorem gamma_raw_00 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 0 0 = ![D z.h,-U z.h,aa z,ab z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,aa,ab] <;>
    apply extR <;> intro t ht q <;> norm_num <;> poly_close

theorem gamma_raw_01 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 0 1 = ![U z.h,D z.k,ba z,bb z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,ba,bb]

theorem gamma_raw_10 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 1 0 = ![U z.h,D z.k,ba z,bb z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,ba,bb] <;> abel

theorem gamma_raw_11 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 1 1 = ![-D z.k,U z.k,ca z,cb z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,ca,cb] <;>
    apply extR <;> intro t ht q <;> norm_num <;> poly_close

variable {t : ℝ} (ht : regular t) (q : Label)

/-- Twice the connection difference contribution before raising indices. -/
def linear (g : Form) (i j k l : Idx) : R :=
  dir i (gamma g j l k) - dir j (gamma g i l k) -
    bracket (fun m => gamma g m l k) i j

/-- C(i,j,k,l)=⟨R(i,j) l,k⟩. With lower symbols, the derivatives of
    the inverse cancel by metric compatibility. -/
def curvature (g : Form) (i j k l : Idx) : ℝ :=
  atR ht q (linear g i j k l) / 2 +
    (pair ht q g (gamma g i l) (gamma g j k) -
     pair ht q g (gamma g j l) (gamma g i k)) / 4

def tk (g : Form) (k l : Idx) : ℝ := curvature ht q g 0 1 k l

theorem tk_eq (g : Form) (k l : Idx) :
    tk ht q g k l = atR ht q (D (gamma g 1 l k) - U (gamma g 0 l k)) / 2 +
      (pair ht q g (gamma g 0 l) (gamma g 1 k) -
       pair ht q g (gamma g 1 l) (gamma g 0 k)) / 4 := by simp [tk,curvature,linear,dir,bracket]

end Twisted.Geo.Koszul

/-! The flat second coefficient and the four mixed first coefficients. -/
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

theorem physical_kernel (δ : ℝ) :
    D (D (physical δ).k) + U (U (physical δ).h) = 0 := by
  apply extR
  intro t ht q
  simp only [physical,D_lift,U_lift,map_add,map_zero]
  change Kernel9.secondD (fun r => kk r q) t + Gauge9.K (Gauge9.K (tt t)) q = 0
  have h := Kernel9.kTT_second End8.minus_continuous First9.fm_odd
    First9.fp_continuous First9.fp_odd t q
  change Gauge9.K (Gauge9.K (tt t)) q = _ at h
  rw [h, kk, Kernel9.kXX_second]
  poly_close

theorem gamma_top (v : Form) (s : ℝ) {i j : Idx} (hi : i = 0 ∨ i = 1)
    (hj : j = 0 ∨ j = 1) :
    gamma (family v s) i j = fun k => scalar s * gamma v i j k := by
  funext k
  rw [gamma_family]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [gamma_back_00, gamma_back_01, gamma_back_10, gamma_back_11]

variable {t : ℝ} (ht : regular t) (q : Label)

def flatProfile (v : Form) (s : ℝ) : ℝ :=
  (pair ht q (family v s) (gamma v 0 1) (gamma v 1 0) -
   pair ht q (family v s) (gamma v 1 1) (gamma v 0 0)) / 4

def rowProfile (v : Form) (k l : Idx) (s : ℝ) : ℝ :=
  atR ht q (D (gamma v 1 l k) - U (gamma v 0 l k)) / 2 +
    (pair ht q (family v s) (gamma v 0 l) (gamma (family v s) 1 k) -
     pair ht q (family v s) (gamma v 1 l) (gamma (family v s) 0 k)) / 4

theorem flat_cont (v : Form) : ContinuousAt (flatProfile ht q v) 0 :=
  ((pair_cont ht q v (fun _ => gamma v 0 1) (fun _ => gamma v 1 0)
    (fun _ => continuousAt_const) (fun _ => continuousAt_const)).sub
   (pair_cont ht q v (fun _ => gamma v 1 1) (fun _ => gamma v 0 0)
    (fun _ => continuousAt_const) (fun _ => continuousAt_const))).div_const _

theorem row_cont (v : Form) (k l : Idx) : ContinuousAt (rowProfile ht q v k l) 0 :=
  continuousAt_const.add (((pair_cont ht q v (fun _ => gamma v 0 l)
    (fun s => gamma (family v s) 1 k) (fun _ => continuousAt_const)
    (gamma_cont ht q v 1 k)).sub (pair_cont ht q v (fun _ => gamma v 1 l)
    (fun s => gamma (family v s) 0 k) (fun _ => continuousAt_const)
    (gamma_cont ht q v 0 k))).div_const _)

theorem flat_factor (z : Slice) (n : Fin 3 → R) (s : ℝ) :
    tk ht q (family (variation z n) s) 0 1 =
      -s * atR ht q (D (D z.k) + U (U z.h)) / 2 +
        s^2 * flatProfile ht q (variation z n) s := by
  let v := variation z n
  rw [tk_eq, gamma_top v s (Or.inl rfl) (Or.inl rfl),
      gamma_top v s (Or.inl rfl) (Or.inr rfl),
      gamma_top v s (Or.inr rfl) (Or.inl rfl),
      gamma_top v s (Or.inr rfl) (Or.inr rfl),
      pair_scalar,pair_scalar,pair_scalar',pair_scalar']
  simp [flatProfile,v,gamma_raw_00,gamma_raw_01,gamma_raw_10,gamma_raw_11]
  poly_close

theorem row_factor (v : Form) (s : ℝ) (k : Idx) {l : Idx} (hl : l = 0 ∨ l = 1) :
    tk ht q (family v s) k l = s * rowProfile ht q v k l s := by
  rw [tk_eq, gamma_top v s (Or.inl rfl) hl, gamma_top v s (Or.inr rfl) hl,
    pair_scalar,pair_scalar]
  simp [rowProfile]
  poly_close

theorem flat_value (z : Slice) (n : Fin 3 → R) :
    flatProfile ht q (variation z n) 0 = areaTerm ht q z := by
  simp [flatProfile,pair_back,gamma_raw_00,gamma_raw_01,gamma_raw_10,gamma_raw_11,
    areaTerm,intrinsic]
  poly_close

theorem E1_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 2 0 0 / f₁ t = E1 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_00,gamma_raw_10,gamma_back_02,gamma_back_12,
    E1,rowA,rate₁,lam₃,d₁,d₂,d₃]
  field_simp
  poly_close

theorem E2_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 3 0 0 / f₂ t = E2 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_00,gamma_raw_10,gamma_back_03,gamma_back_13,
    E2,rowB,rate₂,lam₃,d₁,d₂,d₃]
  field_simp
  poly_close

theorem G1_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 2 1 0 / f₁ t = G1 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_01,gamma_raw_11,gamma_back_02,gamma_back_12,
    G1,rowA,rate₁,lam₃,d₁,d₂,d₃]
  field_simp
  poly_close

theorem G2_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 3 1 0 / f₂ t = G2 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_01,gamma_raw_11,gamma_back_03,gamma_back_13,
    G2,rowB,rate₂,lam₃,d₁,d₂,d₃]
  field_simp
  poly_close

theorem flat_limit (δ : ℝ) (n : Fin 3 → R) :
    Tendsto (fun s => tk ht q (family (variation (physical δ) n) s) 0 1 / s^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (areaTerm ht q (physical δ))) := by
  rw [← flat_value ht q (physical δ) n]
  refine ((flat_cont ht q (variation (physical δ) n)).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : s ≠ 0 := hs
  rw [flat_factor,physical_kernel]
  simp [h]

theorem row_limit (v : Form) (k : Idx) {l : Idx} (hl : l = 0 ∨ l = 1) (f : ℝ) :
    Tendsto (fun s => tk ht q (family v s) k l / f / s)
      (𝓝[≠] (0 : ℝ)) (𝓝 (rowProfile ht q v k l 0 / f)) := by
  refine (((row_cont ht q v k l).tendsto.div_const f).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : s ≠ 0 := hs
  rw [row_factor ht q v s k hl,mul_div_assoc,mul_div_cancel_left₀ _ h]

theorem E1_limit (z : Slice) (n : Fin 3 → R) :
    Tendsto (fun s => tk ht q (family (variation z n) s) 2 0 / f₁ t / s)
      (𝓝[≠] (0 : ℝ)) (𝓝 (E1 ht q z)) := by
  rw [← E1_value ht q z n]
  exact row_limit ht q _ _ (Or.inl rfl) _

theorem E2_limit (z : Slice) (n : Fin 3 → R) :
    Tendsto (fun s => tk ht q (family (variation z n) s) 3 0 / f₂ t / s)
      (𝓝[≠] (0 : ℝ)) (𝓝 (E2 ht q z)) := by
  rw [← E2_value ht q z n]
  exact row_limit ht q _ _ (Or.inl rfl) _

theorem G1_limit (z : Slice) (n : Fin 3 → R) :
    Tendsto (fun s => tk ht q (family (variation z n) s) 2 1 / f₁ t / s)
      (𝓝[≠] (0 : ℝ)) (𝓝 (G1 ht q z)) := by
  rw [← G1_value ht q z n]
  exact row_limit ht q _ _ (Or.inr rfl) _

theorem G2_limit (z : Slice) (n : Fin 3 → R) :
    Tendsto (fun s => tk ht q (family (variation z n) s) 3 1 / f₂ t / s)
      (𝓝[≠] (0 : ℝ)) (𝓝 (G2 ht q z)) := by
  rw [← G2_value ht q z n]
  exact row_limit ht q _ _ (Or.inr rfl) _

theorem dir_affine (i : Idx) (u v : R) (s : ℝ) :
    dir i (u + scalar s * v) = dir i u + scalar s * dir i v := by
  fin_cases i <;> simp [dir]

theorem bracket_affine (i j : Idx) (u v : Vec) (s : ℝ) :
    bracket (fun k => u k + scalar s * v k) i j =
      bracket u i j + scalar s * bracket v i j := by
  fin_cases i <;> fin_cases j <;>
    simp [bracket,mul_add,mul_left_comm (2:R) (scalar s)]

theorem linear_cont (v : Form) (i j k l : Idx) :
    ContinuousAt (fun s => atR ht q (linear (family v s) i j k l)) 0 := by
  simp only [linear, gamma_family, dir_affine, bracket_affine, map_add, map_sub, map_mul,
    scalar_at]
  fun_prop

theorem curvature_cont (v : Form) (i j k l : Idx) :
    ContinuousAt (fun s => curvature ht q (family v s) i j k l) 0 := by
  unfold curvature
  exact ((linear_cont ht q v i j k l).div_const _).add
    (((pair_cont ht q v (fun s => gamma (family v s) i l)
      (fun s => gamma (family v s) j k) (gamma_cont ht q v i l)
      (gamma_cont ht q v j k)).sub (pair_cont ht q v
      (fun s => gamma (family v s) j l) (fun s => gamma (family v s) i k)
      (gamma_cont ht q v j l) (gamma_cont ht q v i k))).div_const _)

end Twisted.Geo.Koszul

/-! Twice the background connection of the first kind along I and J. -/
namespace Twisted.Geo.Koszul
open PolarCalculation

theorem gamma_back_20 : gamma back 2 0 = ![0,0,D a,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_21 : gamma back 2 1 = ![0,0,0,2*(a-b-1)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; poly_close

theorem gamma_back_22 : gamma back 2 2 = ![-D a,0,0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_23 : gamma back 2 3 = ![0,2*(b-a+1),0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; poly_close

theorem gamma_back_30 : gamma back 3 0 = ![0,0,0,D b] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_31 : gamma back 3 1 = ![0,0,2*(a-b+1),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; poly_close

theorem gamma_back_32 : gamma back 3 2 = ![0,2*(b-a-1),0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; poly_close

theorem gamma_back_33 : gamma back 3 3 = ![-D b,0,0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

/-!
# Background curvature in the nonunit frame

The wedge of first-order tilts is expanded in 02, 03, 21, 31. Its normal
term contributes also through 01 paired with 23. Both orders are evaluated
directly from the Koszul formula, keeping the signs of the ordered wedges.
-/
open PolarCalculation Filter Topology

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem second_weight {u : R} {f : ℝ → ℝ} (hf : SmoothTime f)
    (he : ∀ r (hr : regular r), atR hr q (D u) = 2*f r*deriv f r) :
    atR ht q (D (D u)) = 2*f t*deriv (deriv f) t + 2*(deriv f t)^2 := by
  obtain ⟨g,hg,eg⟩ := exists_liftR (D u)
  rw [eg, D_lift]
  have heq : (fun r => g r q) =ᶠ[𝓝 t] (fun r => 2*f r*deriv f r) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (congrArg (atR hr q) eg.symm).trans (he r hr)
  have hd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
  have hdd := ((hf.derivative t ht).differentiableAt (by simp)).hasDerivAt
  refine heq.deriv_eq.trans ?_
  rw [((hd.const_mul 2).fun_mul hdd).deriv]
  poly_close

theorem DDa_at : atR ht q (D (D a)) = 2*f₁ t*deriv (deriv f₁) t + 2*(deriv f₁ t)^2 :=
  second_weight ht q f₁_smooth (fun _ hr => Da_at hr q)

theorem DDb_at : atR ht q (D (D b)) = 2*f₂ t*deriv (deriv f₂) t + 2*(deriv f₂ t)^2 :=
  second_weight ht q f₂_smooth (fun _ hr => Db_at hr q)

set_option linter.unusedSimpArgs false

attribute [local simp] gamma_back_00 gamma_back_01 gamma_back_02 gamma_back_03
  gamma_back_10 gamma_back_11 gamma_back_12 gamma_back_13
  gamma_back_20 gamma_back_21 gamma_back_22 gamma_back_23
  gamma_back_30 gamma_back_31 gamma_back_32 gamma_back_33
  DDa_at DDb_at

local macro "reduce_back" : tactic => `(tactic|
  simp [curvature,linear,pair_back,dir,bracket,← D_U,← D_L,← D_M,
    rad₁,rad₂,ang₁,ang₂,curv₁,curv₂,curv₃,lam₁,lam₂,lam₃,d₁,d₂,d₃,rate₁,rate₂])

local macro "normalize_back " h:ident : tactic => `(tactic|
  (have hf := f₁_pos $h
   have hg := f₂_pos $h
   reduce_back
   field_simp
   poly_close))

theorem back_0202 : curvature ht q back 0 2 0 2 = rad₁ t * f₁ t ^ 2 := by
  normalize_back ht

theorem back_0203 : curvature ht q back 0 2 0 3 = 0 := by
  reduce_back

theorem back_0221 : curvature ht q back 0 2 2 1 = 0 := by
  reduce_back

theorem back_0231 : curvature ht q back 0 2 3 1 = curv₁ t * f₁ t * f₂ t := by
  normalize_back ht

theorem back_0302 : curvature ht q back 0 3 0 2 = 0 := by
  reduce_back

theorem back_0303 : curvature ht q back 0 3 0 3 = rad₂ t * f₂ t ^ 2 := by
  normalize_back ht

theorem back_0321 : curvature ht q back 0 3 2 1 = -curv₂ t * f₁ t * f₂ t := by
  normalize_back ht

theorem back_0331 : curvature ht q back 0 3 3 1 = 0 := by
  reduce_back

theorem back_2102 : curvature ht q back 2 1 0 2 = 0 := by
  reduce_back

theorem back_2103 : curvature ht q back 2 1 0 3 = -curv₂ t * f₁ t * f₂ t := by
  normalize_back ht

theorem back_2121 : curvature ht q back 2 1 2 1 = ang₂ t * f₁ t ^ 2 := by
  normalize_back ht

theorem back_2131 : curvature ht q back 2 1 3 1 = 0 := by
  reduce_back

theorem back_3102 : curvature ht q back 3 1 0 2 = curv₁ t * f₁ t * f₂ t := by
  normalize_back ht

theorem back_3103 : curvature ht q back 3 1 0 3 = 0 := by
  reduce_back

theorem back_3121 : curvature ht q back 3 1 2 1 = 0 := by
  reduce_back

theorem back_3131 : curvature ht q back 3 1 3 1 = ang₁ t * f₂ t ^ 2 := by
  normalize_back ht

theorem back_0123 : curvature ht q back 0 1 2 3 = curv₃ t * f₁ t * f₂ t := by
  normalize_back ht

theorem back_2301 : curvature ht q back 2 3 0 1 = curv₃ t * f₁ t * f₂ t := by
  normalize_back ht

end Twisted.Geo.Koszul

/-! Curvature symmetries in the moving frame. The pair exchange uses the
inverse metric, so it is restricted to nonsingular members of the family. -/
set_option synthInstance.maxHeartbeats 150000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

variable {t : ℝ} (ht : regular t) (q : Label)

theorem det_eventually (v : Form) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), (atMat ht q (family v s)).det ≠ 0 := by
  have h : Continuous (fun s => (atMat ht q (family v s)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [atMat, Matrix.of_apply, family, map_add, map_mul, scalar_at]
    fun_prop
  have hd : (atMat ht q (family v 0)).det ≠ 0 := by
    rw [family_zero]
    exact Matrix.det_ne_zero_of_right_inverse (inverse0_spec ht q)
  exact h.continuousAt.continuousWithinAt.eventually (isOpen_ne.mem_nhds hd)

private theorem sym_family (z : Slice) (n : Fin 3 → R) (s : ℝ) :
    ∀ i j, family (variation z n) s i j = family (variation z n) s j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem sym_pair {g : Form} (hg : ∀ i j, g i j = g j i) (u v : Vec) :
    pair ht q g u v = pair ht q g v u := by
  have h : (atMat ht q g).transpose = atMat ht q g := by
    ext i j
    exact congrArg (atR ht q) (hg j i)
  have hi : ((atMat ht q g)⁻¹).transpose = (atMat ht q g)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,h]
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : (atMat ht q g)⁻¹ j i = (atMat ht q g)⁻¹ i j :=
    congrArg (fun A : Matrix Idx Idx ℝ => A i j) hi
  rw [he]
  poly_close

private theorem skew_bracket (v : Vec) (i j : Idx) :
    bracket v i j = -bracket v j i := by
  fin_cases i <;> fin_cases j <;> simp [bracket]

private theorem gamma_metric {g : Form} (hg : ∀ i j, g i j = g j i) (i k l : Idx) :
    gamma g i k l + gamma g i l k = 2 * dir i (g k l) := by
  unfold gamma
  rw [hg l k,skew_bracket (g i) l k,skew_bracket (g k) l i,skew_bracket (g l) k i]
  rw [two_mul]
  abel

theorem tk_skew (z : Slice) (n : Fin 3 → R) (s : ℝ) (k l : Idx) :
    tk ht q (family (variation z n) s) l k = -tk ht q (family (variation z n) s) k l := by
  let g := family (variation z n) s
  have hg := sym_family z n s
  have h₁ : D (gamma g 1 k l) + D (gamma g 1 l k) = 2 * U (D (g k l)) := by
    rw [← D_add, gamma_metric hg, D_mul, D_ofNat, zero_mul, zero_add]
    exact congrArg (fun a : R => 2 * a) (D_U (g k l))
  have h₀ : U (gamma g 0 k l) + U (gamma g 0 l k) = 2 * U (D (g k l)) := by
    rw [← U_add, gamma_metric hg, U_mul, U_ofNat, zero_mul, zero_add]
    rfl
  have he := congrArg (atR ht q) (h₁.trans h₀.symm)
  simp only [map_add] at he
  change tk ht q g l k = -tk ht q g k l
  rw [tk_eq,tk_eq,sym_pair ht q hg (gamma g 0 k) (gamma g 1 l),
    sym_pair ht q hg (gamma g 1 k) (gamma g 0 l),map_sub,map_sub]
  linarith only [he]

private theorem pair_row {g : Form} (hd : (atMat ht q g).det ≠ 0) (i : Idx) (u : Vec) :
    pair ht q g (g i) u = atR ht q (u i) := by
  have he (j : Idx) : (∑ k, (atMat ht q g)⁻¹ k j * atR ht q (g i k)) =
      (1 : Matrix Idx Idx ℝ) i j := by
    rw [← Matrix.mul_nonsing_inv (atMat ht q g) (isUnit_iff_ne_zero.mpr hd),
      Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  unfold pair
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, he, Matrix.one_apply,ite_mul,one_mul,zero_mul]
  simp

private theorem gamma_torsion {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    gamma g i j k = gamma g j i k - 2 * bracket (g k) j i := by
  unfold gamma
  rw [hg j i,skew_bracket (g i) j k,skew_bracket (g j) k i,skew_bracket (g k) i j,two_mul]
  abel

private theorem gamma_0 {g : Form} (hg : ∀ i j, g i j = g j i) (i : Idx) :
    gamma g i 0 = gamma g 0 i := by
  funext k
  rw [gamma_torsion hg]
  fin_cases i <;> simp [bracket]

private theorem linear_exchange {g : Form} (hg : ∀ i j, g i j = g j i)
    (h₀ : g 0 1 = 0) (k l : Idx) :
    linear g k l 0 1 = linear g 0 1 k l + bracket (gamma g 0 l) 1 k -
      bracket (gamma g 0 k) 1 l := by
  have small (i j : Idx) (hij : i < j) :
      linear g i j 0 1 = linear g 0 1 i j + bracket (gamma g 0 j) 1 i -
        bracket (gamma g 0 i) 1 j := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | apply extR; intro t ht q
        simp [linear,gamma,bracket,dir,hg 1 0,hg 2 0,hg 2 1,hg 3 0,hg 3 1,hg 3 2,
          h₀,D_U,D_L,D_M,U_L,U_M] <;> poly_close
  rcases lt_or_ge k l with h|h
  · exact small k l h
  have skew : linear g k l 0 1 = -linear g l k 0 1 := by
    unfold linear
    rw [skew_bracket (fun m => gamma g m 1 0) k l]
    abel
  have sym : linear g 0 1 k l = -linear g 0 1 l k := by
    have h₁ : D (gamma g 1 k l) + D (gamma g 1 l k) = 2 * U (D (g k l)) := by
      rw [← D_add, gamma_metric hg, D_mul, D_ofNat, zero_mul, zero_add]
      exact congrArg (fun a : R => 2 * a) (D_U (g k l))
    have h₀ : U (gamma g 0 k l) + U (gamma g 0 l k) = 2 * U (D (g k l)) := by
      rw [← U_add, gamma_metric hg, U_mul, U_ofNat, zero_mul, zero_add]
      rfl
    apply eq_neg_of_add_eq_zero_left
    change D (gamma g 1 l k) - U (gamma g 0 l k) - 0 +
      (D (gamma g 1 k l) - U (gamma g 0 k l) - 0) = 0
    rw [sub_zero,sub_zero,add_comm,sub_add_sub_comm,h₁,h₀,sub_self]
  apply extR
  intro t ht q
  rcases h.eq_or_lt with rfl|h'
  · have hs := congrArg (atR ht q) skew
    have ht' := congrArg (atR ht q) sym
    simp only [map_add,map_neg,map_sub] at hs ht' ⊢
    linarith only [hs,ht']
  · rw [skew,small l k h',sym]
    simp only [map_add,map_neg,map_sub]
    poly_close

private theorem pair_twist {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (k : Idx) (u : Vec) :
    pair ht q g (gamma g k 1) u =
      pair ht q g (gamma g 1 k) u - 2 * atR ht q (bracket u 1 k) := by
  have h : gamma g k 1 = fun i => gamma g 1 k i - 2 * bracket (g i) 1 k :=
    funext (gamma_torsion hg k 1)
  rw [h]
  simp only [pair,map_sub,map_mul,map_ofNat,mul_sub,sub_mul,Finset.sum_sub_distrib,sub_right_inj]
  have h2 (i : Idx) : g i 2 = g 2 i := hg i 2
  have h3 (i : Idx) : g i 3 = g 3 i := hg i 3
  fin_cases k
  · simp [bracket]
  · simp [bracket]
  · simp [bracket,h3]
    rw [← pair_row ht q hd 3 u]
    simp only [pair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    poly_close
  · simp [bracket,h2]
    rw [← pair_row ht q hd 2 u]
    simp only [pair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    poly_close

theorem exchange_tk (z : Slice) (n : Fin 3 → R) (s : ℝ) (k l : Idx)
    (hd : (atMat ht q (family (variation z n) s)).det ≠ 0) :
    curvature ht q (family (variation z n) s) k l 0 1 =
      tk ht q (family (variation z n) s) k l := by
  let g := family (variation z n) s
  have hg := sym_family z n s
  have h₀ : g 0 1 = 0 := by simp [g,family,variation,back]
  change curvature ht q g k l 0 1 = tk ht q g k l
  unfold tk curvature
  rw [linear_exchange hg h₀,gamma_0 hg l,gamma_0 hg k,
    pair_twist ht q hg hd k,pair_twist ht q hg hd l,
    sym_pair ht q hg (gamma g 1 k) (gamma g 0 l),map_sub,map_add]
  poly_close

end Twisted.Geo.Koszul

/-!
# Sectional curvature in graph coordinates

Use the six oriented pairs 01, 02, 03, 21, 31, 23 in the frame T,K,I,J.
Both copies of the bivector are evaluated against the curvature tensor.
The minor in slot 23 starts at order two and contributes a mixed term.
-/
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

abbrev Components := Idx → Idx → Idx → Idx → ℝ

def minor (x y : Idx → ℝ) (i j : Idx) := x i * y j - x j * y i

/-- Evaluate a two-form on the exterior product x ∧ y. -/
def wedgeEval (x y : Idx → ℝ) (A : Idx → Idx → ℝ) : ℝ :=
  minor x y 0 1 * A 0 1 + minor x y 0 2 * A 0 2 +
  minor x y 0 3 * A 0 3 + minor x y 2 1 * A 2 1 +
  minor x y 3 1 * A 3 1 + minor x y 2 3 * A 2 3

def wedgeSquare (x y : Idx → ℝ) (A : Components) : ℝ :=
  wedgeEval x y fun i j => wedgeEval x y (A i j)

private def detTilt (t ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  ξ₁/f₁ t * (η₂/f₂ t) - ξ₂/f₂ t * (η₁/f₁ t)

private def tailEval (t s ξ₁ ξ₂ η₁ η₂ : ℝ) (A : Idx → Idx → ℝ) : ℝ :=
  η₁/f₁ t * A 0 2 + η₂/f₂ t * A 0 3 + ξ₁/f₁ t * A 2 1 +
    ξ₂/f₂ t * A 3 1 + s * detTilt t ξ₁ ξ₂ η₁ η₂ * A 2 3

private def scaled (t s H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) (A : Components) : ℝ :=
  H + 2 * (g₁ * ξ₁ + g₂ * ξ₂ - e₁ * η₁ - e₂ * η₂) +
    (A 0 1 2 3 + A 2 3 0 1) * detTilt t ξ₁ ξ₂ η₁ η₂ +
    tailEval t s ξ₁ ξ₂ η₁ η₂ (fun i j => tailEval t s ξ₁ ξ₂ η₁ η₂ (A i j))

private theorem wedge_scaled (t s ξ₁ ξ₂ η₁ η₂ : ℝ) (A : Components)
    (hs : s ≠ 0) (h₁ : A 0 2 0 1 = A 0 1 0 2) (h₂ : A 0 3 0 1 = A 0 1 0 3)
    (h₃ : A 2 1 0 1 = A 0 1 2 1) (h₄ : A 3 1 0 1 = A 0 1 3 1)
    (h₅ : A 0 1 0 2 = -A 0 1 2 0) (h₆ : A 0 1 0 3 = -A 0 1 3 0) :
    wedgeSquare (planeX t s ξ₁ ξ₂) (planeY t s η₁ η₂) A / s ^ 2 =
      scaled t s (A 0 1 0 1 / s ^ 2)
        (A 0 1 2 0 / f₁ t / s) (A 0 1 3 0 / f₂ t / s)
        (A 0 1 2 1 / f₁ t / s) (A 0 1 3 1 / f₂ t / s) ξ₁ ξ₂ η₁ η₂ A := by
  simp [wedgeSquare,wedgeEval,minor,planeX,planeY,scaled,tailEval,detTilt,
    h₁,h₂,h₃,h₄,h₅,h₆]
  field_simp
  grind only

private theorem tail_limit (t ξ₁ ξ₂ η₁ η₂ : ℝ)
    {A : ℝ → Idx → Idx → ℝ} {A₀ : Idx → Idx → ℝ}
    (hA : ∀ i j, Tendsto (fun s => A s i j) (𝓝[≠] 0) (𝓝 (A₀ i j))) :
    Tendsto (fun s => tailEval t s ξ₁ ξ₂ η₁ η₂ (A s)) (𝓝[≠] 0)
      (𝓝 (tailEval t 0 ξ₁ ξ₂ η₁ η₂ A₀)) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact (((((hA 0 2).const_mul _).add ((hA 0 3).const_mul _)).add
    ((hA 2 1).const_mul _)).add ((hA 3 1).const_mul _)).add
      ((h.mul_const _).mul (hA 2 3))

private theorem scaled_limit (t ξ₁ ξ₂ η₁ η₂ : ℝ)
    {H e₁ e₂ g₁ g₂ : ℝ → ℝ} {H₀ x₁ x₂ y₁ y₂ : ℝ} {A : ℝ → Components} {A₀ : Components}
    (hH : Tendsto H (𝓝[≠] 0) (𝓝 H₀)) (he₁ : Tendsto e₁ (𝓝[≠] 0) (𝓝 x₁))
    (he₂ : Tendsto e₂ (𝓝[≠] 0) (𝓝 x₂)) (hg₁ : Tendsto g₁ (𝓝[≠] 0) (𝓝 y₁))
    (hg₂ : Tendsto g₂ (𝓝[≠] 0) (𝓝 y₂))
    (hA : ∀ i j k l, Tendsto (fun s => A s i j k l) (𝓝[≠] 0) (𝓝 (A₀ i j k l))) :
    Tendsto (fun s => scaled t s (H s) (e₁ s) (e₂ s) (g₁ s) (g₂ s) ξ₁ ξ₂ η₁ η₂ (A s))
      (𝓝[≠] 0) (𝓝 (scaled t 0 H₀ x₁ x₂ y₁ y₂ ξ₁ ξ₂ η₁ η₂ A₀)) := by
  have h := (((hg₁.mul_const ξ₁).add (hg₂.mul_const ξ₂)).sub (he₁.mul_const η₁)).sub
    (he₂.mul_const η₂)
  have h' := ((hA 0 1 2 3).add (hA 2 3 0 1)).mul_const (detTilt t ξ₁ ξ₂ η₁ η₂)
  refine ((hH.add (h.const_mul 2)).add h').add ?_
  exact tail_limit t ξ₁ ξ₂ η₁ η₂
    (A:=fun s i j => tailEval t s ξ₁ ξ₂ η₁ η₂ (A s i j))
    (A₀:=fun i j => tailEval t 0 ξ₁ ξ₂ η₁ η₂ (A₀ i j))
    (fun i j => tail_limit t ξ₁ ξ₂ η₁ η₂ (A:=fun s => A s i j) (hA i j))

variable {t : ℝ} (ht : regular t) (q : Label)

def graphNumerator (g : Form) (s ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  wedgeSquare (planeX t s ξ₁ ξ₂) (planeY t s η₁ η₂) (curvature ht q g)

def graphSection (g : Form) (s ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  graphNumerator ht q g s ξ₁ ξ₂ η₁ η₂ / graphGram ht q g s ξ₁ ξ₂ η₁ η₂

private theorem scaled_back (H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ : ℝ) :
    scaled t 0 H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ (curvature ht q back) =
      graphJet t H e₁ e₂ g₁ g₂ ξ₁ ξ₂ η₁ η₂ := by
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  simp only [scaled,tailEval,detTilt,graphJet,zero_mul,add_zero,
    back_0202,back_0203,back_0221,back_0231,back_0302,back_0303,back_0321,back_0331,
    back_2102,back_2103,back_2121,back_2131,back_3102,back_3103,back_3121,back_3131,
    back_0123,back_2301,mul_zero,zero_add]
  field_simp
  poly_close

/-- Quadratic coefficient of the undivided curvature numerator. -/
theorem numerator_limit (δ : ℝ) (n : Fin 3 → R) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    Tendsto (fun s : ℝ =>
      graphNumerator ht q (family (variation (physical δ) n) s) s ξ₁ ξ₂ η₁ η₂ / s ^ 2)
      (𝓝[≠] 0) (𝓝 (graphJet t (areaTerm ht q (physical δ))
        (E1 ht q (physical δ)) (E2 ht q (physical δ))
        (G1 ht q (physical δ)) (G2 ht q (physical δ)) ξ₁ ξ₂ η₁ η₂)) := by
  let v := variation (physical δ) n
  have hC (i j k l : Idx) :
      Tendsto (fun s => curvature ht q (family v s) i j k l)
        (𝓝[≠] 0) (𝓝 (curvature ht q back i j k l)) := by
    simpa only [family_zero] using (curvature_cont ht q v i j k l).tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  rw [← scaled_back ht q]
  refine (scaled_limit t ξ₁ ξ₂ η₁ η₂
    (A:=fun s => curvature ht q (family v s)) (A₀:=curvature ht q back)
    (flat_limit ht q δ n) (E1_limit ht q (physical δ) n) (E2_limit ht q (physical δ) n)
    (G1_limit ht q (physical δ) n) (G2_limit ht q (physical δ) n) hC).congr' ?_
  filter_upwards [det_eventually ht q v, self_mem_nhdsWithin] with s hd hs
  have ex (k l : Idx) := exchange_tk ht q (physical δ) n s k l hd
  exact (wedge_scaled t s ξ₁ ξ₂ η₁ η₂ (curvature ht q (family v s)) hs
    (ex 0 2) (ex 0 3) (ex 2 1) (ex 3 1)
    (tk_skew ht q (physical δ) n s 2 0) (tk_skew ht q (physical δ) n s 3 0)).symm

/-- The reference Gram determinant is one, so dividing by the squared
area preserves the quadratic coefficient. -/
theorem graph_limit (δ : ℝ) (n : Fin 3 → R) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    Tendsto (fun s : ℝ =>
      graphSection ht q (family (variation (physical δ) n) s) s ξ₁ ξ₂ η₁ η₂ / s ^ 2)
      (𝓝[≠] 0) (𝓝 (graphJet t (areaTerm ht q (physical δ))
        (E1 ht q (physical δ)) (E2 ht q (physical δ))
        (G1 ht q (physical δ)) (G2 ht q (physical δ)) ξ₁ ξ₂ η₁ η₂)) := by
  have h := (numerator_limit ht q δ n ξ₁ ξ₂ η₁ η₂).div
    (gram_limit ht q (variation (physical δ) n) ξ₁ ξ₂ η₁ η₂) one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun s => div_right_comm _ _ _)

end Twisted.Geo.Koszul

/-! Exterior coordinates for arbitrary two-planes and the induced area form. -/
namespace Twisted.Geo.Koszul
open PolarCalculation

abbrev Six := Fin 6 → ℝ

def minors (x y : Idx → ℝ) : Six :=
  ![minor x y 0 1, minor x y 0 2, minor x y 0 3, minor x y 2 1, minor x y 3 1, minor x y 2 3]

theorem plucker (x y : Idx → ℝ) :
    let z := minors x y
    z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0 := by
  simp [minors,minor]
  poly_close

def sixEval (z : Six) (A : Idx → Idx → ℝ) : ℝ :=
  z 0 * A 0 1 + z 1 * A 0 2 + z 2 * A 0 3 +
    z 3 * A 2 1 + z 4 * A 3 1 + z 5 * A 2 3

def sixSquare (z : Six) (A : Components) : ℝ :=
  sixEval z fun i j => sixEval z (A i j)

theorem wedgeSquare_eq (x y : Idx → ℝ) (A : Components) :
    wedgeSquare x y A = sixSquare (minors x y) A := rfl

def gramCurv (g : Matrix Idx Idx ℝ) : Components :=
  fun i j k l => g i k * g j l - g i l * g j k

/-- Contract a decomposable two-form against the six signed minors. -/
theorem sixEval_decomposable (x y a b : Idx → ℝ) :
    sixEval (minors x y) (fun i j => a i * b j - a j * b i) =
      (∑ i, a i * x i) * (∑ j, b j * y j) - (∑ i, a i * y i) * (∑ j, b j * x j) := by
  simp [sixEval,minors,minor,Fin.sum_univ_four]
  poly_close

private def evalRow (g : Matrix Idx Idx ℝ) (x : Idx → ℝ) (i : Idx) : ℝ :=
  ∑ j, g i j * x j

private theorem evalGram (g : Matrix Idx Idx ℝ) (x y : Idx → ℝ) (i j : Idx) :
    sixEval (minors x y) (gramCurv g i j) =
      evalRow g x i * evalRow g y j - evalRow g x j * evalRow g y i := by
  rw [mul_comm (evalRow g x j)]
  exact sixEval_decomposable x y (g i) (g j)

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem evalRow_sum (g : Form) (x y : Idx → ℝ) :
    ∑ i, evalRow (atMat ht q g) y i * x i = graphPair ht q g x y := by
  simp only [evalRow,graphPair,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  poly_close

theorem sixSquare_gram (g : Form) (x y : Idx → ℝ) :
    sixSquare (minors x y) (gramCurv (atMat ht q g)) =
      graphPair ht q g x x * graphPair ht q g y y -
        graphPair ht q g x y * graphPair ht q g y x := by
  simp only [sixSquare,evalGram,sixEval_decomposable,evalRow_sum]
  poly_close

end Twisted.Geo.Koszul

/-! Subtract a varying four-form and rescale the single flat coordinate.
The subtraction vanishes identically on every decomposable bivector. -/
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

def flatScale (s : ℝ) (z : Six) : Six := ![s*z 0,z 1,z 2,z 3,z 4,z 5]
def restScale (s : ℝ) (z : Six) : Six := ![z 0,s*z 1,s*z 2,s*z 3,s*z 4,s*z 5]

def adjust (s H e₁ e₂ g₁ g₂ c : ℝ) (A B : Components) (z : Six) : ℝ :=
  H * z 0 ^ 2 + 2 * z 0 * (g₁*z 3 + g₂*z 4 - e₁*z 1 - e₂*z 2) +
  sixSquare (flatScale 0 z) A -
  (A 0 1 2 3 + A 2 3 0 1) * (z 1 * z 4 - z 2 * z 3) -
  c * sixSquare (restScale s z) B

theorem adjust_hom (s H e₁ e₂ g₁ g₂ c : ℝ) (A B : Components) (u : ℝ) (z : Six) :
    adjust s H e₁ e₂ g₁ g₂ c A B (u • z) = u^2 * adjust s H e₁ e₂ g₁ g₂ c A B z := by
  simp [adjust,sixSquare,sixEval,flatScale,restScale]
  grind only

def scaledForm {t : ℝ} (ht : regular t) (q : Label) (v : Form) (c s : ℝ) (z : Six) :=
  adjust s (flatProfile ht q v s) (rowProfile ht q v 2 0 s) (rowProfile ht q v 3 0 s)
    (rowProfile ht q v 2 1 s) (rowProfile ht q v 3 1 s) c (curvature ht q (family v s))
    (gramCurv (atMat ht q (family v s))) z

theorem adjust_eq (s H e₁ e₂ g₁ g₂ c : ℝ) (A B : Components) (z : Six)
    (hp : z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0)
    (h : A 0 1 0 1 = s^2*H)
    (x : A 0 1 0 2 = -(s*e₁)) (y : A 0 1 0 3 = -(s*e₂))
    (a : A 0 1 2 1 = s*g₁) (b : A 0 1 3 1 = s*g₂)
    (h₁ : A 0 2 0 1 = A 0 1 0 2) (h₂ : A 0 3 0 1 = A 0 1 0 3)
    (h₃ : A 2 1 0 1 = A 0 1 2 1) (h₄ : A 3 1 0 1 = A 0 1 3 1) :
    adjust s H e₁ e₂ g₁ g₂ c A B (flatScale s z) =
      sixSquare z A - c * s^2 * sixSquare z B := by
  simp [adjust,sixSquare,sixEval,flatScale,restScale,h₁,h₂,h₃,h₄,h,x,y,a,b]
  grind only

end Twisted.Geo.Koszul

/-! Strict positivity for the homogeneous form after the four-form adjustment. -/
namespace Twisted.Geo
open PolarCalculation

def leading (t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  H * u^2 + 2 * (g₁ * ξ₁ + g₂ * ξ₂ - e₁ * η₁ - e₂ * η₂) * u +
    rad₁ t * η₁^2 + 2 * curv₁ t * η₁ * ξ₂ + ang₁ t * ξ₂^2 +
    rad₂ t * η₂^2 - 2 * curv₂ t * η₂ * ξ₁ + ang₂ t * ξ₁^2 +
    2 * curv₃ t * (ξ₁ * η₂ - ξ₂ * η₁)

private def quadratic (a d b x y : ℝ) : ℝ := a*x^2 - 2*d*x*y + b*y^2

private theorem quadratic_strict {a d b : ℝ} (ha : 0 < a) (hd : 0 < a*b-d^2)
    (x y : ℝ) :
    0 ≤ quadratic a d b x y ∧ (quadratic a d b x y = 0 → x = 0 ∧ y = 0) := by
  by_cases hy : y = 0
  · subst y
    simp only [quadratic,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,add_zero]
    refine ⟨mul_nonneg ha.le (sq_nonneg _), fun h => ⟨?_,trivial⟩⟩
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left ha.ne')
  have h : 0 < a * quadratic a d b x y := by
    rw [show a * quadratic a d b x y = (a*x-d*y)^2 + (a*b-d^2)*y^2 by
      unfold quadratic; poly_close]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
  have hq := pos_of_mul_pos_right h ha.le
  exact ⟨hq.le,fun h0 => (hq.ne' h0).elim⟩

theorem leading_scale (t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ : ℝ) (hu : u ≠ 0) :
    leading t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ =
    graphJet t H e₁ e₂ g₁ g₂ (ξ₁/u) (ξ₂/u) (η₁/u) (η₂/u) * u^2 := by
  unfold leading graphJet
  field_simp

theorem leading_pos (t : ℝ) (ht : regular t) (H e₁ e₂ g₁ g₂ c b : ℝ)
    (hc : c < graphMin t H e₁ e₂ g₁ g₂) (hb : 0 < b) (u ξ₁ ξ₂ η₁ η₂ k : ℝ)
    (hne : ¬(u = 0 ∧ ξ₁ = 0 ∧ ξ₂ = 0 ∧ η₁ = 0 ∧ η₂ = 0 ∧ k = 0)) :
    0 < leading t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ + b * k^2 - c * u^2 := by
  have hk := mul_nonneg hb.le (sq_nonneg k)
  by_cases hu : u = 0
  · subst u
    have h2 : 0 < rad₂ t := by
      rw [rad₂_eq ht]
      exact rad₁_pos (reflected_regular ht)
    have hd2 : 0 < rad₂ t * ang₂ t - (-off₂ t)^2 := by
      rw [neg_sq]
      exact det₂_pos ht
    have ha := quadratic_strict (rad₁_pos ht) (det₁_pos ht) η₁ ξ₂
    have hd := quadratic_strict h2 hd2 η₂ ξ₁
    rw [show leading t H e₁ e₂ g₁ g₂ 0 ξ₁ ξ₂ η₁ η₂ + b * k^2 - c * 0^2 =
      quadratic (rad₁ t) (off₁ t) (ang₁ t) η₁ ξ₂ +
      quadratic (rad₂ t) (-off₂ t) (ang₂ t) η₂ ξ₁ + b * k^2 by
        unfold leading quadratic off₁ off₂; poly_close]
    by_contra! hn
    obtain ⟨ha₁,ha₂⟩ := ha.2 (by linarith only [hn,ha.1,hd.1,hk])
    obtain ⟨hd₁,hd₂⟩ := hd.2 (by linarith only [hn,ha.1,hd.1,hk])
    have hk0 : b * k^2 = 0 := by linarith only [hn,ha.1,hd.1,hk]
    exact hne ⟨rfl,hd₂,ha₂,ha₁,hd₁,sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left hb.ne')⟩
  · rw [leading_scale t H e₁ e₂ g₁ g₂ u ξ₁ ξ₂ η₁ η₂ hu]
    have h := hc.trans_le ((graph_minimum t ht H e₁ e₂ g₁ g₂).1
      (ξ₁/u) (ξ₂/u) (η₁/u) (η₂/u))
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hu)).trans_le
      (le_add_of_nonneg_right hk))

end Twisted.Geo

/-!
# The normal wedge of the round reference

All entries that couple 23 to first-order tilts vanish. Its diagonal
entry is strictly positive. The positive orbit contribution is evaluated
in the normalized radial variable x.
-/
namespace Twisted.Geo.Koszul
open PolarCalculation
variable {t : ℝ} (ht : regular t) (q : Label)

attribute [local simp] gamma_back_00 gamma_back_01 gamma_back_02 gamma_back_03
  gamma_back_10 gamma_back_11 gamma_back_12 gamma_back_13
  gamma_back_20 gamma_back_21 gamma_back_22 gamma_back_23
  gamma_back_30 gamma_back_31 gamma_back_32 gamma_back_33

local macro "evaluate_normal" : tactic => `(tactic|
  simp [curvature,linear,pair_back,dir,bracket,← D_U,← D_L,← D_M])

theorem back_0223 : curvature ht q back 0 2 2 3 = 0 := by
  evaluate_normal

theorem back_0323 : curvature ht q back 0 3 2 3 = 0 := by
  evaluate_normal

theorem back_2123 : curvature ht q back 2 1 2 3 = 0 := by
  evaluate_normal

theorem back_3123 : curvature ht q back 3 1 2 3 = 0 := by
  evaluate_normal

theorem back_2302 : curvature ht q back 2 3 0 2 = 0 := by
  evaluate_normal

theorem back_2303 : curvature ht q back 2 3 0 3 = 0 := by
  evaluate_normal

theorem back_2321 : curvature ht q back 2 3 2 1 = 0 := by
  evaluate_normal

theorem back_2331 : curvature ht q back 2 3 3 1 = 0 := by
  evaluate_normal

theorem back_2323 : curvature ht q back 2 3 2 3 =
    ((f₁ t)^2 + (1-(f₂ t)^2))^2 - 4*(1-(f₂ t)^2) -
      f₁ t * f₂ t * deriv f₁ t * deriv f₂ t := by
  evaluate_normal
  poly_close

open Radial.Scaled in
private theorem normal_orbit_pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < (Radial.Scaled.a x + (1-Radial.Scaled.b x))^2 - 4*(1-Radial.Scaled.b x) := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  have hP := (pos hx).2.2.2.1
  have he : (Radial.Scaled.a x + (1-Radial.Scaled.b x))^2 - 4*(1-Radial.Scaled.b x) =
      12*x^4*(1-x)^4/(P x)^2 := by
    unfold Radial.Scaled.a Radial.Scaled.b
    field_simp
    unfold Radial.Scaled.U Radial.Scaled.V Radial.Scaled.F Radial.Scaled.G Radial.Scaled.P Radial.Scaled.s
    poly_close
  rw [he]
  positivity

open Radial.Scaled in
private theorem normal_rate_pos (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    0 < p₁ x ∧ p₂ x < 0 := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  obtain ⟨hs,hF,hG,hP,_⟩ := pos hx
  constructor
  · unfold p₁ p
    positivity
  · unfold p₂ Radial.Scaled.q
    rw [neg_mul,neg_mul,neg_div]
    exact neg_neg_of_pos (by positivity)

theorem back_2323_pos : 0 < curvature ht q back 2 3 2 3 := by
  have hx := Radial.Scaled.radial_interior ht
  obtain ⟨hr,hs⟩ := normal_rate_pos _ hx
  have hf := f₁_pos ht
  have hg := f₂_pos ht
  have h₁ : 0 < deriv f₁ t := (f₁_derivative ht).deriv.symm ▸ mul_pos hr hf
  have h₂ : deriv f₂ t < 0 := (f₂_derivative ht).deriv.symm ▸ mul_neg_of_neg_of_pos hs hg
  rw [back_2323,f₁_sq ht,f₂_sq ht]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (mul_pos (mul_pos hf hg) h₁) h₂).trans
    (normal_orbit_pos _ hx))

end Twisted.Geo.Koszul

/-!
# Positivity of the rescaled form at zero

At zero the Gram penalty only acts on the flat coordinate. The remaining
five coordinates split into the four tilt directions, measured in the unit
frame, and the strictly positive normal direction, in the original frame.
-/
namespace Twisted.Geo.Koszul
open PolarCalculation

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem gram_rest_zero (z : Six) :
    sixSquare (restScale 0 z) (gramCurv (atMat ht q back)) = (z 0)^2 := by
  simp [sixSquare,sixEval,restScale,gramCurv,atMat,back,sq]

theorem scaledForm_zero (v : Slice) (n : Fin 3 → R) (c : ℝ) (z : Six) :
    scaledForm ht q (variation v n) c 0 z =
    leading t (areaTerm ht q v) (E1 ht q v) (E2 ht q v) (G1 ht q v) (G2 ht q v)
      (z 0) (f₁ t * z 3) (f₂ t * z 4) (f₁ t * z 1) (f₂ t * z 2) +
        curvature ht q back 2 3 2 3 * (z 5)^2 - c * (z 0)^2 := by
  have hf := (f₁_pos ht).ne'
  have hg := (f₂_pos ht).ne'
  rw [scaledForm,flat_value,(div_eq_iff hf).mp (E1_value ht q v n),
    (div_eq_iff hg).mp (E2_value ht q v n),(div_eq_iff hf).mp (G1_value ht q v n),
    (div_eq_iff hg).mp (G2_value ht q v n),family_zero,adjust,gram_rest_zero]
  simp [leading,sixSquare,sixEval,flatScale,
    back_0202,back_0203,back_0221,back_0231,back_0302,back_0303,back_0321,back_0331,
    back_2102,back_2103,back_2121,back_2131,back_3102,back_3103,back_3121,back_3131,
    back_0123,back_2301,back_0223,back_0323,back_2123,back_3123,
    back_2302,back_2303,back_2321,back_2331]
  poly_close

theorem scaledForm_pos (δ : ℝ) (n : Fin 3 → R) (c : ℝ) (hc : c < geomQ δ t q)
    (z : Six) (hz : 0 < ‖z‖) :
    0 < scaledForm ht q (variation (physical δ) n) c 0 z := by
  rw [scaledForm_zero]
  rw [geomQ_eq δ ht q,reduced] at hc
  refine leading_pos t ht _ _ _ _ _ c _ hc (back_2323_pos ht q) _ _ _ _ _ _ ?_
  rintro ⟨h₀,h₃,h₄,h₁,h₂,h₅⟩
  have hf := (f₁_pos ht).ne'
  have hg := (f₂_pos ht).ne'
  rw [mul_eq_zero_iff_left hf] at h₁ h₃
  rw [mul_eq_zero_iff_left hg] at h₂ h₄
  apply (norm_pos_iff.mp hz)
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃,h₄,h₅]

end Twisted.Geo.Koszul

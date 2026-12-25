import GeoKoszulGamma

/-! The flat second coefficient and the four mixed first coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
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
  ring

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
  ring

theorem row_factor (v : Form) (s : ℝ) (k : Idx) {l : Idx} (hl : l = 0 ∨ l = 1) :
    tk ht q (family v s) k l = s * rowProfile ht q v k l s := by
  rw [tk_eq, gamma_top v s (Or.inl rfl) hl, gamma_top v s (Or.inr rfl) hl,
    pair_scalar,pair_scalar]
  simp [rowProfile]
  ring

theorem flat_value (z : Slice) (n : Fin 3 → R) :
    flatProfile ht q (variation z n) 0 = areaTerm ht q z := by
  simp [flatProfile,pair_back,gamma_raw_00,gamma_raw_01,gamma_raw_10,gamma_raw_11,
    areaTerm,intrinsic]
  ring

theorem E1_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 2 0 0 / f₁ t = E1 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_00,gamma_raw_10,gamma_back_02,gamma_back_12,
    E1,rowA,rate₁,lam₃,d₁,d₂,d₃]
  field_simp
  ring

theorem E2_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 3 0 0 / f₂ t = E2 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_00,gamma_raw_10,gamma_back_03,gamma_back_13,
    E2,rowB,rate₂,lam₃,d₁,d₂,d₃]
  field_simp
  ring

theorem G1_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 2 1 0 / f₁ t = G1 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_01,gamma_raw_11,gamma_back_02,gamma_back_12,
    G1,rowA,rate₁,lam₃,d₁,d₂,d₃]
  field_simp
  ring

theorem G2_value (z : Slice) (n : Fin 3 → R) :
    rowProfile ht q (variation z n) 3 1 0 / f₂ t = G2 ht q z := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  simp [rowProfile,pair_back,gamma_raw_01,gamma_raw_11,gamma_back_03,gamma_back_13,
    G2,rowB,rate₂,lam₃,d₁,d₂,d₃]
  field_simp
  ring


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
end


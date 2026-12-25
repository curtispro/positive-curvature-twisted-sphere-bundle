import GeoKoszulGamma

/-! Curvature symmetries in the moving frame. The pair exchange uses the
inverse metric, so it is restricted to nonsingular members of the family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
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
  ring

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
  fin_cases k <;> fin_cases l <;> apply extR <;> intro t ht q <;>
    simp [linear,gamma,bracket,dir,hg 1 0,hg 2 0,hg 2 1,hg 3 0,hg 3 1,hg 3 2,
      h₀,D_U,D_L,D_M,U_L,U_M] <;> ring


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
    ring
  · simp [bracket,h2]
    rw [← pair_row ht q hd 2 u]
    simp only [pair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring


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
  ring

end Twisted.Geo.Koszul
end


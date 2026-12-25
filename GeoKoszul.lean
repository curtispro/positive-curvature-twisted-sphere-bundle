import GeoFrame

/-!
# The Koszul calculation along the flat T,K plane

All derivatives are the derivations of the actual cylinder fields. In the
ordered frame T,K,I,J the last two entries have lengths f₁ and f₂ at s=0.
The unused normal block of the variation is arbitrary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

abbrev Idx := Fin 4
abbrev Form := Idx → Idx → R
abbrev Vec := Idx → R

def scalar (s : ℝ) := liftR (Kernel9.RegularField.const s)
def a := liftR (Kernel9.RegularField.radial Gauge9.f₁sq_smooth)
def b := liftR (Kernel9.RegularField.radial Gauge9.f₂sq_smooth)

variable {t : ℝ} (ht : regular t) (q : Label)

@[simp] theorem scalar_at (s : ℝ) : atR ht q (scalar s) = s := rfl

@[simp] theorem D_scalar (s : ℝ) : D (scalar s) = 0 := by
  apply extR
  intro t ht q
  rw [scalar,D_lift]
  change deriv (fun _ : ℝ => s) t = 0
  simp

@[simp] theorem U_scalar (s : ℝ) : U (scalar s) = 0 := by
  apply extR
  intro t ht q
  rw [scalar,U_lift]
  change deriv (fun _ : ℝ => s) 0 = 0
  simp

@[simp] theorem L_scalar (s : ℝ) : L (scalar s) = 0 := by
  apply extR
  intro t ht q
  rw [scalar,L_lift]
  change deriv (fun _ : ℝ => s) 0 = 0
  simp

@[simp] theorem M_scalar (s : ℝ) : M (scalar s) = 0 := by
  apply extR
  intro t ht q
  rw [scalar,M_lift]
  change deriv (fun _ : ℝ => s) 0 = 0
  simp

@[simp] theorem scalar_zero : scalar 0 = 0 := rfl

@[simp] theorem a_at : atR ht q a = f₁ t ^ 2 := (f₁_sq ht).symm
@[simp] theorem b_at : atR ht q b = f₂ t ^ 2 := (f₁_sq (reflected_regular ht)).symm

@[simp] theorem Da_at : atR ht q (D a) = 2 * f₁ t * deriv f₁ t := by
  rw [a,D_lift]
  change deriv Gauge9.f₁sq t = _
  have he : Gauge9.f₁sq =ᶠ[𝓝 t] fun r => f₁ r ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (f₁_sq hr).symm
  erw [he.deriv_eq, ((f₁_derivative ht).differentiableAt.hasDerivAt.pow 2).deriv]
  norm_num

@[simp] theorem Db_at : atR ht q (D b) = 2 * f₂ t * deriv f₂ t := by
  rw [b,D_lift]
  change deriv Gauge9.f₂sq t = _
  have he : Gauge9.f₂sq =ᶠ[𝓝 t] fun r => f₂ r ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using
      (f₁_sq (reflected_regular hr)).symm
  erw [he.deriv_eq, ((f₂_derivative ht).differentiableAt.hasDerivAt.pow 2).deriv]
  norm_num

@[simp] theorem U_a : U a = 0 := by
  apply extR
  intro t ht q
  rw [a, U_lift]
  change deriv (fun _ : ℝ => Gauge9.f₁sq t) 0 = 0
  simp

@[simp] theorem L_a : L a = 0 := by
  apply extR
  intro t ht q
  rw [a, L_lift]
  change deriv (fun _ : ℝ => Gauge9.f₁sq t) 0 = 0
  simp

@[simp] theorem M_a : M a = 0 := by
  apply extR
  intro t ht q
  rw [a, M_lift]
  change deriv (fun _ : ℝ => Gauge9.f₁sq t) 0 = 0
  simp

@[simp] theorem U_b : U b = 0 := by
  apply extR
  intro t ht q
  rw [b, U_lift]
  change deriv (fun _ : ℝ => Gauge9.f₂sq t) 0 = 0
  simp

@[simp] theorem L_b : L b = 0 := by
  apply extR
  intro t ht q
  rw [b, L_lift]
  change deriv (fun _ : ℝ => Gauge9.f₂sq t) 0 = 0
  simp

@[simp] theorem M_b : M b = 0 := by
  apply extR
  intro t ht q
  rw [b, M_lift]
  change deriv (fun _ : ℝ => Gauge9.f₂sq t) 0 = 0
  simp

def back : Form := ![![1,0,0,0],![0,1,0,0],![0,0,a,0],![0,0,0,b]]

def variation (z : Slice) (n : Fin 3 → R) : Form :=
  ![![z.h,0,z.x,z.y],![0,z.k,z.i,z.j],![z.x,z.i,n 0,n 1],![z.y,z.j,n 1,n 2]]

def family (v : Form) (s : ℝ) : Form := fun i j => back i j + scalar s * v i j

def dir : Idx → R → R := ![D,U,L,M]

/-- Pair a covector with the bracket in the ordered frame T,K,I,J. -/
def bracket (u : Vec) : Form :=
  ![![0,0,0,0],![0,0,2*u 3,-2*u 2],![0,-2*u 3,0,2*u 1],![0,2*u 2,-2*u 1,0]]

/-- Twice the connection of the first kind. -/
def gamma (g : Form) (i j : Idx) : Vec := fun k =>
  dir i (g j k) + dir j (g i k) - dir k (g i j) -
  bracket (g i) j k + bracket (g j) k i + bracket (g k) i j

theorem gamma_family (v : Form) (s : ℝ) (i j k : Idx) :
    gamma (family v s) i j k = gamma back i j k + scalar s * gamma v i j k := by
  have hd (i : Idx) (f h : R) : dir i (f + scalar s * h) =
      dir i f + scalar s * dir i h := by
    fin_cases i <;> simp [dir]
  have hb (i j k : Idx) : bracket (family v s i) j k =
      bracket (back i) j k + scalar s * bracket (v i) j k := by
    unfold family
    fin_cases j <;> fin_cases k <;> simp [bracket,mul_add,mul_left_comm (2:R) (scalar s)]
  unfold gamma
  rw [hb,hb,hb]
  simp only [family,hd,mul_add,mul_sub]
  abel

@[simp] theorem family_zero (v : Form) : family v 0 = back := by
  funext i j
  simp [family]

def atMat (g : Form) : Matrix Idx Idx ℝ := Matrix.of fun i j => atR ht q (g i j)

def inverse0 (t : ℝ) : Matrix Idx Idx ℝ :=
  Matrix.diagonal ![1,1,(f₁ t ^ 2)⁻¹,(f₂ t ^ 2)⁻¹]

theorem inverse0_spec : atMat ht q back * inverse0 t = 1 := by
  have h1 := (f₁_pos ht).ne'
  have h2 := (f₂_pos ht).ne'
  ext i j
  rw [inverse0, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [atMat,back,h1,h2]


def pair (g : Form) (u v : Vec) : ℝ :=
  ∑ i, ∑ j, (atMat ht q g)⁻¹ i j * atR ht q (u i) * atR ht q (v j)

theorem pair_back (u v : Vec) : pair ht q back u v =
    atR ht q (u 0) * atR ht q (v 0) + atR ht q (u 1) * atR ht q (v 1) +
    atR ht q (u 2) * atR ht q (v 2) / f₁ t ^ 2 +
    atR ht q (u 3) * atR ht q (v 3) / f₂ t ^ 2 := by
  rw [pair,Matrix.inv_eq_right_inv (inverse0_spec ht q)]
  simp [inverse0, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

theorem pair_scalar (g : Form) (s : ℝ) (u v : Vec) :
    pair ht q g (fun i => scalar s * u i) v = s * pair ht q g u v := by
  simp only [pair,map_mul,scalar_at,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_scalar' (g : Form) (s : ℝ) (u v : Vec) :
    pair ht q g u (fun i => scalar s * v i) = s * pair ht q g u v := by
  simp only [pair,map_mul,scalar_at,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inv_cont (v : Form) (i j : Idx) :
    ContinuousAt (fun s => (atMat ht q (family v s))⁻¹ i j) 0 := by
  let g (s : ℝ) := atMat ht q (family v s)
  have hm : ∀ i j, ContDiffAt ℝ 0 (fun s => g s i j) 0 := by
    intro i j
    simp only [g, atMat, Matrix.of_apply, family, map_add, map_mul, scalar_at]
    fun_prop
  have hd : (g 0).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := inverse0 t)
    simpa only [g,family_zero] using inverse0_spec ht q
  exact (Atlas.inverse_contDiffAt (M:=g) (n:=0) hm hd i j).continuousAt

theorem pair_cont (v : Form) (u w : ℝ → Vec)
    (hu : ∀ i, ContinuousAt (fun s => atR ht q (u s i)) 0)
    (hw : ∀ i, ContinuousAt (fun s => atR ht q (w s i)) 0) :
    ContinuousAt (fun s => pair ht q (family v s) (u s) (w s)) 0 := by
  unfold pair
  have h := inv_cont ht q v
  simp only [Fin.sum_univ_four]
  repeat' first | apply ContinuousAt.add | exact ((h _ _).mul (hu _)).mul (hw _)

theorem gamma_cont (v : Form) (i j k : Idx) :
    ContinuousAt (fun s => atR ht q (gamma (family v s) i j k)) 0 := by
  simp only [gamma_family,map_add,map_mul,scalar_at]
  fun_prop


end Twisted.Geo.Koszul
end

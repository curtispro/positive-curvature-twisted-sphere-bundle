import FamRealMetricField

/-! The first integral changes only the spin angle. The distorted base
    norm and the correction to its connection descend through that change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Metric10
open Atlas Hopf Glide Filter Topology End8
open scoped ContDiff
open Pole (Pair)
variable {a p ε b : ℝ}

def area (u v : Pair) : ℝ := u 0*v 1 - u 1*v 0

theorem area_rotate (s : ℝ) (u v : Pair) :
    area (Pole.rotate s u) (Pole.rotate s v) = area u v := by
  calc
    _ = (Real.sin s ^ 2 + Real.cos s ^ 2)*area u v := by
      simp [area,Pole.rotate,-Real.sin_sq_add_cos_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

def addSpin (a p : ℝ) (x : X) (v : Pair) :=
  p^2 * quotient a (1-Glide.z x^2) * Glide.z x / (1+p^2*cap a (1-Glide.z x^2)) *
    area (axisPair x) v

theorem spin_rotate (a p θ : ℝ) (x : X) (v : Pair) :
    addSpin a p (rotateI θ x) (Pole.rotate (-(2*θ)) v) = addSpin a p x v := by
  rw [addSpin,z_I,axis_I,area_rotate]; rfl

theorem spin_vert (a p : ℝ) (q : Label) (v : X) (l : X → ℝ) :
    vert a p l q.val v =
    -σ₁ q.val v + addSpin a p q.val (Core.tangent q.val v) + fderiv ℝ l q.val v := by
  rw [vert,addSpin,one_sub_z,omega]
  simp [σ₁,area,Core.tangent,axisPair,Coframe.i,Coframe.j,Coframe.k,dotProduct,
    Fin.sum_univ_succ,σ₂,σ₃,Gauge9.generatorJ]
  ring

theorem warp_norm (a p : ℝ) (q : Label) (v : Pair) :
    warp a p q.val v ⬝ᵥ warp a p q.val v = v ⬝ᵥ v +
    latitude a p q.val * (axisPair q.val ⬝ᵥ v)^2 := by
  rw [warp,latitude,one_sub_z]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm v (axisPair q.val)]
  have he : axisPair q.val ⬝ᵥ axisPair q.val = Glide.W q.val := by
    simp [axisPair,dotProduct,Fin.sum_univ_succ,Glide.W]; ring
  rw [he]; ring

def rotD (θ k : ℝ) (x v : X) :=
  Real.cos θ • v + (-Real.sin θ*k) • x +
    (Real.sin θ • generatorI v + (Real.cos θ*k) • generatorI x)

theorem rotD_path {f : ℝ → X} {v : X} (h : HasDerivAt f v 0)
    {θ : ℝ → ℝ} {k : ℝ} (hθ : HasDerivAt θ k 0) :
    HasDerivAt (fun t => rotateI (θ t) (f t)) (rotD (θ 0) k (f 0) v) 0 := by
  have hh := hasDerivAt_pi.mp h
  have hg : HasDerivAt (fun r => generatorI (f r)) (generatorI v) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hh 1).neg
    · exact hh 0
    · exact hh 3
    · exact (hh 2).neg
  apply ((hθ.cos.fun_smul h).fun_add (hθ.sin.fun_smul hg)).congr_deriv
  simp [rotD,neg_mul]

theorem rotD_base (θ k : ℝ) (x v : X) :
    Core.tangent (rotateI θ x) (rotD θ k x v) =
      Pole.rotate (-(2*θ)) (Core.tangent x v) := by
  rw [← tangent_rotateI]
  funext i
  fin_cases i <;> simp [rotD,Core.tangent,rotateI,σ₂,σ₃] <;> ring

theorem rotD_spin (θ k : ℝ) (q : Label) (v : X) :
    σ₁ (rotateI θ q.val) (rotD θ k q.val v) = σ₁ q.val v + k := by
  calc
    _ = (Real.sin θ^2 + Real.cos θ^2) * (σ₁ q.val v + k*σ₀ q.val q.val) := by
      simp [rotD,rotateI,σ₁,σ₀,-Real.sin_sq_add_cos_sq]; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,σ₀_unit]; ring

theorem shifted_form (a p : ℝ) (l : X → ℝ) (q : Label) (v : X)
    (hv : q.val ⬝ᵥ v = 0) :
    let θ := -l q.val
    let y := rotateI θ q.val
    let u := rotD θ (-(fderiv ℝ l q.val v)) q.val v
    warp a p y (Core.tangent y u) =
      Pole.rotate (-(2*θ)) ![alpha a p q.val v,beta a p q.val v] ∧
    vert a p l q.val v = -σ₁ y u + addSpin a p y (Core.tangent y u) := by
  dsimp only
  rw [rotD_base,warp_frame,warp_tangent _ _ _ _ hv,spin_vert,spin_rotate,rotD_spin]
  exact ⟨rfl,by ring⟩

theorem warped_inj (a p : ℝ) (q : Label) (v : Pair) (hv : warp a p q.val v = 0) : v = 0 := by
  have h := warp_norm a p q v
  rw [hv,zero_dotProduct] at h
  have hu : 0 ≤ latitude a p q.val := by
    have hc : 0 ≤ cap a (Glide.W q.val) := Real.smoothTransition.nonneg _
    have hw : 0 ≤ Glide.W q.val := by unfold Glide.W; positivity
    rw [latitude,one_sub_z,quotient]; positivity
  have h' := mul_nonneg hu (sq_nonneg (axisPair q.val ⬝ᵥ v))
  have hd : v ⬝ᵥ v ≤ 0 := by linarith only [h,h']
  simp [dotProduct,Fin.sum_univ_succ] at hd
  funext i
  fin_cases i <;> simp <;> nlinarith only [hd,sq_nonneg (v 0),sq_nonneg (v 1)]

end Twisted.Metric10
end


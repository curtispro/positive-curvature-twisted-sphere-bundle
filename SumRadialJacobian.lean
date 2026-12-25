import SumRadial
/-! The real Jacobian of the gluing map is negative at every point of
its domain. This distinguishes the orientations of the two affine pieces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

private lemma rank_one_det {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] ℝ) (x : E) :
    LinearMap.det (LinearMap.id + L.smulRight x) = 1 + L x := by
  let b := Module.finBasis ℝ E
  let u := fun i => b.repr x i
  let v := fun i => L (b i)
  have he : LinearMap.toMatrix b b (L.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have hv : v ⬝ᵥ u = L x := by
    simpa only [v,u,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg L (b.sum_repr x)
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
      Matrix.det_one_add_replicateCol_mul_replicateRow,hv]

private def invScale (p : ℂ × ℂ) : ℝ :=
  (Complex.normSq p.1 + Complex.normSq p.2)⁻¹

private lemma invScale_diff {p : ℂ × ℂ} (h : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    DifferentiableAt ℝ invScale p := by
  have hnorm : ContDiff ℝ ∞ Complex.normSq := by
    simp only [show ⇑Complex.normSq = fun x => x.re*x.re + x.im*x.im from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hh : ContDiff ℝ ∞ (fun z : ℂ × ℂ => Complex.normSq z.1 + Complex.normSq z.2) :=
    (hnorm.comp contDiff_fst).add (hnorm.comp contDiff_snd)
  exact (hh.differentiable (by simp) p).inv (sum_positive h).ne'

private lemma invScale_eval {p : ℂ × ℂ} (h : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    fderiv ℝ invScale p p = -2 * invScale p := by
  let γ := fun t : ℝ => t • p
  have hp : γ 1 = p := one_smul _ _
  have hγ : HasDerivAt γ p 1 := by simpa [γ] using (hasDerivAt_id' (1:ℝ)).smul_const p
  have hc := ((show DifferentiableAt ℝ invScale (γ 1) by rw [hp]; exact invScale_diff h).hasFDerivAt
    ).comp_hasDerivAt 1 hγ
  rw [hp] at hc
  have he : invScale ∘ γ = fun t : ℝ => (t*t)⁻¹ * invScale p := by
    funext t
    simp only [invScale,Function.comp_apply,γ,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,
      Complex.normSq_mul,Complex.normSq_ofReal,← mul_add,mul_inv]
  rw [he] at hc
  have ht := (hasDerivAt_id' (1:ℝ)).fun_mul (hasDerivAt_id' (1:ℝ))
  have hd := (ht.inv (by norm_num)).mul_const (invScale p)
  have hq := hc.unique hd; norm_num at hq; simpa using hq

theorem radial_jacobian {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    LinearMap.det (fderiv ℝ (fun z : ℂ × ℂ => radial z.1 z.2) (r,s)).toLinearMap =
      -((Complex.normSq r + Complex.normSq s)⁻¹ ^ 4) := by
  let p := (r,s)
  let L := fderiv ℝ invScale p
  have hp : 0 < invScale p := inv_pos.mpr (sum_positive h)
  have hf : (fun z : ℂ × ℂ => radial z.1 z.2) = fun z => invScale z • z := by
    funext z
    apply Prod.ext <;> simp [radial,invScale,Complex.real_smul,div_eq_mul_inv,mul_comm]
  have hD : (fderiv ℝ (fun z : ℂ × ℂ => radial z.1 z.2) p).toLinearMap =
      invScale p • (LinearMap.id + ((invScale p)⁻¹ • L.toLinearMap).smulRight p) := by
    have hi : HasFDerivAt (fun z : ℂ × ℂ => z) (ContinuousLinearMap.id ℝ _) p := hasFDerivAt_id p
    rw [hf,((invScale_diff (p:=p) h).hasFDerivAt.fun_smul hi).fderiv]
    apply LinearMap.ext
    intro v
    change invScale p • v + L v • p = invScale p • (v + ((invScale p)⁻¹ * L v) • p)
    rw [smul_add,smul_smul,mul_inv_cancel_left₀ hp.ne']
  have he : ((invScale p)⁻¹ • L.toLinearMap) p = -2 := by
    change (invScale p)⁻¹ * (fderiv ℝ invScale p p) = _
    rw [invScale_eval (p:=p) h,mul_comm (-2),inv_mul_cancel_left₀ hp.ne']
  have hd : Module.finrank ℝ (ℂ × ℂ) = 4 := by simp [Module.finrank_prod]
  rw [hD,LinearMap.det_smul,rank_one_det,he,hd]
  change invScale p ^ 4 * (1 + -2) = -(invScale p ^ 4)
  ring

theorem radial_orientation {r s : ℂ} (h : r ≠ 0 ∨ s ≠ 0) :
    LinearMap.det (fderiv ℝ (fun z : ℂ × ℂ => radial z.1 z.2) (r,s)).toLinearMap < 0 := by
  rw [radial_jacobian h]
  have hp := sum_positive h
  exact neg_neg_of_pos (by positivity)
end Twisted.Incidence.SumModel
end

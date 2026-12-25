import GeoFrame

/-! Identification of the gauge-fixed frame calculation with the spin density.
The quotient derivatives are evaluated on the regular cylinder only. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Geo
open Kernel9 PolarCalculation First9 Filter Topology

variable {t : ℝ} {f g : FieldOnCylinder} {a : ℝ → ℝ}

private theorem T_deriv (hf : RegularField f) (ht : regular t) (q : Label) :
    HasDerivAt (fun r => f r q) (T f t q) t := by
  apply DifferentiableAt.hasDerivAt
  obtain ⟨F,hF,ef⟩ := hf
  have hd := ((hF (t,q.val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
  apply hd.differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (ef r q hr).symm

private theorem T_quot (hf : RegularField f) (ha : SmoothTime a) (ht : regular t)
    (hp : 0 < a t) (q : Label) :
    T (fun r p => f r p / a r) t q = (T f t q - deriv a t / a t * f t q) / a t := by
  have hd := ((ha t ht).differentiableAt (by simp)).hasDerivAt
  have hh := (T_deriv hf ht q).div hd hp.ne'
  change deriv ((fun r => f r q) / a) t = _
  rw [hh.deriv]
  field_simp

private theorem T_B (hf : RegularField f) (ha : SmoothTime a) (ht : regular t)
    (hp : 0 < a t) (q : Label) :
    T (fB a f) t q =
    (T (T f) t q - deriv a t / a t * T f t q) / (2*a t) := by
  have hd := ((ha t ht).differentiableAt (by simp)).hasDerivAt.const_mul 2
  have hh := (T_deriv (f:=T f) hf.radial_deriv ht q).div hd (mul_ne_zero two_ne_zero hp.ne')
  change deriv ((fun r => T f r q) / (fun r => 2*a r)) t = _
  rw [hh.deriv]
  field_simp

private theorem X_B (a : ℝ → ℝ) (f : FieldOnCylinder) (t : ℝ) (q : Label) :
    X (fB a f) t q = X (T f) t q / (2*a t) := by
  exact deriv_div_const (c := fun r => T f t (Hopf.spin r q)) (2*a t)

private theorem bare_area (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    areaTerm ht q (bare (liftR hf) (liftR hg)) = fB f₁ f t q ^ 2 + fB f₂ g t q ^ 2 := by
  simp [areaTerm,bare,intrinsic,ba,bb,aa,ab,fB,T]
  ring

private theorem bare_E1 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    E1 ht q (bare (liftR hf) (liftR hg)) = T (fB f₁ f) t q := by
  rw [T_B hf f₁_smooth ht (f₁_pos ht)]
  simp [E1,rowA,bare,ba,aa,ab,rate₁,T]

private theorem bare_E2 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    E2 ht q (bare (liftR hf) (liftR hg)) = T (fB f₂ g) t q := by
  rw [T_B hg f₂_smooth ht (f₂_pos ht)]
  simp [E2,rowB,bare,bb,aa,ab,rate₂,T]


private theorem bare_G1 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    G1 ht q (bare (liftR hf) (liftR hg)) = fG₁ f g t q := by
  let k : FieldOnCylinder := fun r p => X f r p - 2*g r p
  have hk : RegularField k := hf.alongK.sub ((RegularField.const 2).mul hg)
  have hel : liftR hk = U (liftR hf) - 2 * liftR hg := by
    apply extR
    intro r hr p
    simp [k,X,map_ofNat]
  have hca : ca (bare (liftR hf) (liftR hg)) = 2 * liftR hk := by
    rw [hel]
    apply extR
    intro r hr p
    simp [ca,bare,map_ofNat]
    ring
  have hC : T (fC₁ f g) t q = (T k t q - rate₁ t * k t q) / f₁ t :=
    T_quot hk f₁_smooth ht (f₁_pos ht) q
  unfold G1 fG₁
  rw [hca,hC,X_B]
  simp [rowA,bare,ba,bb,fB,T,X,map_ofNat]
  unfold T
  ring

private theorem bare_G2 (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    G2 ht q (bare (liftR hf) (liftR hg)) = fG₂ f g t q := by
  let k : FieldOnCylinder := fun r p => X g r p + 2*f r p
  have hk : RegularField k := hg.alongK.add ((RegularField.const 2).mul hf)
  have hel : liftR hk = U (liftR hg) + 2 * liftR hf := by
    apply extR
    intro r hr p
    simp [k,X,map_ofNat]
  have hcb : cb (bare (liftR hf) (liftR hg)) = 2 * liftR hk := by
    rw [hel]
    apply extR
    intro r hr p
    simp [cb,bare,map_ofNat]
    ring
  have hC : T (fC₂ f g) t q = (T k t q - rate₂ t * k t q) / f₂ t :=
    T_quot hk f₂_smooth ht (f₂_pos ht) q
  unfold G2 fG₂
  rw [hcb,hC,X_B]
  simp [rowB,bare,ba,bb,fB,T,X,map_ofNat]
  unfold T
  ring

theorem bare_fQ (hf : RegularField f) (hg : RegularField g) (ht : regular t) (q : Label) :
    reduced ht q (bare (liftR hf) (liftR hg)) = fQ f g t q := by
  unfold reduced
  rw [bare_area,bare_E1,bare_E2,bare_G1,bare_G2]
  rfl

theorem bare_eq (ht : regular t) (q : Label) (δ : ℝ) :
    reduced ht q (bare (liftR ((ki_regular δ).sub li_regular))
      (liftR ((kj_regular δ).sub lj_regular))) = matchedDensity δ q 0 t := by
  rw [bare_fQ,← fQ_matched,Hopf.spin_zero]
  rfl

end Twisted.Geo
end

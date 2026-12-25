import IncidenceCharts

/-! The four affine patches exhaust the incidence locus and identify
two representatives exactly when they represent the same atlas point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Incidence
open Atlas Projectivization

theorem affine_injective (c : Chart) : Function.Injective (affine c) := by
  rcases c with ⟨a,b⟩
  intro p q he
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := affine_eq.mp he
  have h₁ : s = 1 := by
    have hv := congrFun hs (if a then 1 else 0)
    cases a <;> simpa [line] using hv
  have h₂ : r = 1 := by
    have hv := congrFun hr (if b then if a then 1 else 0 else 2)
    cases a <;> cases b <;> simpa [plane] using hv
  rw [h₁,one_smul] at hs
  rw [h₂,one_smul] at hr
  have hz : z p = z q := by
    have hv := congrFun hs.symm (if a then 0 else 1)
    cases a <;> simpa [line] using hv
  have hw : w p = w q := by
    have hv := congrFun hr.symm (if b then 2 else if a then 1 else 0)
    cases a <;> cases b <;> simpa [plane] using hv
  exact (unpack p).symm.trans ((congrArg₂ pack hz hw).trans (unpack q))

theorem affine_overlap {c d : Chart} {p q : X} (h : affine c p = affine d q) :
    overlap c d p := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨c,d⟩
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := affine_eq.mp h.symm
  constructor
  · intro hne hz
    have hv := congrFun hs (if c then 1 else 0)
    cases a <;> cases c <;> simp [line,hz] at hne hv
  · intro hne hw
    have hv := congrFun hr (if d then if c then 1 else 0 else 2)
    cases b <;> cases d <;> cases a <;> cases c <;> simp [plane,hw] at hne hv

theorem affine_iff {c d : Chart} {p q : X} :
    affine c p = affine d q ↔ SamePoint c p d q := by
  refine ⟨fun he => ?_,affine_same⟩
  have h := (affine_overlap he).samePoint
  have hq := affine_injective d ((affine_same h).symm.trans he)
  rwa [← hq]

theorem toBlowUp_injective : Function.Injective toBlowUp := by
  refine fun r s => Quotient.inductionOn₂ r s ?_
  rintro ⟨c,p⟩ ⟨d,q⟩ h
  exact param_eq.mpr (affine_iff.mp h)

theorem line_normalize (g : Fin 2 → ℂ) (hg : g ≠ 0) :
    ∃ (a : Bool) (u s : ℂ), s ≠ 0 ∧ s • line a u = g := by
  by_cases h : g 0 = 0
  · have h₁ : g 1 ≠ 0 := by
      intro h'
      exact hg (by funext i;fin_cases i <;> simp [h,h'])
    refine ⟨true,0,g 1,h₁,?_⟩
    funext i
    fin_cases i <;> simp [line,h]
  · refine ⟨false,g 1 / g 0,g 0,h,?_⟩
    funext i
    fin_cases i <;> simp [line]
    field_simp

theorem plane_normalize (a : Bool) (u : ℂ) (f : Fin 3 → ℂ)
    (h : f 0 * line a u 1 = f 1 * line a u 0) :
    ∃ (b : Bool) (v r : ℂ), r • plane a b u v = f := by
  let t := f (if a then 1 else 0)
  have h₀ : f 0 = line a u 0 * t := by
    cases a <;> simp [line,t] at h ⊢
    exact h.trans (mul_comm _ _)
  have h₁ : f 1 = line a u 1 * t := by
    cases a <;> simp [line,t] at h ⊢
    exact h.symm.trans (mul_comm _ _)
  by_cases hz : f 2 = 0
  · refine ⟨true,0,t,?_⟩
    funext i
    fin_cases i
    · change _ = f 0; rw [h₀];cases a <;> simp [line,plane,mul_comm]
    · change _ = f 1; rw [h₁];cases a <;> simp [line,plane,mul_comm]
    · cases a <;> simp [plane,hz]
  · refine ⟨false,t / f 2,f 2,?_⟩
    funext i
    fin_cases i
    · change _ = f 0; rw [h₀];cases a <;> simp [line,plane] <;> field_simp
    · change _ = f 1; rw [h₁];cases a <;> simp [line,plane] <;> field_simp
    · cases a <;> simp [plane]

theorem toBlowUp_surjective : Function.Surjective toBlowUp := by
  rintro ⟨⟨P,L⟩,h⟩
  obtain ⟨a,u,s,hs,hg⟩ := line_normalize L.rep L.rep_nonzero
  change P.rep 0 * L.rep 1 = P.rep 1 * L.rep 0 at h
  rw [← hg,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm,mul_left_comm (P.rep 1),mul_right_inj' hs] at h
  obtain ⟨b,v,r,hr⟩ := plane_normalize a u P.rep h
  refine ⟨param (a,b) (pack u v),Subtype.ext ?_⟩
  rw [toBlowUp_param]
  apply Prod.ext
  · dsimp only [affine,pack_z,pack_w]
    exact (((mk_eq_mk_iff' ℂ _ _ P.rep_nonzero (plane_ne a b u v)).mpr ⟨r,hr⟩).symm.trans
      (mk_rep P))
  · dsimp only [affine,pack_z,pack_w]
    exact (((mk_eq_mk_iff' ℂ _ _ L.rep_nonzero (line_ne a u)).mpr ⟨s,hg⟩).symm.trans
      (mk_rep L))

/-- Bijection with the incidence subspace of ℂP² × ℂP¹. -/
def surfaceEquiv : Surface ≃ BlowUp :=
  Equiv.ofBijective toBlowUp ⟨toBlowUp_injective,toBlowUp_surjective⟩

theorem surfaceEquiv_param (c : Chart) (p : X) :
    surfaceEquiv (param c p) = affine c p := rfl

end Twisted.Incidence
end

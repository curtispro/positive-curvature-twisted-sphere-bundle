import Twisted.Manifold

/-! The point blow-up of the complex projective plane in homogeneous coordinates.
The base coordinates [A:B] record a line through [0:0:1]. The incidence
equation for a point [X:Y:Z] on that line is XB = YA. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Incidence
open Atlas Projectivization

abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)

def incident (r : CP 2 × CP 1) : Prop :=
  r.1.rep 0 * r.2.rep 1 = r.1.rep 1 * r.2.rep 0

abbrev BlowUp := {r : CP 2 × CP 1 // incident r}

/-- The equation is independent of the two choices of homogeneous coordinates. -/
theorem incident_mk (f : Fin 3 → ℂ) (g : Fin 2 → ℂ) (hf : f ≠ 0) (hg : g ≠ 0) :
    incident (mk ℂ f hf,mk ℂ g hg) ↔ f 0 * g 1 = f 1 * g 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ f hf
  obtain ⟨b,hb⟩ := exists_smul_eq_mk_rep ℂ g hg
  dsimp only [incident]
  rw [← ha,← hb]
  change (a.val * f 0) * (b.val * g 1) = (a.val * f 1) * (b.val * g 0) ↔ _
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (f 1),
    mul_right_inj' (mul_ne_zero a.ne_zero b.ne_zero)]

def line (a : Bool) (u : ℂ) : Fin 2 → ℂ :=
  if a then ![u,1] else ![1,u]

def plane (a b : Bool) (u v : ℂ) : Fin 3 → ℂ :=
  if a then
    if b then ![u,1,v] else ![u*v,v,1]
  else
    if b then ![1,u,v] else ![v,u*v,1]

theorem line_ne (a : Bool) (u : ℂ) : line a u ≠ 0 := by
  intro h
  have he := congrFun h (if a then 1 else 0)
  cases a <;> simp [line] at he

theorem plane_ne (a b : Bool) (u v : ℂ) : plane a b u v ≠ 0 := by
  intro h
  have he := congrFun h (if b then if a then 1 else 0 else 2)
  cases a <;> cases b <;> simp [plane] at he

def affine (c : Chart) (p : X) : BlowUp :=
  ⟨(mk ℂ (plane c.1 c.2 (z p) (w p)) (plane_ne _ _ _ _),
    mk ℂ (line c.1 (z p)) (line_ne _ _)),by
      rw [incident_mk]
      rcases c with ⟨a,b⟩
      cases a <;> cases b <;> simp [line,plane,mul_comm]⟩

theorem affine_eq {a b c d : Bool} {p q : X} :
    affine (a,b) p = affine (c,d) q ↔
      (∃ r : ℂ, r • plane c d (z q) (w q) = plane a b (z p) (w p)) ∧
      (∃ s : ℂ, s • line c (z q) = line a (z p)) := by
  simp only [affine,Subtype.mk.injEq,Prod.mk.injEq,mk_eq_mk_iff']

theorem affine_base (a b : Bool) (p : X) (h : z p ≠ 0) :
    affine (a,b) p = affine (!a,b) (changeBase b p) := by
  rw [affine_eq]
  constructor
  · refine ⟨if b then z p else 1,?_⟩
    funext i
    cases a <;> cases b <;> fin_cases i <;>
      simp [changeBase,pack_z,pack_w,plane] <;> field_simp
  · refine ⟨z p,?_⟩
    funext i
    cases a <;> fin_cases i <;> simp [changeBase,pack_z,line,h]

theorem affine_fiber (a b : Bool) (p : X) (h : w p ≠ 0) :
    affine (a,b) p = affine (a,!b) (changeFiber p) := by
  rw [affine_eq]
  constructor
  · refine ⟨w p,?_⟩
    funext i
    cases a <;> cases b <;> fin_cases i <;>
      simp [changeFiber,pack_z,pack_w,plane] <;> field_simp
  · exact ⟨1,by simp [changeFiber,pack_z]⟩

theorem affine_same {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    affine c p = affine d q := by
  induction h with
  | refl => rfl
  | base a b p h => exact affine_base a b p h
  | fiber a b p h => exact affine_fiber a b p h
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

def toBlowUp : Surface → BlowUp :=
  Quotient.lift (fun p : Chart × X => affine p.1 p.2) (fun _ _ h => affine_same h)

theorem toBlowUp_param (c : Chart) (p : X) :
    toBlowUp (param c p) = affine c p := rfl

end Twisted.Incidence
end

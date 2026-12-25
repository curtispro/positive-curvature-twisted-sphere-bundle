import IncidenceDiffeomorph

/-! The projection to the projective plane replaces precisely [0:0:1]
by a projective line. Off that point the projection is a homeomorphism.
In the two affine charts around the exceptional curve the formulas are
(u,v) ↦ (v,uv) and (u,v) ↦ (uv,v). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.Incidence
open Atlas Projectivization Set

def blowDown (r : BlowUp) : CP 2 := r.val.1

def center : CP 2 := mk ℂ ![0,0,1] (by
  intro h
  have h₂ := congrFun h 2
  simp at h₂)

theorem center_iff (P : CP 2) :
    P = center ↔ P.rep 0 = 0 ∧ P.rep 1 = 0 := by
  have h : ![(0 : ℂ),0,1] ≠ (0 : Fin 3 → ℂ) := by
    intro he
    have hv := congrFun he 2
    simp at hv
  have he : P = center ↔ ∃ c : ℂ, c • ![(0 : ℂ),0,1] = P.rep := by
    rw [← mk_eq_mk_iff' ℂ _ _ P.rep_nonzero h,mk_rep]
    rfl
  rw [he]
  constructor
  · rintro ⟨c,hc⟩
    rw [← hc]
    simp
  · rintro ⟨h₀,h₁⟩
    refine ⟨P.rep 2,?_⟩
    funext i
    fin_cases i <;> simp [h₀,h₁]

theorem incident_center (L : CP 1) : incident (center,L) := by
  have h := (center_iff center).mp rfl
  simp [incident,h.1,h.2]

/-- The fiber over the center is the full projective line. -/
def exceptional : CP 1 ≃ₜ {r : BlowUp // blowDown r = center} where
  toFun L := ⟨⟨(center,L),incident_center L⟩,rfl⟩
  invFun r := r.val.val.2
  left_inv _ := rfl
  right_inv r := Subtype.ext (Subtype.ext (Prod.ext r.property.symm rfl))
  continuous_toFun := ((continuous_const.prodMk continuous_id).subtype_mk
    incident_center).subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_val.snd

theorem incident_unique {P : CP 2} (h : P ≠ center) :
    ∃! L : CP 1, incident (P,L) := by
  let f : Fin 2 → ℂ := ![P.rep 0,P.rep 1]
  have hf : f ≠ 0 := by
    intro he
    exact h ((center_iff _).mpr ⟨congrFun he 0,congrFun he 1⟩)
  refine ⟨mk ℂ f hf,?_,?_⟩
  · have hi : incident (mk ℂ P.rep P.rep_nonzero,mk ℂ f hf) :=
      (incident_mk _ _ _ _).mpr (mul_comm _ _)
    rwa [mk_rep] at hi
  · intro L hL
    change P.rep 0 * L.rep 1 = P.rep 1 * L.rep 0 at hL
    apply Eq.symm
    refine Eq.trans ?_ (mk_rep L)
    apply (proj_minors (n:=1) ⟨f,hf⟩ ⟨L.rep,L.rep_nonzero⟩).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hL | exact hL.symm

theorem blowDown_continuous : Continuous blowDown := continuous_subtype_val.fst

theorem blowDown_closed : IsClosedMap blowDown := by
  letI : CompactSpace Surface := surface_compact
  letI : CompactSpace BlowUp := surfaceHomeomorph.compactSpace
  letI : T2Space (CP 2) := projective_t2 _
  exact blowDown_continuous.isClosedMap

theorem blowDown_bijective :
    Function.Bijective (fun r : {r : BlowUp // blowDown r ≠ center} =>
      (⟨blowDown r.val,r.property⟩ : {P : CP 2 // P ≠ center})) := by
  constructor
  · rintro ⟨⟨⟨P,L⟩,hi⟩,hn⟩ ⟨⟨⟨Q,M⟩,hj⟩,_⟩ he
    have h : P = Q := congrArg Subtype.val he
    subst Q
    have h' : L = M := (incident_unique (P:=P) hn).unique hi hj
    subst M
    rfl
  · rintro ⟨P,hP⟩
    obtain ⟨L,hL,_⟩ := incident_unique hP
    exact ⟨⟨⟨(P,L),hL⟩,hP⟩,rfl⟩

/-- The only non-singleton fiber lies over [0:0:1]. -/
def offCenter : {r : BlowUp // blowDown r ≠ center} ≃ₜ {P : CP 2 // P ≠ center} :=
  (Equiv.ofBijective _ blowDown_bijective).toHomeomorphOfContinuousClosed
    ((blowDown_continuous.comp continuous_subtype_val).subtype_mk _)
    (blowDown_closed.restrictPreimage {P | P ≠ center})

theorem offCenter_apply (r : {r : BlowUp // blowDown r ≠ center}) :
    (offCenter r).val = blowDown r.val := rfl

theorem blowDown_left (u v : ℂ) :
    blowDown (affine (false,false) (pack u v)) =
      mk ℂ ![v,u*v,1] (plane_ne false false u v) := rfl

theorem blowDown_right (u v : ℂ) :
    blowDown (affine (true,false) (pack u v)) =
      mk ℂ ![u*v,v,1] (plane_ne true false u v) := rfl

end Twisted.Incidence
end

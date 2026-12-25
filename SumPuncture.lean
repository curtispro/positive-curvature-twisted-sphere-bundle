import IncidenceBlowDown

/-! The punctured projective plane is covered by the affine charts
[1:u:v] and [u:1:v]. Where v is nonzero these charts meet the
punctured affine plane [r:s:1] about the deleted point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Incidence.SumModel
open Atlas Projectivization Set Topology

abbrev Piece := {P : CP 2 // P ≠ center}

theorem ne_center (f : Fin 3 → ℂ) (h : f 0 ≠ 0 ∨ f 1 ≠ 0) (hf : f ≠ 0) :
    mk ℂ f hf ≠ center := by
  intro he
  obtain ⟨h₀,h₁⟩ := (center_iff _).mp he
  obtain ⟨s,hs⟩ := exists_smul_eq_mk_rep ℂ f hf
  rw [← hs] at h₀ h₁
  rcases h with h|h
  · exact mul_ne_zero s.ne_zero h h₀
  · exact mul_ne_zero s.ne_zero h h₁

theorem pc_ne (a : Bool) (p : X) : blowDown (affine (a,true) p) ≠ center := by
  apply ne_center _ _ (plane_ne a true (z p) (w p))
  cases a <;> simp [plane]

def pc (a : Bool) (p : X) : Piece :=
  ⟨mk ℂ (plane a true (z p) (w p)) (plane_ne _ _ _ _),pc_ne a p⟩

theorem pc_eq {a b : Bool} {p q : X} :
    pc a p = pc b q ↔ affine (a,true) p = affine (b,true) q := by
  have h : pc a p = pc b q ↔
      offCenter ⟨affine (a,true) p,pc_ne a p⟩ =
      offCenter ⟨affine (b,true) q,pc_ne b q⟩ := Iff.rfl
  rw [h,offCenter.injective.eq_iff,Subtype.mk.injEq]

theorem pc_embedding (a : Bool) : IsOpenEmbedding (pc a) := by
  let D := {r : BlowUp | blowDown r ≠ center}
  have he := affine_embedding (a,true)
  have h : IsOpenEmbedding (D.codRestrict (affine (a,true)) (pc_ne a)) :=
    .of_isEmbedding_isOpenMap (he.isEmbedding.codRestrict D (pc_ne a))
      (he.isOpenMap.codRestrict (pc_ne a))
  exact offCenter.isOpenEmbedding.comp h

theorem pc_cover (x : Piece) : ∃ a p, pc a p = x := by
  have h : x.val.rep 0 ≠ 0 ∨ x.val.rep 1 ≠ 0 := by
    by_contra! hh
    exact x.property ((center_iff _).mpr hh)
  rcases h with h|h
  · refine ⟨false,pack (x.val.rep 1 / x.val.rep 0) (x.val.rep 2 / x.val.rep 0),
      Subtype.ext ?_⟩
    refine Eq.trans ?_ (mk_rep x.val)
    symm
    apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨x.val.rep 0,?_⟩
    funext i
    fin_cases i <;> simp [plane,pack_z,pack_w] <;> field_simp
  · refine ⟨true,pack (x.val.rep 0 / x.val.rep 1) (x.val.rep 2 / x.val.rep 1),
      Subtype.ext ?_⟩
    refine Eq.trans ?_ (mk_rep x.val)
    symm
    apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨x.val.rep 1,?_⟩
    funext i
    fin_cases i <;> simp [plane,pack_z,pack_w] <;> field_simp

theorem pt_vec_ne (r s : ℂ) : ![r,s,(1 : ℂ)] ≠ 0 := by
  intro h
  have hv := congrFun h 2
  simp at hv

def pt (r s : ℂ) (h : r ≠ 0 ∨ s ≠ 0) : Piece :=
  ⟨mk ℂ ![r,s,1] (pt_vec_ne r s),ne_center _ h (pt_vec_ne r s)⟩

theorem pt_eq {r s t u : ℂ} {h : r ≠ 0 ∨ s ≠ 0} {k : t ≠ 0 ∨ u ≠ 0} :
    pt r s h = pt t u k ↔ r = t ∧ s = u := by
  constructor
  · intro he
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℂ _ _ (pt_vec_ne r s) (pt_vec_ne t u)).mp
      (congrArg Subtype.val he)
    have h₁ : c = 1 := by simpa using congrFun hc 2
    rw [h₁,one_smul] at hc
    exact ⟨congrFun hc.symm 0,congrFun hc.symm 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem pt_ne (a : Bool) (p : X) (h : w p ≠ 0) :
    line a (z p) 0 / w p ≠ 0 ∨ line a (z p) 1 / w p ≠ 0 := by
  cases a <;> simp [line,h]

theorem pc_pt (a : Bool) (p : X) (h : w p ≠ 0) :
    pc a p = pt (line a (z p) 0 / w p) (line a (z p) 1 / w p) (pt_ne a p h) := by
  apply Subtype.ext
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨w p,?_⟩
  funext i
  cases a <;> fin_cases i <;> simp [line,plane] <;> field_simp

end Twisted.Incidence.SumModel
end

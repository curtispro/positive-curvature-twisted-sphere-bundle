import IncidenceBlowDown

/-! The fiberwise conjugate duality map between the two bundle charts.
    Its denominator is the squared Hermitian length of a normalized
    representative of a projective line. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048
namespace Twisted.Incidence.SumModel
open Atlas
open scoped ContDiff ComplexConjugate

def flip (p : X) : X :=
  pack (z p) (conj (w p) / (1 + (Complex.normSq (z p) : ℂ)))

def unflip (p : X) : X :=
  pack (z p) (conj (w p) * (1 + (Complex.normSq (z p) : ℂ)))

theorem flip_z (p : X) : z (flip p) = z p := pack_z _ _
theorem flip_w (p : X) : w (flip p) = conj (w p) / (1 + (Complex.normSq (z p) : ℂ)) :=
  pack_w _ _
theorem unflip_z (p : X) : z (unflip p) = z p := pack_z _ _
theorem unflip_w (p : X) : w (unflip p) = conj (w p) * (1 + (Complex.normSq (z p) : ℂ)) :=
  pack_w _ _

theorem flip_denom_ne (u : ℂ) : 1 + (Complex.normSq u : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg u)).ne'

private lemma pack_smooth {f : X → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => pack (z p) (f p)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp z_smooth
  · exact Complex.imCLM.contDiff.comp z_smooth
  · exact Complex.reCLM.contDiff.comp hf
  · exact Complex.imCLM.contDiff.comp hf

private lemma denom_smooth :
    ContDiff ℝ ∞ (fun p => 1 + (Complex.normSq (z p) : ℂ)) := by
  simp only [Complex.normSq_eq_conj_mul_self]
  exact contDiff_const.add ((Complex.conjCLE.contDiff.comp z_smooth).mul z_smooth)

theorem flip_smooth : ContDiff ℝ ∞ flip :=
  by
    unfold flip
    simp only [div_eq_mul_inv]
    exact pack_smooth ((Complex.conjCLE.contDiff.comp w_smooth).mul
      (denom_smooth.inv fun p => flip_denom_ne (z p)))

theorem unflip_smooth : ContDiff ℝ ∞ unflip :=
  pack_smooth ((Complex.conjCLE.contDiff.comp w_smooth).mul denom_smooth)

theorem flip_unflip (p : X) : flip (unflip p) = p := by
  rw [flip,unflip_z,unflip_w,map_mul,map_add,map_one,Complex.conj_ofReal,starRingEnd_self_apply,
    mul_div_cancel_right₀ _ (flip_denom_ne _),unpack]

theorem unflip_flip (p : X) : unflip (flip p) = p := by
  rw [unflip,flip_z,flip_w,map_div₀,map_add,map_one,Complex.conj_ofReal,starRingEnd_self_apply,
    div_mul_cancel₀ _ (flip_denom_ne _),unpack]

theorem flip_injective : Function.Injective flip :=
  Function.LeftInverse.injective unflip_flip

theorem flip_changeBase (p : X) (hp : z p ≠ 0) :
    flip (changeBase true p) = changeBase false (flip p) := by
  have hn : conj (z p) ≠ 0 := by simpa using hp
  simp only [flip,changeBase,if_true,Bool.false_eq_true,if_false,pack_z,pack_w,map_div₀]
  congr 1
  rw [div_eq_iff (flip_denom_ne _)]
  rw [Complex.normSq_inv,Complex.ofReal_inv]
  have hd := flip_denom_ne (z p)
  have hs := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hp).ne'
  field_simp
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem flip_compat {a b : Bool} {p q : X} :
    affine (a,true) p = affine (b,true) q ↔ affine (a,false) (flip p) = affine (b,false) (flip q) := by
  by_cases h : a = b
  · subst b
    rw [(affine_injective (a,true)).eq_iff,(affine_injective (a,false)).eq_iff,
      flip_injective.eq_iff]
  have hb : b = !a := by cases a <;> cases b <;> simp_all
  subst b
  by_cases hp : z p = 0
  · constructor
    · intro he
      exact False.elim ((affine_overlap he).1 h hp)
    · intro he
      exact False.elim ((affine_overlap he).1 h ((flip_z p).trans hp))
  rw [affine_base a true p hp,affine_base a false (flip p) (by rwa [flip_z]),
    ← flip_changeBase p hp,(affine_injective _).eq_iff,(affine_injective _).eq_iff,
    flip_injective.eq_iff]

theorem flip_mixed {a b : Bool} {p q : X} :
    affine (a,true) p = affine (b,false) (flip q) ↔
      w p ≠ 0 ∧ affine (a,true) (unflip (changeFiber p)) = affine (b,true) q := by
  rw [flip_compat,flip_unflip]
  constructor
  · intro he
    have hw : w p ≠ 0 := (affine_overlap he).2 (show true ≠ false by decide)
    exact ⟨hw,(affine_fiber a true p hw).symm.trans he⟩
  · rintro ⟨hw,he⟩
    exact (affine_fiber a true p hw).trans he

end Twisted.Incidence.SumModel
end

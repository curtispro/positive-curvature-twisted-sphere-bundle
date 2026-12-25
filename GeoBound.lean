import GeoMatchedBound
import GeoEndJets
import GeoRightJets
import GeoTKExtend

/-!
The differentiated gauge correction stays bounded at both ends of the
open cylinder. A finite amount of ambient regularity suffices. Compactness
of the label space makes the neighborhoods uniform before differentiation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Geo
open Kernel9 Boundary5 Filter Topology
open scoped ContDiff

variable {f : FieldOnCylinder} {δ : ℝ}

private def extension (n : ℕ) (F : FieldOnCylinder) : Prop :=
  ∃ G : ℝ × Atlas.X → ℝ, (∀ x, ContDiffAt ℝ n G (0,x)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, G (t,q.val) = F t q

private def rev (F : FieldOnCylinder) : FieldOnCylinder := fun r => F (Real.pi-r)

namespace extension
variable {n : ℕ}

private theorem uniform (P : ℝ → Label → Prop)
    (h : ∀ q : Label, ∀ᶠ z : ℝ × Label in 𝓝 ((0:ℝ),q), P z.1 z.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, P t q := by
  letI : CompactSpace Label := compact_labels
  have hs : ({(0:ℝ)} : Set ℝ) ×ˢ (Set.univ : Set Label) ⊆
      interior {z : ℝ × Label | P z.1 z.2} := by
    rintro ⟨t,q⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h q)
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hu (Set.mem_singleton 0)))] with t ht
  intro q
  have hx := interior_subset (hsub (show (t,q) ∈ U ×ˢ V from ⟨ht,hv (Set.mem_univ q)⟩))
  exact hx

private theorem lift_cont : Continuous (fun z : ℝ × Label => (z.1,z.2.val)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

private theorem eventually_diff {G : ℝ × Atlas.X → ℝ}
    (h : ∀ x, ContDiffAt ℝ n G (0,x)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, ContDiffAt ℝ n G (t,q.val) := by
  apply uniform
  intro q
  exact (lift_cont.continuousAt (x:=(0,q))).eventually ((h q.val).eventually (by simp))

private theorem radial (hf : extension (n+1) f) : extension n (T f) := by
  obtain ⟨G,hG,eg⟩ := hf
  refine ⟨fun z => fderiv ℝ G z (1,0),
    fun x => ((hG x).fderiv_right (m:=n) (by simp)).clm_apply contDiffAt_const,?_⟩
  obtain ⟨ε,hε,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eg
  filter_upwards [eventually_diff hG, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < ε from hε))] with t ht ht0 htε
  intro q
  have hc := (hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)
  have hd := ((ht q).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc
  have he : (fun u => G (u,q.val)) =ᶠ[𝓝 t] (fun u => f u q) := by
    filter_upwards [Ioo_mem_nhds (show 0 < t from ht0) (show t < ε from htε)] with u hu using
      hs hu q
  exact hd.deriv.symm.trans he.deriv_eq

private theorem angular (hf : extension (n+1) f) : extension n (X f) := by
  obtain ⟨G,hG,eg⟩ := hf
  refine ⟨fun p => fderiv ℝ G p (0,Hopf.generator p.2),
    fun x => ((hG x).fderiv_right (m:=n) (by simp)).clm_apply
      (contDiffAt_const.prodMk ((Hopf.generator_smooth n).comp contDiff_snd).contDiffAt),?_⟩
  filter_upwards [eventually_diff hG,eg] with t ht he
  intro q
  have hc := (hasDerivAt_const (0:ℝ) t).prodMk (Hopf.spin_hasDerivAt q 0)
  have hd := ((ht (Hopf.spin 0 q)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  simpa only [X,Gauge9.K,along,Function.comp_def,he,Hopf.spin_zero] using hd.deriv.symm

private theorem radial_rev (hf : extension (n+1) (rev f)) : extension n (rev (T f)) := by
  obtain ⟨G,hG,eg⟩ := hf.radial
  refine ⟨-G,fun x => (hG x).neg,?_⟩
  filter_upwards [eg] with t ht
  intro q
  change -G (t,q.val) = T f (Real.pi-t) q
  rw [ht]
  exact (congrArg Neg.neg (deriv_comp_const_sub (fun r => f r q) Real.pi t)).trans (neg_neg _)

private theorem angular_rev (hf : extension (n+1) (rev f)) : extension n (rev (X f)) :=
  hf.angular

private theorem bounded (hf : extension 0 f) :
    ∃ C ε : ℝ, 0 < ε ∧ ∀ t, 0 < t → t < ε → ∀ q, |f t q| ≤ C := by
  letI : CompactSpace Label := compact_labels
  obtain ⟨G,hG,eg⟩ := hf
  have hc : Continuous (fun q : Label => G (0,q.val)) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact (hG q.val).continuousAt.comp (f:=fun p : Label => (0,p.val))
      (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q : Label, |G (t,q.val)| < B+1 := by
    apply uniform
    intro q
    have hb : |G (0,q.val)| ≤ B := by simpa using hB q (Set.mem_univ q)
    have he := (hG q.val).continuousAt.comp (f:=fun z : ℝ × Label => (z.1,z.2.val))
      (lift_cont.continuousAt (x:=(0,q)))
    exact he.abs.eventually (Iio_mem_nhds (show |G (0,q.val)| < B+1 by linarith))
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eg.and hv)
  refine ⟨B+1,ε,hε,?_⟩
  intro t ht hu q
  obtain ⟨e,hb⟩ := h (show t ∈ Set.Ioo 0 ε from ⟨ht,hu⟩)
  rw [← e q]
  exact (hb q).le

private theorem bound (hf : RegularField f) (hl : extension 0 f) (hr : extension 0 (rev f)) :
    ∃ C : ℝ, ∀ t, regular t → ∀ q : Label, |f t q| ≤ C := by
  obtain ⟨L,ε,hε,hL⟩ := hl.bounded
  obtain ⟨R,η,hη,hR⟩ := hr.bounded
  refine radial_collars (L:=L) (R:=R) hf (lt_min hε hη) ?_ ?_
  · intro t ht hu
    exact hL t ht.1 (lt_min_iff.mp hu).1
  · intro t ht hu
    simpa only [rev,sub_sub_cancel] using
      hR (Real.pi-t) (sub_pos.mpr ht.2) (lt_min_iff.mp hu).2

end extension

theorem gaugeQ_regular (δ : ℝ) : RegularField (gaugeQ δ) :=
  (matched_regular δ).sub ((((lieTK_regular δ).radial_deriv.alongK.sub
    ((lieKK_regular δ).radial_deriv.radial_deriv.div_const 2)).sub
      (lieTT_regular.alongK.alongK.div_const 2)).div_const 2)

private theorem correction_bound (a b c d A B C D : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a - (b - c/2 - d/2)/2| ≤ A + (B + C/2 + D/2)/2 := by
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hb ?_)) ?_)) (by norm_num)
  · simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
      (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2))
  · simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] using
      (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2))

theorem gaugeQ_open (hδ : 0 < δ) (hd : δ < 1/4) : ∃ C, OpenRadial (gaugeQ δ) C := by
  have hTKL : extension 2 (lieTK δ) := lieTK_left hδ hd
  have hTKR : extension 2 (rev (lieTK δ)) := lieTK_right hδ hd
  have hKKL : extension 2 (lieKK δ) := by
    obtain ⟨G,hG,eG,_⟩ := lieKK_left_jet hδ hd
    exact ⟨G,hG,eG⟩
  have hKKR : extension 2 (rev (lieKK δ)) := by
    obtain ⟨G,hG,eG,_⟩ := lieKK_right_jet hδ hd
    exact ⟨G,hG,eG⟩
  have hTTL : extension 2 lieTT := lieTT_left
  have hTTR : extension 2 (rev lieTT) := lieTT_right
  obtain ⟨A,hA⟩ := matched_bound hδ hd
  obtain ⟨B,hB⟩ := extension.bound (f:=X (T (lieTK δ)))
    (lieTK_regular δ).radial_deriv.alongK hTKL.radial.angular hTKR.radial_rev.angular_rev
  obtain ⟨C,hC⟩ := extension.bound (f:=T (T (lieKK δ)))
    (lieKK_regular δ).radial_deriv.radial_deriv hKKL.radial.radial hKKR.radial_rev.radial_rev
  obtain ⟨D,hD⟩ := extension.bound (f:=X (X lieTT))
    lieTT_regular.alongK.alongK hTTL.angular.angular hTTR.angular_rev.angular_rev
  refine ⟨A + (B + C/2 + D/2)/2,?_,?_,?_⟩
  · intro t ht q
    exact correction_bound _ _ _ _ _ _ _ _ (hA t ht q) (hB t ht q) (hC t ht q) (hD t ht q)
  · intro q t ht
    exact ((regular_continuous (z:=(t,q)) (gaugeQ_regular δ) ht).comp
      (f:=fun s => (s,q)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · intro t ht
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact (regular_continuous (z:=(t,q)) (gaugeQ_regular δ) ht).comp
      (f:=fun x => (t,x)) (continuousAt_const.prodMk continuousAt_id)

end Twisted.Geo
end

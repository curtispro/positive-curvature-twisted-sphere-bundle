import GeoJet
import GeoEndJets
import GeoRightJets
import GeoAverage

/-!
# Endpoint extension of the axial Lie derivative mean
The open part of the mean uses the original integrand, so the final
function differentiates under the circle integral twice on every
regular orbit. At each pole only the inward first jet contributes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Boundary5
open Kernel9 RealMoments MeasureTheory Filter Topology Metric Set
open scoped ContDiff

abbrev Period := Set.uIcc (0:ℝ) (2*Real.pi)

def JointAt (n : ℕ) (F : ℝ × ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s ∈ Period, ContDiffAt ℝ n F (t,s)

def average (F : ℝ × ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0:ℝ)..2*Real.pi, F (t,s)) / (2*Real.pi)

def dt (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := deriv (fun t => F (t,p.2)) p.1

variable {F : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ}

theorem JointAt.nearby (h : JointAt n F t) :
    ∀ᶠ y in 𝓝 t, JointAt n F y := by
  let Z := {p | ContDiffAt ℝ n F p}
  have hsub : ({t} : Set ℝ) ×ˢ Period ⊆ interior Z := by
    rintro ⟨x,s⟩ ⟨(hx : x = t),hs⟩
    subst x
    exact mem_interior_iff_mem_nhds.mpr ((h s hs).eventually (by simp))
  obtain ⟨U,V,hU,_,hx,hv,hz⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hsub
  filter_upwards [hU.mem_nhds (hx (mem_singleton t))] with y hy
  exact fun s hs => interior_subset (hz ⟨hy,hv hs⟩)


theorem JointAt.slice (h : JointAt n F t) :
    IntervalIntegrable (fun s => F (t,s)) volume 0 (2*Real.pi) :=
  ContinuousOn.intervalIntegrable fun s hs => ((h s hs).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem JointAt.bound (h : JointAt n F t) :
    ∃ ε C : ℝ, 0 < ε ∧ ∀ y ∈ ball t ε, ∀ s ∈ Period, ‖F (y,s)‖ ≤ C := by
  obtain ⟨ε,he,hb⟩ := nhds_basis_closedBall.mem_iff.mp h.nearby
  have hc : ContinuousOn F (closedBall t ε ×ˢ Period) :=
    fun _ h' => (hb h'.1 _ h'.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t ε).prod isCompact_uIcc).exists_bound_of_continuousOn hc
  exact ⟨ε,C,he,fun y hy s hs => hC _ ⟨ball_subset_closedBall hy,hs⟩⟩

theorem JointAt.continuous (h : JointAt n F t) : ContinuousAt (average F) t := by
  obtain ⟨ε,C,he,hb⟩ := h.bound
  apply ContinuousAt.div_const (f:=fun y => ∫ s in (0:ℝ)..2*Real.pi, F (y,s))
  apply intervalIntegral.continuousAt_of_dominated_interval
    (F:=fun y s => F (y,s)) (bound:=fun _ => C)
  · filter_upwards [h.nearby] with y hy using
      (intervalIntegrable_iff.mp hy.slice).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds t he] with y hy using
      Eventually.of_forall fun s hs => hb y hy s (uIoc_subset_uIcc hs)
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun s hs =>
      (h s (uIoc_subset_uIcc hs)).continuousAt.comp (f:=fun x => (x,s)) (continuousAt_id.prodMk continuousAt_const)


theorem has_dt {p : ℝ × ℝ} (h : DifferentiableAt ℝ F p) :
    HasDerivAt (fun x => F (x,p.2)) (fderiv ℝ F p (1,0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem JointAt.succ (h : JointAt (n+1) F t) : JointAt n (dt F) t := by
  intro s hs
  have hh := h s hs
  apply ((hh.fderiv_right (m:=n) (by simp)).clm_apply
    (contDiffAt_const (c:=((1,0):ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [hh.eventually (by simp)] with p hp using
    (has_dt (hp.differentiableAt (by simp))).deriv

theorem JointAt.derivative (h : JointAt (n+1) F t) :
    HasDerivAt (average F) (average (dt F) t) t := by
  obtain ⟨ε,C,he,hb⟩ := h.succ.bound
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp h.nearby
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=0) (b:=2*Real.pi)
    (F:=fun y s => F (y,s)) (F':=fun y s => dt F (y,s))
    (bound:=fun _ => C) (lt_min he hd) ?_ h.slice
    (intervalIntegrable_iff.mp h.succ.slice).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2.div_const _
  · filter_upwards [h.nearby] with y hy using
      (intervalIntegrable_iff.mp hy.slice).aestronglyMeasurable
  · exact Eventually.of_forall fun s hs y hy =>
      hb y (ball_subset_ball (min_le_left _ _) hy) s (uIoc_subset_uIcc hs)
  · refine Eventually.of_forall fun s hs y hy => ?_
    have hh := hδ (ball_subset_ball (min_le_right _ _) hy) s (uIoc_subset_uIcc hs)
    exact (has_dt (hh.differentiableAt (by simp))).differentiableAt.hasDerivAt


theorem JointAt.smooth (h : JointAt n F t) : ContDiffAt ℝ n (average F) t := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨{y | JointAt 0 F y},h.nearby,
      fun _ (hy : JointAt 0 F _) => hy.continuous.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (average (dt F) y),
      ⟨{y | JointAt (n+1) F y},h.nearby,
        fun _ (hy : JointAt (n+1) F _) => hy.derivative.hasFDerivAt⟩,
        contDiffAt_const.smulRight (ih h.succ)⟩

theorem JointAt.second (h : JointAt 2 F t) :
    deriv (deriv (average F)) t = average (dt (dt F)) t := by
  have he : deriv (average F) =ᶠ[𝓝 t] average (dt F) := by
    filter_upwards [h.nearby] with u hu using hu.derivative.deriv
  rw [he.deriv_eq,h.succ.derivative.deriv]

def restrict (F : FieldOnCylinder) (q : Label) (p : ℝ × ℝ) := F p.1 (Hopf.spin p.2 q)
def spinMean (F : FieldOnCylinder) (q : Label) := average (restrict F q)

theorem spin_smooth (q : Label) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1,Hopf.rotate p.2 q.val)) :=
  contDiff_fst.prodMk ((Hopf.rotate_smooth 2).comp (f:=fun p : ℝ × ℝ => (p.2,q.val))
    (contDiff_snd.prodMk contDiff_const))

variable {H : FieldOnCylinder}

theorem regular_joint (h : RegularField H) (q : Label) (ht : regular t) :
    JointAt 2 (restrict H q) t := by
  obtain ⟨G,hG,he⟩ := h
  intro s _
  apply ((contDiffAt_infty.mp (hG (t,Hopf.rotate s q.val) ht) 2).comp
    (f:=fun p : ℝ × ℝ => (p.1,Hopf.rotate p.2 q.val))
    (t,s) (spin_smooth q).contDiffAt).congr_of_eventuallyEq
  have h' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,s), regular p.1 :=
    continuousAt_fst.eventually (show ∀ᶠ r in 𝓝 t, regular r from Ioo_mem_nhds ht.1 ht.2)
  filter_upwards [h'] with p hp using (he p.1 (Hopf.spin p.2 q) hp).symm


def spinValue (a : Label → ℝ) (q : Label) :=
  (∫ s in (0:ℝ)..2*Real.pi, a (Hopf.spin s q))/(2*Real.pi)

theorem Jet.extension {a b : Label → ℝ} (h : Jet H a b) (q : Label) :
    ∃ D : ℝ → ℝ, ContDiffAt ℝ 2 D 0 ∧
      (D =ᶠ[𝓝[>] 0] spinMean H q) ∧ D 0 = spinValue a q ∧
      HasDerivAt D (spinValue b q) 0 := by
  obtain ⟨G,hG,he,hj⟩ := h
  let S : ℝ × ℝ → ℝ := fun p => G (p.1,Hopf.rotate p.2 q.val)
  have hs : JointAt 2 S 0 := by
    intro s _
    exact (hG (Hopf.rotate s q.val)).comp (f:=fun p : ℝ × ℝ => (p.1,Hopf.rotate p.2 q.val))
      (0,s) (spin_smooth q).contDiffAt
  refine ⟨average S,hs.smooth,?_,?_,?_⟩
  · filter_upwards [he] with t ht
    have eq (s : ℝ) : S (t,s) = restrict H q (t,s) := ht (Hopf.spin s q)
    simp only [spinMean,average,eq]
  · have eq (s : ℝ) : S (0,s) = a (Hopf.spin s q) := (hj (Hopf.spin s q)).1
    simp only [spinValue,average,eq]
  · have eq (s : ℝ) : dt S (0,s) = b (Hopf.spin s q) := (hj (Hopf.spin s q)).2
    have ha : average (dt S) 0 = spinValue b q := by simp only [spinValue,average,eq]
    rw [← ha]
    exact hs.derivative

theorem right_base (q : Label) :
    spinValue (fun p => base End8.plus (P0 p)) q = rawEndpoint End8.plus (P0 q) := by
  have he (s : ℝ) : P0 (Hopf.spin s q) = Hopf.spin s (P0 q) := by
    rw [P0,P0,← Hopf.spin_add,add_comm,Hopf.spin_add]
  simp only [spinValue,he]
  rfl


/-- Both endpoint jets are evaluated in inward coordinates. The extension
past the right endpoint uses the reflected variable, giving the minus sign
in the last derivative. -/
theorem boundary_with_mean (hi : RegularField H)
    (hl : Jet H (base End8.minus) rawSlopeLeft)
    (hr : Jet (fun t q => H (Real.pi-t) q)
      (fun q => base End8.plus (P0 q)) rawSlopeRight) (q : Label) :
    ∃ D : ℝ → ℝ, (∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t) ∧
      (∀ t, regular t → D t = spinMean H q t) ∧
      (∀ t, regular t → deriv (deriv D) t =
        (∫ s in (0:ℝ)..2*Real.pi, Geo.T (Geo.T H) t (Hopf.spin s q)) / (2*Real.pi)) ∧
      D 0 = rawEndpoint End8.minus q ∧ D Real.pi = rawEndpoint End8.plus (P0 q) ∧
      deriv D 0 = rawMeanSlope q .minus ∧ deriv D Real.pi = rawMeanSlope q .plus := by
  obtain ⟨L,hL,eL,zL,dL⟩ := hl.extension q
  obtain ⟨R,hR,eR,zR,dR⟩ := hr.extension q
  let D := fun t => if t ≤ 0 then L t else if t < Real.pi then spinMean H q t else R (Real.pi-t)
  let r := fun t => Real.pi-t
  have hr0 : r Real.pi = 0 := sub_self _
  have dr : HasDerivAt r (-1) Real.pi := (hasDerivAt_id' _).const_sub _
  have leq : D =ᶠ[𝓝 0] L := by
    obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eL
    filter_upwards [Iio_mem_nhds Real.pi_pos,Iio_mem_nhds (show 0 < u from hu)] with t hπ ht
    by_cases h : t ≤ 0
    · exact if_pos h
    · simp only [D,if_neg h,if_pos (show t < Real.pi from hπ)]
      exact (show L t = spinMean H q t from he ⟨not_le.mp h,ht⟩).symm
  have req : D =ᶠ[𝓝 Real.pi] R ∘ r := by
    obtain ⟨u,hu,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eR
    have hu' : 0 < u := hu
    filter_upwards [Ioi_mem_nhds Real.pi_pos,Ioi_mem_nhds
      (show Real.pi-u < Real.pi by linarith)] with t ht ht'
    simp only [D,if_neg (not_le.mpr (show 0 < t from ht))]
    by_cases h : t < Real.pi
    · rw [if_pos h]
      have eq : R (Real.pi-t) = spinMean (fun t q => H (Real.pi-t) q) q (Real.pi-t) :=
        he ⟨sub_pos.mpr h,by linarith [show Real.pi-u < t from ht']⟩
      simpa only [Function.comp_apply,r,spinMean,average,restrict,sub_sub_cancel] using eq.symm
    · exact if_neg h
  have mid (t : ℝ) (ht : regular t) : D =ᶠ[𝓝 t] spinMean H q := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    simp only [D,if_neg (not_le.mpr hu.1),if_pos hu.2]

  refine ⟨D,?_,fun t ht => (mid t ht).self_of_nhds,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with hz | hz
    · subst t; exact hL.congr_of_eventuallyEq leq
    rcases ht.2.eq_or_lt with hp | hp
    · subst t
      have hR' : ContDiffAt ℝ 2 R (r Real.pi) := by rw [hr0]; exact hR
      exact (hR'.comp (f:=r) Real.pi (by unfold r; fun_prop)).congr_of_eventuallyEq req
    exact (regular_joint hi q ⟨hz,hp⟩).smooth.congr_of_eventuallyEq (mid t ⟨hz,hp⟩)
  · intro t ht
    rw [(mid t ht).deriv.deriv_eq]
    exact (regular_joint hi q ht).second
  · exact leq.self_of_nhds.trans zL
  · rw [req.self_of_nhds,Function.comp_apply,hr0,zR,right_base]
  · exact leq.deriv_eq.trans dL.deriv
  · rw [req.deriv_eq,(dR.comp_of_eq Real.pi dr hr0.symm).deriv,mul_neg_one]
    change -((∫ s in (0:ℝ)..2*Real.pi, rawSlopeRight (Hopf.spin s q))/(2*Real.pi)) = _
    rw [rawMeanSlope,neg_div]

theorem lieKK_boundary {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (q : Label) :
    ∃ D : ℝ → ℝ, (∀ t ∈ Set.Icc 0 Real.pi, ContDiffAt ℝ 2 D t) ∧
      (∀ t, regular t → deriv (deriv D) t =
        (∫ s in (0:ℝ)..2*Real.pi, Geo.T (Geo.T (Geo.lieKK δ)) t (Hopf.spin s q)) / (2*Real.pi)) ∧
      D 0 = rawEndpoint End8.minus q ∧ D Real.pi = rawEndpoint End8.plus (P0 q) ∧
      deriv D 0 = rawMeanSlope q .minus ∧ deriv D Real.pi = rawMeanSlope q .plus :=
  by
    obtain ⟨D,hD,_,hT,he⟩ :=
      boundary_with_mean (Geo.lieKK_regular δ) (lieKK_left_jet hδ hd) (lieKK_right_jet hδ hd) q
    exact ⟨D,hD,hT,he⟩

end Twisted.Boundary5
end

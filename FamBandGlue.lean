import FamBandDescent
import FamBudgetPlan

/-!
# The finite gluing before normal-angle changes

The two commuting factors are the contact deformation and a spin
translation. Both parameters may vary smoothly with the radius.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Schedule.Spin
open Glide Resonant Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {n : ℕ} {u ρ C : ℝ} {p : Choice}

theorem smooth_shift {a : ℝ} (ha : 0 < a) (P : ℝ)
    {z : ℝ → Label → Label} {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (h : ∀ k : ℕ, ContDiffOn ℝ k (onSphere fun t q => (z t q).val)
      LabelExtension.regularLabels) (k : ℕ) :
    ContDiffOn ℝ k (onSphere fun t q => (flow a P (s t) (z t q)).val)
      LabelExtension.regularLabels := by
  let f := onSphere fun t q => (z t q).val
  let g := fun q : ℝ × Atlas.X => (s q.1,P,f q)
  have hg : ContDiffOn ℝ k g LabelExtension.regularLabels :=
    ((contDiff_infty.mp hs k).comp contDiff_fst).contDiffOn.prodMk
      (contDiffOn_const.prodMk (h k))
  refine ((flow_smooth ha k).comp_contDiffOn hg).congr ?_
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  have h1 := onSphere_eq (fun t q => (flow a P (s t) (z t q)).val) t q
  have h2 := onSphere_eq (fun t q => (z t q).val) t q
  exact h1.trans ((ambient_val a (s t) P (z t q)).symm.trans
    (congrArg (ambient a (s t) P) h2.symm))

namespace Plan
variable (x : Plan n u ρ C p)

theorem G_smooth {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (k : ℕ) :
    ContDiffOn ℝ k (onSphere fun t q => (x.G (r t) q).val)
      LabelExtension.regularLabels := by
  let h := initialSetup n x.hu x.hρ x.hs x.h
  let c := h.chart
  have ha := sq_pos_of_pos x.hu
  exact smooth_descent (P := amplitude n) ha c rfl rfl rfl
    (c.contact_generator p (frequency_pos n) (c.flow p (frequency_pos n))) hr k

theorem G_add (s t : ℝ) (q : Label) : x.G (s+t) q = x.G s (x.G t q) := by
  let c := (initialSetup n x.hu x.hρ x.hs x.h).chart
  exact c.descend_add (c.contact_generator p (frequency_pos n)
    (c.flow p (frequency_pos n))) s t q

theorem G_start (q : Label) : x.G 0 q = q :=
  ((initialSetup n x.hu x.hρ x.hs x.h).isotopy p).start _

theorem G_spin (s t : ℝ) (q : Label) :
    x.G s (flow (u^2) (amplitude n) t q) = flow (u^2) (amplitude n) t (x.G s q) :=
  ((initialSetup n x.hu x.hρ x.hs x.h).isotopy p).commutes s t q

def shift (r s : ℝ) (q : Label) : Label := flow (u^2) (amplitude n) s (x.G r q)

theorem shift_add (r s r' s' : ℝ) (q : Label) :
    x.shift r s (x.shift r' s' q) = x.shift (r+r') (s+s') q := by
  rw [shift,shift,shift,x.G_spin,← x.G_add,← flow_add (sq_pos_of_pos x.hu)]

theorem shift_start (q : Label) : x.shift 0 0 q = q := by rw [shift,x.G_start,start]

def change (r s : ℝ) : Label ≃ Label where
  toFun := x.shift r s
  invFun := x.shift (-r) (-s)
  left_inv := fun q => by rw [x.shift_add,neg_add_cancel,neg_add_cancel,x.shift_start]
  right_inv := fun q => by rw [x.shift_add,add_neg_cancel,add_neg_cancel,x.shift_start]

theorem change_smooth {r s : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s) :
    SmoothForward (fun t => x.change (r t) (s t)) ∧
    SmoothInverse (fun t => x.change (r t) (s t)) :=
  ⟨smooth_shift (sq_pos_of_pos x.hu) (amplitude n) hs (x.G_smooth hr),
   smooth_shift (sq_pos_of_pos x.hu) (amplitude n) hs.neg (x.G_smooth hr.neg)⟩

def glue (t : ℝ) : Label ≃ Label :=
  x.change (Real.smoothTransition (t-1) / x.L)
    (Real.smoothTransition (t-1) * (Real.pi/4))

theorem glue_smooth : SmoothForward x.glue ∧ SmoothInverse x.glue := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t-1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact x.change_smooth (h.div_const _) (h.mul contDiff_const)

theorem glue_left {t : ℝ} (ht : t ≤ 1) (q : Label) : x.glue t q = q := by
  rw [glue,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht),zero_div,zero_mul]
  exact x.shift_start _

theorem glue_right {t : ℝ} (ht : 2 ≤ t) (q : Label) :
    x.glue t q = flow (u^2) (amplitude n) (Real.pi/4) (x.G (1/x.L) q) := by
  rw [glue,Real.smoothTransition.one_of_one_le (show 1 ≤ t-1 by linarith),one_mul]
  rfl

def angularCylinder : Cylinder :=
  cylinder (sq_pos_of_pos x.hu) (amplitude n) x.glue_smooth.1 x.glue_smooth.2

theorem angularFlow : x.angularCylinder.φ = flow (u^2) (amplitude n) := rfl

theorem angularLevel : x.angularCylinder.clairaut = roundClairaut := rfl

end Plan
end Twisted.Schedule.Spin
end

import FamReturnRound
import FamReturnTilt
import FamGlide

/-! Apply the smooth inverse to the time-changed spin flow of Section 7.
    All zero-parameter identifications hold for the specific Section 8 data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Twisted.Glide
open Return7 End8 Filter Topology
open scoped ContDiff

variable {a : ℝ}

def returnFamily (ha : 0 < a) : Family where
  flow z := ambient a z.1 z.2.1 z.2.2
  period z := tauExt a z.1 z.2
  defect z := deltaExt a z.1 z.2
  smoothFlow := flow_smooth ha
  smoothPeriod := tau_smooth a
  smoothDefect := delta_smooth ha

theorem return_slice (ha : 0 < a) (p : ℝ) :
    (returnFamily ha).Slice p (flow a p) (τ a p) (δ a p) :=
  ⟨fun t q => ambient_val a t p q,fun _ => rfl,fun _ => rfl⟩

theorem round_slice (ha : 0 < a) :
    (returnFamily ha).Slice 0 Hopf.spin roundTime noDefect := by
  constructor
  · intro t q
    exact (ambient_val a t 0 q).trans (congrArg Subtype.val (round_flow a t q))
  · intro q
    exact round_time a Real.pi q.val
  · intro q
    change deltaExt a 0 q.val = 0
    simp [deltaExt,bend,elapsed,drift]

theorem left_round (ha : 0 < a) {α : E → ℝ} (hα : ∀ q : Label, α (0,q.val) = 0)
    (q : Label) : (returnFamily ha).leftExt α (0,q.val) = Kernel9.U minus q := by
  have h := (round_slice ha).mExt_eq roundReturn (R := id) (P := id)
    (fun _ => contDiff_id) (fun _ => rfl) continuous_id (fun _ _ => rfl) q
  rw [round_minus] at h
  simpa only [Family.leftExt,hα,Real.cos_zero,Real.sin_zero,neg_zero,one_mul,zero_mul,add_zero]
    using h

theorem right_round (ha : 0 < a) {β : E → ℝ} {P : E → Atlas.X}
    (hβ : ∀ q : Label, β (0,q.val) = 0) (hP : ∀ q : Label, P (0,q.val) = q.val)
    (q : Label) : (returnFamily ha).rightExt β P (0,q.val) = Kernel9.U plus q := by
  have h := (round_slice ha).pExt_eq roundReturn (R := id) (P := id)
    (fun _ => contDiff_id) (fun _ => rfl) continuous_id (fun _ _ => rfl) q
  rw [round_plus] at h
  simpa only [Family.rightExt,hP,hβ,Real.cos_zero,Real.sin_zero,neg_zero,one_mul,zero_mul,add_zero]
    using h

variable {p d : ℝ} {α β : Label → ℝ} {P : Label → Label}

theorem left_smooth_label (ha : 0 < a) (h : Return (flow a p) (τ a p) (δ a p) d)
    (hα : ∀ t q, α (flow a p t q) = α q) (hs : Kernel9.SmoothLabel α) :
    Kernel9.SmoothLabel (h.leftSolution hα).u := by
  obtain ⟨r,hr,he⟩ := hs
  let G : E → ℝ := fun z => r z.2
  have hg (n : ℕ) : ContDiff ℝ n G := (hr n).comp contDiff_snd
  exact ⟨fun x => (returnFamily ha).leftExt G (p,x),
    fun n => ((returnFamily ha).leftExt_smooth (hg n)).comp
      (f := fun x : Atlas.X => (p,x)) (contDiff_const.prodMk contDiff_id),
    (return_slice ha p).leftExt_eq h hα (α := G) he⟩

theorem right_smooth_label (ha : 0 < a) (h : Return (flow a p) (τ a p) (δ a p) d)
    (hβ : ∀ t q, β (flow a p t q) = β q) (hs : Kernel9.SmoothLabel β)
    (hP : ∀ t q, P (flow a p t q) = flow a p t (P q))
    (hsP : ∃ R : Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n R) ∧
      ∀ q : Label, R q.val = (P q).val) : Kernel9.SmoothLabel (h.rightSolution hβ P hP).u := by
  obtain ⟨r,hr,he⟩ := hs
  obtain ⟨s,ht,hv⟩ := hsP
  let G : E → ℝ := fun z => r z.2
  let H : E → Atlas.X := fun z => s z.2
  have hg (n : ℕ) : ContDiff ℝ n G := (hr n).comp contDiff_snd
  have hh (n : ℕ) : ContDiff ℝ n H := (ht n).comp contDiff_snd
  exact ⟨fun x => (returnFamily ha).rightExt G H (p,x),
    fun n => ((returnFamily ha).rightExt_smooth (hg n) (hh n)).comp
      (f := fun x : Atlas.X => (p,x)) (contDiff_const.prodMk contDiff_id),
    (return_slice ha p).rightExt_eq h hβ (β := G) (P := H) he hP hv⟩

end Twisted.Glide

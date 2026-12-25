import FamPassKoszulAngular
import FamEndFrameMoving

/-! The actual first tensor has the radial pencil form throughout the
inward strip. All components involving either normal axis vanish. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide End8 Filter Topology Schedule Spin
open scoped ContDiff
variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {j : Bool} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip j c x)
local notation "T" => (E e n j c)
local notation "D" => (radiusH e n j c)
local notation "A₀" => (entryH e n j c)

theorem entryH_zero_left (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (i k : I4) (hi : i = 0 ∨ i = 1) : (entryH e n j c) i k x = 0 := by
  simp [entryH,angularH,argH_zero _ i hi]

theorem entryH_zero_right (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (i k : I4) (hk : k = 0 ∨ k = 1) : (entryH e n j c) i k x = 0 := by
  simp [entryH,angularH,argH_zero _ k hk]

theorem entryH_symm (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (hw : Atlas.w x ≠ 0) (i k : I4) : (entryH e n j c) i k x = (entryH e n j c) k i x := by
  have ht (j : Bool) (y : Label) : Pole.TraceFreeSymm (Pass.pole (branchH j) y) := by
    cases j
    · exact tensorMinus_trace y
    · exact tensorPlus_trace y
  rw [entryH,entryH,pole_eq e n j c hw]
  simp only [angularH_eq]
  exact (ht j _).1 _ _ _

theorem horiz_eq (n : ℕ) (j : Bool) (c : Chart) (x : X)
    (hw : Atlas.w x ≠ 0) (i k : I4) :
    (radiusH e n j c) x * (entryH e n j c) i k x = Radial.horiz (radiusH e n j c) ((entryH e n j c) 2 2) ((entryH e n j c) 2 3) ((entryH e n j c) 3 3) i k x := by
  by_cases hi : i = 0 ∨ i = 1
  · rw [entryH_zero_left e n j c x i k hi,mul_zero]
    rcases hi with rfl|rfl <;> fin_cases k <;> rfl
  by_cases hk : k = 0 ∨ k = 1
  · rw [entryH_zero_right e n j c x i k hk,mul_zero]
    rcases hk with rfl|rfl <;> fin_cases i <;> rfl
  have h₂ : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
  have h₃ : k = 2 ∨ k = 3 := by fin_cases k <;> simp_all
  rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl <;> try rfl
  rw [entryH_symm e n j c x hw 3 2]
  rfl

include h hx in
theorem first_reads_at (hj : j = c.2) (hs : D x ≤ First9.width) (i k : I4) :
    eval (e.first n) c x (T i x) (T k x) = Radial.horiz D (A₀ 2 2) (A₀ 2 3) (A₀ 3 3) i k x := by
  subst j
  rw [radiusH_eq e n c hx.1] at hs
  rw [entryH_eval e h hx hs,horiz_eq e n c.2 c x hx.1]

include h hx in
theorem first_reads (hj : j = c.2) (hs : D x < First9.width) :
    Reads (e.first n) c T (Radial.horiz D (A₀ 2 2) (A₀ 2 3) (A₀ 3 3)) x := by
  filter_upwards [strip_near j c hx,(radiusH_scalar e h hx).diff.continuousAt.eventually
    (gt_mem_nhds hs)] with y hy hy'
  exact first_reads_at e h hy hj hy'.le

include h hx in
theorem radial_polar (hj : j = c.2) (hs : D x < First9.width)
    {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    Radial.Polar (e.background n ε r) (e.first n) c T (Z e n j c) x
      (fun y => Background.fSquared (D y)) (fun y => Metric10.coeff ε r (D y))
      D (A₀ 2 2) (A₀ 2 3) (A₀ 3 3) := by
  have ht := pole_regular e n j c hx.1
  exact ⟨e.background_metric n he hr,e.variation n,E_reads e h hx he hr,
    first_reads e h hx hj hs,radial_law e h hx he hr (E_local e h hx)
      (Eventually.of_forall (Z_normal e n j c)),(Metric10.fs_pos ht).ne',
      (Metric10.coeff_pos ε r ht).ne'⟩

end Twisted.EndFrame
end


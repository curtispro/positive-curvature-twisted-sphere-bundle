import FamPassKoszulRead
import FamPassKoszulWeight

/-! The actual radial row and the fixed coefficient, uniformly for
all the chosen schedules, all positive flattening widths, both poles
and every sufficiently small physical depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Hopf Hopf.AngularCharts Glide End8 Filter Topology Schedule Spin
open TiltBound (depth)
open scoped ContDiff

variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {j : Bool} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip j c x)
local notation "T" => (E e n j c)
local notation "D" => (radiusH e n j c)
local notation "A₀" => (entryH e n j c)
variable {ε r : ℝ}

theorem select_chart (n : ℕ) (j : Bool) {t : ℝ} (ht : regular t) (q : Label)
    (hs : depth j t < 1) :
    ∃ c : Chart, ∃ x : X, SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x ∧
      strip j c x ∧ j = c.2 ∧ radiusH e n j c x = depth j t := by
  have ha := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hv := (ha.fixedMap_rep (q:=q) ht (overlap_refl _ _)).2
  let c := (((e.chart n).chart t q).1,j)
  let x := parameter c (t,(e.A n t q).val)
  have hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x :=
    parameter_rep (q:=e.A n t q) ht hv
  have hw := ha.nonzero (q:=q) ht hp
  have he := (ha.recover (q:=q) ht hw hp).1
  exact ⟨c,x,hp,⟨hw,by rw [he];exact hs⟩,rfl,congrArg Prod.fst (pole_read e n j c ht q hp)⟩

def RadialBounds (C R ε r z : ℝ) (g k : Atlas.Tensor) (c : Chart) (V : Fields) (x : X) :=
  let b := Metric10.coeff ε r z
  let w := FamCollar.weight ε r z
  let f := Radial.radial g k c V x
  |deriv (f 2 2) 0 / b| ≤ C*(z^3*w) ∧
    |deriv (f 2 3) 0 / Real.sqrt b| ≤ C*(z^3*w) ∧
    |deriv (f 3 2) 0 / Real.sqrt b| ≤ C*(z^3*w) ∧
    deriv (f 3 3) 0 = 0 ∧
    |deriv (deriv (f 3 3)) 0 / 2| ≤ R

include h hx in
theorem radial_bounds {A M : ℝ} (hA : 0 ≤ A)
    (he : TiltBound.Valid ε) (hr : 0 < r) (hj : j = c.2) (hs : D x < First9.width)
    (hb : 1/2 ≤ Metric10.coeff ε r (D x))
    (hd : |deriv (Metric10.coeff ε r) (D x) / Metric10.coeff ε r (D x)| ≤
      A*((D x)^3*FamCollar.weight ε r (D x))) (hM : ∀ i k, |A₀ i k x| ≤ M) :
    RadialBounds (Radial.rowConstant A M) (M^2) ε r (D x)
      (e.background n ε r) (e.first n) c T x := by
  have ht : regular (D x) := pole_regular e n j c hx.1
  have hu : D x ≤ 1 := by linarith [First9.width_spec.2.1]
  have hw := he.2 r (D x) hr ht.1
  have hw₀ : 0 ≤ FamCollar.weight ε r (D x) := hw.weight_nonneg
  have hz : D x ^ 3 * FamCollar.weight ε r (D x) ≤ 2 :=
    (mul_le_of_le_one_left hw₀ (pow_le_one₀ ht.1.le hu)).trans hw.bounded
  have hu' := Radial.axial_bounds hA ht.1.le hu (mul_nonneg (pow_nonneg ht.1.le 3) hw₀)
    hz hb hd (hM 2 2) (hM 2 3) (hM 3 3)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (radial_polar e h hx hj hs he.1 hr).derivatives
  rw [radial_derivative e h hx he.1 hr] at h₁ h₂ h₃
  dsimp only [RadialBounds]
  rw [h₁,h₂,h₃,h₅]
  exact ⟨hu'.1,hu'.2.1,hu'.2.1,h₄,hu'.2.2⟩

theorem uniform_radial :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
      (e : Y.Active) {n : ℕ}, Ready Y n → ∀ {ε r : ℝ}, TiltBound.Valid ε → 0 < r →
      ∀ {j : Bool} {c : Chart} {x : X}, strip j c x → j = c.2 →
      radiusH e n j c x < First9.width →
      RadialBounds C R ε r (radiusH e n j c x) (e.background n ε r) (e.first n) c (E e n j c) x := by
  obtain ⟨A,hA,h⟩ := Radial.log_bound
  obtain ⟨M,hM,h'⟩ := entryH_bound
  refine ⟨Radial.rowConstant A M,M^2,by unfold Radial.rowConstant;positivity,sq_nonneg _,?_⟩
  intro u ρ K F Y e n hn ε r he hr j c x hx hj hs
  have ht : regular (radiusH e n j c x) := pole_regular e n j c hx.1
  obtain ⟨hb,hd⟩ := h ε he r hr _ ht.1 (by linarith [First9.width_spec.2.1])
  exact radial_bounds e hn hx hA he hr hj hs hb hd (h' e n j c x hx.1)

end Twisted.EndFrame
end


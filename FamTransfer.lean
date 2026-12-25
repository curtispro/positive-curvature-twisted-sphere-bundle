import FamCylinder
import GeoConclusion

/-! The end-window estimate for the moving flow. First keep the actual
Section 5 source fixed. The only two convergence conditions left for
a variable source are radial boundedness and convergence at interior times. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Glide
open Filter Topology Hopf AngularCharts
def order (n : ℕ) := 2 * (n + 3) - 1
def amplitude (n : ℕ) := size (order n)

theorem order_eq (n : ℕ) : order n = 2*n+5 := by unfold order; omega
theorem large (n : ℕ) : (5:ℝ) ≤ order n := by
  exact_mod_cast (show 5 ≤ order n by rw [order_eq]; omega)

theorem decays : Tendsto amplitude atTop (𝓝 0) := by
  have hh : Tendsto order atTop atTop := tendsto_atTop_mono
    (f:=id) (fun n => by change n ≤ order n; rw [order_eq]; omega) tendsto_id
  have hd : Tendsto (fun n => (order n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
  have he := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hd
  simpa only [Real.sqrt_zero] using he.sqrt

theorem high_modes (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Return7.Return (flow a (amplitude n)) (τ a (amplitude n)) (δ a (amplitude n)) (order n) ∧
    ∀ q : Label, Return7.multiplier (order n) (δ a (amplitude n) q) = 1 ↔
      a ≤ roundClairaut q ^ 2 :=
  ⟨returns ha (large n),resonance ha (by rw [order_eq];omega)⟩

theorem moving {a C : ℝ} (ha : 0 < a) {D : ℕ → Data}
    (hb : ∀ n, (D n).b.φ = flow a (amplitude n))
    (hm : ∀ n, (D n).b.clairaut = roundClairaut)
    (hr : ∀ᶠ n in atTop, OpenRadial (D n).Q C)
    (hs : ∀ t, regular t → ∀ q : Label, Tendsto (fun z : ℕ × Label => (D z.1).Q t z.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (Geo.base.Q t q))) :
    RoundLimit atTop D Geo.base C := by
  refine ⟨hr,hs,?_,?_⟩
  · intro t _ q
    simp_rw [hb]
    exact limit ha decays t q
  · intro q
    simp_rw [hm]
    have hc : Continuous roundClairaut := (smooth_m 0).continuous.comp continuous_subtype_val
    exact (hc.tendsto q).comp tendsto_snd

open First9

def frozen (a : ℝ) (ha : 0 < a) (n : ℕ) : Data :=
  { Geo.base with b := cylinder ha (amplitude n) Relabel.smoothForward Relabel.smoothInverse }

theorem frozen_limit {a C : ℝ} (ha : 0 < a) (hr : OpenRadial Geo.base.Q C) :
    RoundLimit atTop (frozen a ha) Geo.base C := by
  exact moving ha (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => hr)
    (fun t ht q => ((hr.transverse t ht).tendsto q).comp tendsto_snd)

def movingMean (a : ℝ) (n : ℕ) (i : Side) (q : Label) :=
  (∫ s in (0:ℝ)..(2*Real.pi), moment i (Geo.geometricQ width)
    (flow a (amplitude n) s q)) / (2*Real.pi)

theorem uniform_mean {a : ℝ} (ha : 0 < a) (i : Side) :
    TendstoUniformly (fun n => movingMean a n i) (Geo.geometricMean width i) atTop := by
  obtain ⟨_,h⟩ := Geo.base_bound
  unfold movingMean Geo.geometricMean
  simp only [Geo.geometricQ_eq]
  exact (frozen_limit ha h).uniformAverage h i

theorem moving_moments :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ a : ℝ, 0 < a →
      ∀ᶠ n in atTop, ∀ q, (|roundClairaut q| ≤ 2*r ∨ 1-2*r ≤ |roundClairaut q|) →
        ∀ i, 1/2 < movingMean a n i q := by
  obtain ⟨_,h⟩ := Geo.base_bound
  obtain ⟨r,hr,hs,hm⟩ := Geo.radius
  refine ⟨r,hr,hs,fun a ha => ?_⟩
  simp only [movingMean,Geo.geometricQ_eq]
  exact (frozen_limit ha h).transfer hm

/-- Pick the cutoff strictly inside the protected set. Only the two small
windows at zero and the two extremal levels are used. Every other label is
on the resonant plateau of the odd high weight. -/
theorem compatible :
    ∃ r a : ℝ, 0 < r ∧ r < 1/4 ∧ 0 < a ∧ a < (r/2)^2 ∧
    ∀ᶠ n in atTop,
      Return7.Return (flow a (amplitude n)) (τ a (amplitude n)) (δ a (amplitude n)) (order n) ∧
      (∀ q, (|roundClairaut q| ≤ 2*r ∨ 1-2*r ≤ |roundClairaut q|) →
        ∀ i, 1/2 < movingMean a n i q) ∧
      (∀ q, r/2 ≤ |roundClairaut q| →
        Return7.multiplier (order n) (δ a (amplitude n) q) = 1 ∧
        τ a (amplitude n) q = Real.pi * (1 + 1/(order n:ℝ))) := by
  obtain ⟨r,hr,hs,hm⟩ := moving_moments
  let a := (r/2)^2/2
  have ha : 0 < a := by unfold a; positivity
  have he : a < (r/2)^2 := half_lt_self (by positivity)
  refine ⟨r,a,hr,hs,ha,he,?_⟩
  filter_upwards [hm a ha] with n hn
  refine ⟨(high_modes n ha).1,hn,fun q hq => ?_⟩
  have hh : a ≤ roundClairaut q ^ 2 :=
    he.le.trans (by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ r/2) hq 2)
  exact ⟨((high_modes n ha).2 q).mpr hh,plateau_time ha
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 5) (large n)) q hh⟩

end Twisted.Glide
end

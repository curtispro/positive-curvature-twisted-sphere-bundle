import FamBand
import FamBudget
import FamReturn

/-!
# Both pole prescriptions on the resonant bands

The profiles chosen here are simultaneous for all Clairaut levels and
turning longitudes. The westward signal is the quarter turn of the
time-reversed eastward signal.
-/
noncomputable section
set_option autoImplicit false
namespace Twisted.Resonant
open Schedule BandRealization Set
open scoped ContDiff

variable {n : ℕ} {m u δ : ℝ} {p : Choice}

def coefficient (p : Choice) : Side → Bool → ℂ
  | .minus, true => 1
  | .minus, false => 0
  | .plus, true => -1
  | .plus, false => Complex.I * p.f.k

def target (p : Choice) (δ : ℝ) (i : Side) (e : Bool) (m : ℝ) : ℂ :=
  coefficient p i e * (cutoff δ m : ℂ)

def signal (n : ℕ) (f : Side → Bool → ℝ → ℂ) (i : Side) (m ζ t : ℝ) : ℂ :=
  wave ζ * mode n 1 m (f i true) t + wave (-ζ) * mode n (-1) m (f i false) t

theorem wave_eq (x : ℝ) : wave x = Real.cos x + Complex.I * Real.sin x :=
  Level8.phase_formula x

def prescribed (p : Choice) (δ : ℝ) (i : Side) (m ζ : ℝ) : ℂ :=
  wave ζ * target p δ i true m + wave (-ζ) * target p δ i false m

/-- The two real components transform together under reversal. -/
theorem east_components (p : Choice) (δ : ℝ) (i : Side) (hm : 0 < m) (ζ : ℝ) :
    (prescribed p δ i m ζ).re = componentX (p.angular δ m ζ) i ∧
    (prescribed p δ i m ζ).im = componentY (p.angular δ m ζ) i := by
  cases i <;>
    simp [prescribed, target, coefficient, wave_eq, Complex.cos_ofReal_re, Complex.sin_ofReal_re, componentX, componentY,
      Choice.angular, Choice.orient, abs_of_pos hm,hm.not_gt]
  all_goals constructor <;> ring

theorem west_components (p : Choice) (δ : ℝ) (i : Side) (hm : 0 < m) (ζ : ℝ) :
    (-Complex.I * prescribed p δ i m ζ).re =
        componentX (p.angular δ (-m) (ζ-Real.pi/2)) i ∧
    (-Complex.I * prescribed p δ i m ζ).im =
        componentY (p.angular δ (-m) (ζ-Real.pi/2)) i := by
  have h := east_components p δ i hm ζ
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    Complex.mul_im, h.1,h.2]
  cases i <;> simp [componentX,componentY,Choice.angular, Choice.orient, abs_of_pos hm,
    hm,hm.not_gt,Schedule.reverse,Real.cos_sub,Real.sin_sub]
  ring

/-- These fields include the time-domain mean on the entire resonant
annulus. The existence proof uses the Abel inversion for each sign. -/
structure Profiles (n : ℕ) (p : Choice) (δ u : ℝ) where
  f : Side → Bool → ℝ → ℂ
  smooth : ∀ i e, ContDiff ℝ ∞ (f i e)
  compact : ∀ i e, HasCompactSupport (f i e)
  support : ∀ i e, tsupport (f i e) ⊆ Ioo (u/2) (1-δ/4)
  average : ∀ i m ζ, u ≤ m → m ≤ 1 →
    Mean n (signal n f i m ζ) (prescribed p δ i m ζ)

theorem profiles_exist (hn : 1 ≤ n) (p : Choice) (hu : 0 < u) (hud : u ≤ δ/2)
    (hd : δ < 1/2) : Nonempty (Profiles n p δ u) := by
  have hd₀ : 0 < δ := by linarith
  let b := 1-δ/4
  let d := 1-δ/2
  let a := u/2
  have ha : 0 < a := by unfold a; linarith
  have hau : a < u := by unfold a; linarith
  have hud' : u < d := by unfold d; linarith
  have hdb : d < b := by unfold b d; linarith
  have hb : b < 1 := by unfold b; linarith
  have hc (i : Side) (e : Bool) : ContDiffOn ℝ ∞ (target p δ i e) (Icc a b) := by
    unfold target
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (cutoff_smooth δ))).contDiffOn
  have hz (i : Side) (e : Bool) : EqOn (target p δ i e) 0 (Icc d b) := by
    intro m hm
    simp [target,cutoff_right hd₀ hm.1]
  choose f hf using fun i => Longitude.both_signs ha hau hud' hdb hb hn (hc i) (hz i)
  refine ⟨f,fun i e => (hf i e).1,fun i e => (hf i e).2.1,
    fun i e => (hf i e).2.2.1,?_⟩
  intro i m ζ hl hr
  have hm := hu.trans_le hl
  have one (e : Bool) :
      Mean n (mode n (if e then 1 else -1) m (f i e)) (target p δ i e m) := by
    rcases hf i e with ⟨hc',_,hs,he⟩
    rcases le_total m b with he₁|he₁
    · rw [← he m ⟨hl,he₁⟩]
      exact Mean.of_mode hn hm he₁ hb hc'.continuous hs _
    · have hzero : target p δ i e m = 0 := by
        simp [target,cutoff_right hd₀ (hdb.le.trans he₁)]
      rw [hzero]
      rcases hr.eq_or_lt with rfl|hlt
      · have hmode : mode n (if e then 1 else -1) 1 (f i e) = fun _ => 0 := by
          funext t
          have hz' : f i e 1 = 0 := by
            by_contra hh
            exact hb.not_ge (hs (subset_tsupport _ hh)).2.le
          simp [mode,passageValue,latitude,hz']
        rw [hmode]; exact ⟨continuous_const,fun _ => rfl, by simp⟩
      · exact Mean.of_miss hm hlt he₁ hs n _
  exact ((one true).mul (wave ζ)).add ((one false).mul (wave (-ζ)))

namespace Profiles

variable (P : Profiles n p δ u)

def inward (i : Side) (A : Angular) (g : ℝ → ℂ) (t : ℝ) : ℝ :=
  rotated A i (g t).re (g t).im

theorem east (hn : 1 ≤ n) (hu : 0 < u) (i : Side) (ζ s : ℝ)
    (hl : u ≤ m) (hr : m ≤ 1) :
    PoleData i (p.angular δ m ζ) (inward i (p.angular δ m ζ)
      (fun t => signal n P.f i m ζ (s+t))) :=
  ((P.average i m ζ hl hr).shift s).poles hn _ _
    (east_components p δ i (hu.trans_le hl) ζ).1 (east_components p δ i (hu.trans_le hl) ζ).2

theorem west (hn : 1 ≤ n) (hu : 0 < u) (i : Side) (ζ s : ℝ)
    (hl : u ≤ m) (hr : m ≤ 1) :
    PoleData i (p.angular δ (-m) (ζ-Real.pi/2)) (inward i (p.angular δ (-m) (ζ-Real.pi/2))
      (fun t => -Complex.I * signal n P.f i m ζ (s-t))) :=
  ((P.average i m ζ hl hr).reverse s).poles hn _ _
    (west_components p δ i (hu.trans_le hl) ζ).1 (west_components p δ i (hu.trans_le hl) ζ).2


/-- The longitude part appears with opposite signs. The common complex
factor contains the normal direction in the longitude frame and the
fixed rotation used to project onto the inward derivative. -/
def offBand (i : Side) (y θ : ℝ → ℝ) (c : ℝ → ℂ) (t : ℝ) : ℝ :=
  (c t * (wave (θ t) * P.f i true (y t) + wave (-θ t) * P.f i false (y t))).re

theorem off_band (hn : 1 ≤ n) (hu : 0 < u) (hud : u ≤ δ/2) (hm : |m| < u)
    (i : Side) (ζ : ℝ) (y θ : ℝ → ℝ) (c : ℝ → ℂ) {τ e : ℝ}
    (he : |e| < 2*Real.pi / ((2*n-1:ℕ):ℝ))
    (hy : Function.Periodic y τ) (hc : Function.Periodic c τ)
    (hθ : ∀ t, θ (t+τ) = θ t + ((2*n-1:ℕ):ℝ) * (Real.pi + e/2)) :
    PoleData i (p.angular δ m ζ) (P.offBand i y θ c) := by
  let l := 2*n-1
  have hl : 0 < l := by unfold l; omega
  have ho : Odd l := by exact ⟨n-1,by unfold l; omega⟩
  have hz : (p.angular δ m ζ).size = 0 := by
    rw [Choice.angular_size,cutoff_left (by linarith) (hm.le.trans hud)]
    norm_num
  let ρ := Return7.multiplier l e
  have hρ : ρ ≠ 1 := sub_ne_zero.mp (Return7.high_ne hl he)
  have hr : ρ = wave (l*(Real.pi+e/2)) := (Return7.phase_odd l ho e).symm
  have hu' : ‖ρ‖ = 1 := hr.symm ▸ Return7.phase_norm (l*(Real.pi+e/2))
  have hcj (x : ℝ) : wave (-x) = star (wave x) := by
    apply Complex.ext <;> simp [wave_eq]
  let U := fun t => c t * (wave (θ t) * P.f i true (y t))
  let V := fun t => c t * (wave (-θ t) * P.f i false (y t))
  refine PoleData.nonresonant (τ := τ) (U := U) (V := V) hz hρ hu' ?_ ?_ ?_
  · intro t
    have hw : wave (θ (t+τ)) = wave (θ t) * ρ := by
      rw [hθ,hr]; exact Level8.phase_add _ _
    simp only [U,hy t,hc t,hw]
    ring
  · intro t
    have hw : wave (-θ (t+τ)) = wave (-θ t) * star ρ := by
      rw [hcj,hcj,hr,hθ]
      have h : wave (θ t + l*(Real.pi+e/2)) = wave (θ t) * wave (l*(Real.pi+e/2)) :=
        Level8.phase_add _ _
      rw [h,star_mul,mul_comm]
    simp only [V,hy t,hc t,hw]
    ring
  · intro t
    rw [offBand,mul_add,Complex.add_re]
end Profiles
end Twisted.Resonant
end


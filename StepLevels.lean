import Section6

/-! Fourier reconstruction on the three exceptional levels of the spin flow. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Level8
open Interpolation

inductive Orbit where
  | meridian
  | north
  | south
  deriving DecidableEq

def level : Orbit → ℝ
  | .meridian => 0
  | .north => 1
  | .south => -1

def c : Orbit → ℝ
  | .meridian => Real.sqrt 2/2
  | .north => 1
  | .south => 0

def s : Orbit → ℝ
  | .meridian => Real.sqrt 2/2
  | .north => 0
  | .south => 1

structure Euler (o : Orbit) (q : Label) (φ x : ℝ) : Prop where
  re : q.val 0 = c o * Real.cos (φ+x)
  im : q.val 3 = c o * Real.sin (φ+x)
  j : q.val 2 = s o * Real.cos (φ-x)
  i : q.val 1 = -s o * Real.sin (φ-x)

theorem Euler.spin {o : Orbit} {q : Label} {φ x : ℝ} (h : Euler o q φ x) (t : ℝ) :
    Euler o (Hopf.spin t q) φ (x+t) := by
  have hs : φ-(x+t) = φ-x-t := by ring
  constructor <;> simp only [Hopf.spin, Hopf.rotate, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Hopf.gen0, Hopf.gen1, Hopf.gen2, Hopf.gen3, h.re,h.im,h.j,h.i,
    hs, ← add_assoc φ x, Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add] <;> ring

theorem polar (u v r : ℝ) (hr : 0 ≤ r) (he : u^2 + v^2 = r^2) :
    ∃ θ : ℝ, u = r*Real.cos θ ∧ v = r*Real.sin θ := by
  let z : ℂ := ⟨u,v⟩
  have hz : ‖z‖ = r := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (u*u+v*v) = r
    rw [← sq, ← sq, he, Real.sqrt_sq hr]
  by_cases h : z = 0
  · have hu : u = 0 := congrArg Complex.re h
    have hv : v = 0 := congrArg Complex.im h
    have hr' : r = 0 := by rw [← hz,h,norm_zero]
    exact ⟨0,by simp [hu,hr'],by simp [hv,hr']⟩
  refine ⟨z.arg,?_,?_⟩
  · rw [Complex.cos_arg h,← hz,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  · rw [Complex.sin_arg,← hz,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)]

theorem euler_of_level {q : Label} {o : Orbit} (hq : roundClairaut q = level o) :
    ∃ φ x, Euler o q φ x := by
  have hu := q.property
  simp [Fin.sum_univ_succ] at hu
  change (q.val 0)^2 + ((q.val 1)^2 + ((q.val 2)^2 + (q.val 3)^2)) = 1 at hu
  unfold roundClairaut at hq
  have ha : q.val 0 ^ 2 + q.val 3 ^ 2 = c o ^ 2 := by
    cases o <;> simp only [c,level] at * <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : q.val 2 ^ 2 + (-q.val 1)^2 = s o ^ 2 := by
    cases o <;> simp only [s,level] at * <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨a,ha₁,ha₂⟩ := polar _ _ _ (by cases o <;> simp [c]; positivity) ha
  obtain ⟨b,hb₁,hb₂⟩ := polar _ _ _ (by cases o <;> simp [s]; positivity) hb
  refine ⟨(a+b)/2,(a-b)/2,?_⟩
  have hp : (a+b)/2+(a-b)/2 = a := by ring
  have hm : (a+b)/2-(a-b)/2 = b := by ring
  constructor <;> simp only [hm,hp] <;> linarith

theorem euler_of_special {q : Label} (hq : special q) :
    ∃ o φ x, Euler o q φ x := by
  rcases hq with h|h|h
  · exact ⟨.meridian,euler_of_level h⟩
  · exact ⟨.north,euler_of_level h⟩
  · exact ⟨.south,euler_of_level h⟩

def freq (j : Fin 8) : ℝ := 7 - 2*(j.val:ℝ)

def series (o : Orbit) (φ x : ℝ) (ℓ : ℕ) (w : Fin 10 → ℚ) :=
  match o with
  | .meridian => (∑ j : Fin 8, (w ⟨j.val,by omega⟩:ℝ) *
      Real.cos (ℓ*φ + freq j*x)) / Real.sqrt 2
  | .north => (w 8:ℝ) * Real.cos (ℓ*φ + ℓ*x)
  | .south => (w 9:ℝ) * Real.cos (ℓ*φ - ℓ*x)

def Y₂ (o : Orbit) (φ x : ℝ) :=
  Real.sqrt 2 * series o φ x 3 (normalized 3 coeff3) +
    series o φ x 1 (normalized 1 coeff1)

def θ : Orbit → ℝ → ℝ → ℝ
  | .meridian, φ, x => 3*φ+x
  | .north, φ, x => φ+x
  | .south, φ, x => x-φ

theorem table (o : Orbit) (φ x : ℝ) : Y₂ o φ x = Real.cos (θ o φ x) := by
  have he₃ : normalized 3 coeff3 = fun i => (target3 i : ℚ) := funext three
  have he₁ : normalized 1 coeff1 = fun i => (target1 i : ℚ) := funext one
  unfold Y₂
  rw [he₃,he₁]
  cases o
  · simp only [series,θ]
    rw [Fin.sum_univ_eight,Fin.sum_univ_eight]
    norm_num [target3,target1,freq]
    field_simp
  · norm_num [series,θ,target3,target1]
  · norm_num [series,θ,target3,target1]
    rw [show φ - x = -(x-φ) from by ring,Real.cos_neg]

theorem Y₂_flow (o : Orbit) (φ x t : ℝ) :
    Y₂ o φ (x+t) = Real.cos (t+θ o φ x) := by
  rw [table]
  congr 1
  cases o <;> simp only [θ] <;> ring

def Y₁ (o : Orbit) (φ x : ℝ) :=
  (-Y₂ o φ (x + Real.pi/4 + Real.pi/2) - Y₂ o φ (x + Real.pi/4)) / Real.sqrt 2

theorem Y₁_flow (o : Orbit) (φ x t : ℝ) :
    Y₁ o φ (x+t) = Real.sin (t + θ o φ x) := by
  have hh : Real.sqrt 2 ≠ 0 := by positivity
  unfold Y₁
  rw [Y₂_flow o φ (x+t+Real.pi/4) (Real.pi/2),table o φ (x+t+Real.pi/4)]
  have he : θ o φ (x+t+Real.pi/4) = (t+θ o φ x) + Real.pi/4 := by
    cases o <;> simp only [θ] <;> ring
  rw [he, Real.cos_add (Real.pi/2),Real.cos_pi_div_two,Real.sin_pi_div_two,
    Real.sin_add (t+θ o φ x),Real.cos_add (t+θ o φ x),Real.cos_pi_div_four,Real.sin_pi_div_four]
  field_simp
  ring

end Twisted.Level8
end

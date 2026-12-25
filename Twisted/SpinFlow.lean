import Twisted.FixedReference

/-!
# Right k-rotation of the spin sphere

Write the quaternion coordinates in the order (1,i,j,k). Right multiplication
by exp(tk) rotates two orthogonal pairs. Its restriction to the unit sphere
is a smooth flow, preserves the round Clairaut function and has period 2π.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Hopf

def generator (x : Atlas.X) : Atlas.X := ![-x 3, x 2, -x 1, x 0]

def rotate (t : ℝ) (x : Atlas.X) : Atlas.X :=
  Real.cos t • x + Real.sin t • generator x

@[simp] theorem gen0 (x : Atlas.X) : generator x 0 = -x 3 := rfl
@[simp] theorem gen1 (x : Atlas.X) : generator x 1 = x 2 := rfl
@[simp] theorem gen2 (x : Atlas.X) : generator x 2 = -x 1 := rfl
@[simp] theorem gen3 (x : Atlas.X) : generator x 3 = x 0 := rfl

theorem rotate_pair (t x y : ℝ) :
    (Real.cos t*x - Real.sin t*y)^2 + (Real.cos t*y + Real.sin t*x)^2 = x^2+y^2 := by
  calc
    _ = (Real.sin t ^ 2 + Real.cos t ^ 2) * (x^2+y^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem rotate_outer (t : ℝ) (x : Atlas.X) :
    (rotate t x 0)^2 + (rotate t x 3)^2 = x 0 ^ 2 + x 3 ^ 2 := by
  simpa [rotate, generator, sub_eq_add_neg] using rotate_pair t (x 0) (x 3)

theorem rotate_inner (t : ℝ) (x : Atlas.X) :
    (rotate t x 2)^2 + (rotate t x 1)^2 = x 2 ^ 2 + x 1 ^ 2 := by
  simpa [rotate, generator, sub_eq_add_neg] using rotate_pair t (x 2) (x 1)

theorem rotate_sq (t : ℝ) (x : Atlas.X) :
    (∑ i : Fin 4, (rotate t x i)^2) = ∑ i : Fin 4, x i ^ 2 := by
  simp only [Fin.sum_univ_succ]
  change (rotate t x 0)^2 + ((rotate t x 1)^2 + ((rotate t x 2)^2 +
      ((rotate t x 3)^2 + 0))) =
    x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + 0)))
  linarith only [rotate_inner t x,rotate_outer t x]

def spin (t : ℝ) (q : Label) : Label :=
  ⟨rotate t q.val, (rotate_sq t q.val).trans q.property⟩

theorem spin_zero (q : Label) : spin 0 q = q := by
  apply Subtype.ext
  simp [spin,rotate]

theorem spin_add (s t : ℝ) (q : Label) : spin (s+t) q = spin s (spin t q) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [spin, rotate, Real.sin_add, Real.cos_add] <;> ring

theorem spin_period (q : Label) : Function.Periodic (fun t => spin t q) (2*Real.pi) := by
  have he : spin (2*Real.pi) q = q := by
    apply Subtype.ext
    simp [spin,rotate]
  intro t
  exact (spin_add t _ q).trans (congrArg (spin t) he)

theorem spin_half (q : Label) : (spin Real.pi q).val = -q.val := by
  simp [spin,rotate]

theorem spin_conserved (t : ℝ) (q : Label) :
    roundClairaut (spin t q) = roundClairaut q := by
  dsimp only [roundClairaut,spin]
  linarith only [rotate_inner t q.val,rotate_outer t q.val]

theorem generator_smooth (n : ℕ) : ContDiff ℝ n generator := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [generator] <;> fun_prop

theorem rotate_smooth (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × Atlas.X => rotate p.1 p.2) :=
  (contDiff_fst.cos.smul contDiff_snd).add
    (contDiff_fst.sin.smul ((generator_smooth n).comp contDiff_snd))

theorem spin_continuous : Continuous (fun p : ℝ × Label => spin p.1 p.2) := by
  have h := (rotate_smooth 0).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun p : ℝ × Label => (p.1,p.2.val))
  exact h.subtype_mk _

theorem spin_hasDerivAt (q : Label) (t : ℝ) :
    HasDerivAt (fun s => (spin s q).val) (generator (spin t q).val) t := by
  have hd := ((Real.hasDerivAt_cos t).smul_const q.val).add
    ((Real.hasDerivAt_sin t).smul_const (generator q.val))
  apply hd.congr_deriv
  funext i
  fin_cases i <;> simp [spin,rotate] <;> ring

end Twisted.Hopf
end

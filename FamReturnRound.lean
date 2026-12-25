import FamReturnSmooth

/-! At parameter zero the inverse is exactly the normalized real round
    primitive of Section 5, including signs and factors of two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Twisted.Return7
open End8 MeasureTheory Hopf

def roundTime (_ : Label) : ℝ := Real.pi
def noDefect (_ : Label) : ℝ := 0

theorem roundReturn : Return spin roundTime noDefect 5 := by
  refine ⟨spin_zero,spin_add,spin_continuous,fun _ _ => rfl,fun _ _ => rfl,
    fun q => ?_,le_rfl,fun q => ?_⟩
  · simp only [noDefect,abs_zero]; positivity
  · simp [noDefect,roundTime,L_pi]

theorem round_integrable {Y : Type} [NormedAddCommGroup Y]
    {G : Label → Y} (hG : Continuous G) (q : Label) :
    IntervalIntegrable (fun t => G (spin t q)) volume (0:ℝ) Real.pi :=
  (hG.comp (spin_continuous.comp (Continuous.prodMk_left q))).intervalIntegrable 0 Real.pi

theorem round_primitive {G : Label → ℂ} (hG : Continuous G) (ℓ : ℕ) :
    (fun q => (primitive spin roundTime (fun r => multiplier ℓ (noDefect r)) G q).re) =
      Kernel9.primitive (fun q => (G q).re) := by
  funext q
  have he : (∫ t in (0:ℝ)..Real.pi, (G (spin t q)).re) =
      (∫ t in (0:ℝ)..Real.pi, G (spin t q)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (round_integrable hG q)
  rw [Kernel9.primitive,he,primitive]
  norm_num [roundTime,noDefect,multiplier,Level8.phase,Complex.div_re,Complex.normSq_apply]
  ring

theorem round_U {G : Label → ℂ} (hG : Continuous G) (ℓ : ℕ) :
    (fun q => (U spin roundTime (fun r => multiplier ℓ (noDefect r)) G q).re) =
      Kernel9.U (fun q => (G q).re) := by
  have hc : Continuous (primitive spin roundTime (fun r => multiplier ℓ (noDefect r)) G) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun q t => G (spin t q))
      (hG.comp (spin_continuous.comp (f := fun r : Label × ℝ => (r.2,r.1))
        (continuous_snd.prodMk continuous_fst))) 0 Real.pi).div_const (multiplier ℓ 0 - 1)
  unfold U Kernel9.U
  rw [round_primitive hc, round_primitive hG]

theorem primitive_linear {f g : Label → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) : Kernel9.primitive (fun q => a * f q + b * g q) =
      fun q => a * Kernel9.primitive f q + b * Kernel9.primitive g q := by
  funext q
  unfold Kernel9.primitive
  rw [intervalIntegral.integral_add ((round_integrable hf q).const_mul a)
    ((round_integrable hg q).const_mul b),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem U_linear {f g : Label → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) : Kernel9.U (fun q => a * f q + b * g q) =
      fun q => a * Kernel9.U f q + b * Kernel9.U g q := by
  unfold Kernel9.U
  rw [primitive_linear hf hg,primitive_linear (Kernel9.primitive_continuous hf)
    (Kernel9.primitive_continuous hg)]

theorem round_minus (P : Label → Label) (hp : Continuous P)
    (he : ∀ u q, L u (P q) = P (L u q)) :
    (roundReturn.minusAt P hp he).u = Kernel9.U (fun q => minus (P q)) := by
  have h3 : Continuous (fun q => F 3 (P q)) := (F_continuous 3).comp hp
  have h1 : Continuous (fun q => F 1 (P q)) := (F_continuous 1).comp hp
  have hsum : (fun q => minus (P q)) =
      (fun q => 1 * (F 3 (P q)).re + 1 * (F 1 (P q)).re) := by funext; simp [minus]
  conv_rhs => rw [hsum]
  rw [U_linear (f := fun q => (F 3 (P q)).re) (g := fun q => (F 1 (P q)).re) (Complex.continuous_re.comp h3) (Complex.continuous_re.comp h1),
    ← round_U h3 3,← round_U h1 1]
  rfl

theorem round_plus (P : Label → Label) (hp : Continuous P)
    (he : ∀ u q, L u (P q) = P (L u q)) :
    (roundReturn.plusAt P hp he).u = Kernel9.U (fun q => plus (P q)) := by
  let Q := fun q => spin (Real.pi/2) (P q)
  have hq : Continuous Q :=
    spin_continuous.comp (f := fun r => (Real.pi/2,P r)) (continuous_const.prodMk hp)
  have eq : ∀ u q, L u (Q q) = Q (L u q) := fun u q => by unfold Q; rw [L_spin,he]
  have hsum : (fun q => plus (P q)) =
      (fun q => 1 / Real.sqrt 2 * minus (Q q) + -1 / Real.sqrt 2 * minus (P q)) := by
    funext; unfold plus Q; ring
  conv_rhs => rw [hsum]
  rw [U_linear (f := fun q => minus (Q q)) (g := fun q => minus (P q)) (minus_continuous.comp hq) (minus_continuous.comp hp),
      ← round_minus Q hq eq,← round_minus P hp he]
  rfl

end Twisted.Return7

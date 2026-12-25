import Twisted.Construction

/-! From a tangential tensor on the open cylinder to the two radial moments.
The endpoint data are those of an extension of the pullback. No endpoint chart
is used for differentiating the original tensor. -/
noncomputable section
set_option autoImplicit false

namespace Twisted.BandRealization
open MeasureTheory Filter
open scoped Topology

structure Tangential (d : Data) where
  B : FieldOnCylinder
  xx : ∀ t q, regular t → d.b.pull d.kBand d.b.X d.b.X t q = B t q
  tt : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.T t q = 0
  tx : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.X t q = 0
  diff : ∀ q, Differentiable ℝ (fun t => B t q)
  diff' : ∀ q, Differentiable ℝ (deriv (fun t => B t q))
  continuous₂ : ∀ q, Continuous (deriv (deriv (fun t => B t q)))

theorem radial_moments {F : ℝ → ℝ} (h : Differentiable ℝ F)
    (h' : Differentiable ℝ (deriv F)) (hc : Continuous (deriv (deriv F))) (i : Side) :
    (∫ t in (0 : ℝ)..Real.pi, weight i t * (-(deriv (deriv F) t) / 2)) =
      endMoment Real.pi (F 0) (F Real.pi) (deriv F 0) (-deriv F Real.pi) i := by
  let G := fun t => (weightSlope i * F t - weight i t * deriv F t) / 2
  have hG (t : ℝ) : HasDerivAt G (weight i t * (-(deriv (deriv F) t) / 2)) t := by
    have he := (((h t).hasDerivAt.const_mul (weightSlope i)).fun_sub
      ((weight_deriv i t).fun_mul (h' t).hasDerivAt)).div_const 2
    exact he.congr_deriv (by ring)
  have hf := (radial_weight_continuous i).mul (hc.neg.div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hf.intervalIntegrable (μ := volume) 0 Real.pi)]
  cases i <;> simp [G, weightSlope, weight, endMoment, Real.pi_ne_zero] <;> ring

namespace Tangential
variable {d : Data} (e : Tangential d)

def radial (q : Label) : ℝ → ℝ := fun t => e.B t q

theorem lin_eq (q : Label) {t : ℝ} (ht : regular t) :
    d.band t q = -(deriv (deriv (e.radial q)) t) / 2 := by
  have hi : ∀ᶠ r in 𝓝 t, regular r := Ioo_mem_nhds ht.1 ht.2
  have hxx : (fun r => d.b.pull d.kBand d.b.X d.b.X r q) =ᶠ[𝓝 t] e.radial q :=
    hi.mono (fun r hr => e.xx r q hr)
  have htx : (fun r => along d.b.φ (d.b.pull d.kBand d.b.T d.b.X r) q) =ᶠ[𝓝 t]
      fun _ => (0 : ℝ) := by
    filter_upwards [hi] with r hr
    simp [along, fun p => e.tx r p hr]
  have htt : d.b.pull d.kBand d.b.T d.b.T t = fun _ => 0 :=
    funext (fun p => e.tt t p ht)
  unfold Data.band Cylinder.lin
  change deriv _ t - deriv (deriv (fun r => d.b.pull d.kBand d.b.X d.b.X r q)) t / 2 -
    along d.b.φ (along d.b.φ (d.b.pull d.kBand d.b.T d.b.T t)) q / 2 = _
  rw [htx.deriv_eq, hxx.deriv.deriv_eq, htt]
  simp [along, neg_div]

theorem weighted_eq (i : Side) (q : Label) :
    ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (0 : ℝ) Real.pi →
      weight i t * d.band t q =
      weight i t * (-(deriv (deriv (e.radial q)) t) / 2) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht h
  rw [Set.uIoc_of_le Real.pi_pos.le] at h
  rw [e.lin_eq q ⟨h.1, lt_of_le_of_ne h.2 ht⟩]

include e in
theorem integrable (i : Side) (q : Label) :
    IntervalIntegrable (fun t => weight i t * d.band t q) volume 0 Real.pi := by
  have hf := (radial_weight_continuous i).mul ((e.continuous₂ q).neg.div_const 2)
  exact (hf.intervalIntegrable (μ := volume) 0 Real.pi).congr_ae
    (Filter.EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr (e.weighted_eq i q)))

theorem moment_eq (i : Side) (q : Label) :
    moment i d.band q = endMoment Real.pi (e.B 0 q) (e.B Real.pi q)
      (deriv (e.radial q) 0) (-deriv (e.radial q) Real.pi) i := by
  unfold moment
  rw [intervalIntegral.integral_congr_ae (e.weighted_eq i q)]
  exact radial_moments (e.diff q) (e.diff' q) (e.continuous₂ q) i

def jet : Side → Label → ℝ
  | .minus, q => deriv (e.radial q) 0
  | .plus, q => -deriv (e.radial q) Real.pi

def jump (q : Label) : ℝ := (e.B Real.pi q - e.B 0 q) / Real.pi

theorem continuous_moment (h : Continuous e.jump) (hj : ∀ i, Continuous (e.jet i)) (i : Side) :
    Continuous (moment i d.band) := by
  simp_rw [funext (e.moment_eq i)]
  cases i with
  | minus => exact ((hj .minus).sub h).div_const 2
  | plus => exact ((hj .plus).add h).div_const 2

end Tangential

def prediction (a : Angular) : Side → ℝ
  | .minus => Band.leftValue a.frame a.x a.y a.ε
  | .plus => a.rightG

theorem error_eq {d : Data} (e : Tangential d) {a : Label → Angular}
    (h : ∀ q, e.jump q = (a q).Δ) (i : Side) (q : Label) :
    bandError d a i q = d.scale / 2 * (e.jet i q - prediction (a q) i) := by
  unfold bandError
  rw [e.moment_eq]
  cases i <;> simp only [endMoment, Angular.value, Tangential.jet, prediction,
    ← h q, Tangential.jump] <;> ring

/-- Subtract the predicted jet before applying this test. On resonant levels a
single complete block suffices. Off resonance the two conjugate modes both
satisfy the same real recurrence, with c the cosine of the return angle. -/
def ReturnLaw (f : ℝ → ℝ) : Prop :=
  (∃ N : ℕ, 0 < N ∧ (∫ t in (0 : ℝ)..2 * blockTime N, f t) = 0) ∨
  (∃ τ c : ℝ, c ≠ 1 ∧ ∀ t, f (t + τ) + f (t - τ) = 2 * c * f t)

theorem ReturnLaw.const_mul {f : ℝ → ℝ} (h : ReturnLaw f) (k : ℝ) :
    ReturnLaw (fun t => k * f t) := by
  rcases h with ⟨N,hN,hz⟩ | ⟨τ,c,hc,hr⟩
  · left
    exact ⟨N, hN, by rw [intervalIntegral.integral_const_mul, hz, mul_zero]⟩
  · right
    refine ⟨τ, c, hc, fun t => ?_⟩
    dsimp
    rw [← mul_add, hr]
    ring

theorem shift_bound {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ t, ‖g t‖ ≤ M) (τ T : ℝ) :
    |∫ t in (0 : ℝ)..T, g (t + τ) - g t| ≤ 2 * M * |τ| := by
  have hi (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  have hs : Continuous (fun t => g (t + τ)) := hg.comp (continuous_id.add continuous_const)
  have hd : (∫ t in (0 : ℝ)..T, g (t + τ) - g t) =
      (∫ t in T..T + τ, g t) - (∫ t in (0 : ℝ)..τ, g t) := by
    rw [intervalIntegral.integral_sub (hs.intervalIntegrable _ _) (hi 0 T),
      intervalIntegral.integral_comp_add_right g τ, zero_add]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T+τ)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ (T+τ))]
  have hb (x : ℝ) : |∫ t in x..x+τ, g t| ≤ M * |τ| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := g)
        (a := x) (b := x+τ) (fun t _ => hM t))
  have hz := hb 0
  rw [zero_add] at hz
  rw [hd]
  exact (abs_sub _ _).trans (by linarith only [hb T, hz])

/-- No uniform lower bound on the nonresonance divisor is needed. -/
theorem smallPrefixes_of_returns {b : Cylinder} {v : Label → ℝ} (hv : Continuous v)
    (hr : ∀ q, ReturnLaw (fun t => v (b.φ t q))) : smallPrefixes b v := by
  intro q ε hε
  rcases hr q with ⟨N,hN,hz⟩ | ⟨τ,c,hc,hr⟩
  · refine ⟨N,hN,?_⟩
    unfold orbitPrefix
    rw [hz, abs_zero]
    exact mul_pos hε (by exact_mod_cast hN)
  let G := fun p => (v p - v (b.φ (-τ) p)) / (2 * (c - 1))
  have hG : Continuous G :=
    (hv.sub (hv.comp (b.continuousFlow.comp (Continuous.prodMk_right (-τ))))).div_const _
  letI : CompactSpace Label := compact_labels
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  let g := fun t => G (b.φ t q)
  have he : (fun t => v (b.φ t q)) = fun t => g (t + τ) - g t := by
    funext t
    simp only [g, G, ← b.flow, neg_add_eq_sub, add_sub_cancel_right]
    have hh := hr t
    dsimp at hh
    field_simp [sub_ne_zero.mpr hc]
    linarith only [hh]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M * |τ| / ε)
  refine ⟨n+1, Nat.succ_pos n, ?_⟩
  unfold orbitPrefix
  rw [he]
  refine lt_of_le_of_lt (shift_bound (b.continuous_orbit_value hG q)
    (fun t => hM (b.φ t q) (Set.mem_univ _)) τ _) ?_
  push_cast
  linarith only [(div_lt_iff₀ hε).mp hn, hε]

/-- A sufficient criterion for the prefix field of InputBounds from the tensor
pullback and independent tests on its two inward derivatives. -/
theorem prefixes {d : Data} (e : Tangential d) {a : Label → Angular}
    (h : ∀ q, e.jump q = (a q).Δ)
    (hj : ∀ i, Continuous (e.jet i))
    (hp : ∀ i, Continuous (fun q => prediction (a q) i))
    (hr : ∀ i q, ReturnLaw (fun t =>
      e.jet i (d.b.φ t q) - prediction (a (d.b.φ t q)) i)) :
    ∀ i, smallPrefixes d.b (bandError d a i) := by
  intro i
  rw [funext (error_eq e h i)]
  exact smallPrefixes_of_returns (continuous_const.mul ((hj i).sub (hp i)))
    (fun q => (hr i q).const_mul _)

/-- A real rotation law for a pair of components. Conjugate complex modes can
be combined by subtracting their imaginary parts. -/
theorem ReturnLaw.of_rotation {f g : ℝ → ℝ} {τ c s : ℝ}
    (hc : c ≠ 1) (hu : c ^ 2 + s ^ 2 = 1)
    (hf : ∀ t, f (t + τ) = c * f t - s * g t)
    (hg : ∀ t, g (t + τ) = s * f t + c * g t) :
    ReturnLaw f := by
  right
  refine ⟨τ,c,hc,fun t => ?_⟩
  have h₁ := hf (t-τ)
  have h₂ := hg (t-τ)
  rw [sub_add_cancel] at h₁ h₂
  rw [hf t]
  linear_combination -c * h₁ - s * h₂ - f (t-τ) * hu

section
open Band

/-- A polynomial primitive in the longitude phase. It requires no division
by the amplitude, so the formula remains valid where both modes vanish. -/
def phasePrimitive (f : Frame) (x y ε : ℝ) : ℝ :=
  dp f x y - ε / 32 * (Band.weight f * p f x y * dp f x y +
    dq f y (-x) * dq f x y)

theorem phasePrimitive_zero (f : Frame) (ε : ℝ) :
    phasePrimitive f 0 0 ε = 0 := by simp [phasePrimitive, dp, p, dq]

theorem phasePrimitive_deriv (f : Frame) (ε : ℝ) {x y : ℝ → ℝ} {z ω : ℝ}
    (hx : HasDerivAt x (-ω * y z) z) (hy : HasDerivAt y (ω * x z) z) :
    HasDerivAt (fun t => phasePrimitive f (x t) (y t) ε)
      (ω * transfer f (x z) (y z) ε) z := by
  have hp : HasDerivAt (fun t => p f (x t) (y t)) (-ω * dp f (x z) (y z)) z := by
    exact ((hx.const_mul (a f)).fun_add (hy.const_mul (b f))).congr_deriv
      (by unfold dp; ring)
  have hd : HasDerivAt (fun t => dp f (x t) (y t)) (ω * p f (x z) (y z)) z := by
    exact ((hx.const_mul (-b f)).fun_add (hy.const_mul (a f))).congr_deriv
      (by unfold p; ring)
  have hr : HasDerivAt (fun t => dq f (x t) (y t)) (-ω * dq f (y z) (-x z)) z := by
    exact ((hx.const_mul (r f)).fun_add (hy.const_mul (Band.t f))).congr_deriv
      (by unfold dq; ring)
  have hs : HasDerivAt (fun t => dq f (y t) (-x t)) (ω * dq f (x z) (y z)) z := by
    exact ((hy.const_mul (r f)).fun_add (hx.neg.const_mul (Band.t f))).congr_deriv
      (by unfold dq; ring)
  have hdU := hd.fun_sub ((((hp.const_mul (Band.weight f)).fun_mul hd).fun_add
    (hs.fun_mul hr)).const_mul (ε / 32))
  apply hdU.congr_deriv
  unfold transfer
  linear_combination (ε * ω / 32) * right_energy f (x z) (y z) -
    (ε * ω * Band.weight f / 32) * left_energy f (x z) (y z)

/-- The contact Hamiltonian in the manuscript, expressed in the two real
amplitudes at a nonzero level m and a signed frequency ω. -/
def hamiltonian (f : Frame) (x y ε m ω : ℝ) : ℝ :=
  (-Real.pi / (4 * m * ω)) * phasePrimitive f x y ε

theorem hamiltonian_deriv (f : Frame) (ε : ℝ) {x y : ℝ → ℝ} {z ω m : ℝ}
    (hω : ω ≠ 0) (hm : m ≠ 0)
    (hx : HasDerivAt x (-ω * y z) z) (hy : HasDerivAt y (ω * x z) z) :
    HasDerivAt (fun t => hamiltonian f (x t) (y t) ε m ω)
      (-Real.pi * transfer f (x z) (y z) ε / (4 * m)) z := by
  apply ((phasePrimitive_deriv f ε hx hy).const_mul (-Real.pi / (4 * m * ω))).congr_deriv
  field_simp

end

/-- Speed bounds along the gluing isotopy give the loss at the right end. -/
theorem displacement {f v : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hf : ∀ t, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, |v t| ≤ M) :
    |f T - f 0| ≤ M * T := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f v hT hc.continuousOn (fun t _ => hf t)
  have hb := hv s hs
  rw [he, sub_zero, abs_div, abs_of_pos hT] at hb
  exact (div_le_iff₀ hT).mp hb

/-- Average the transfer along a gluing isotopy. The factor 1/2 comes from
integrating the linear displacement estimate up to time T. -/
theorem mean_displacement {f v : ℝ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hf : ∀ t, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, |v t| ≤ M) :
    |(∫ t in (0 : ℝ)..T, f t) / T - f 0| ≤ M * T / 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hint : |∫ t in (0 : ℝ)..T, f t - f 0| ≤ ∫ t in (0 : ℝ)..T, M * t := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hT.le _
      ((continuous_const.mul continuous_id').intervalIntegrable 0 T)
    exact Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs]
      exact displacement ht.1 hf (fun s hs => hv s ⟨hs.1, hs.2.trans_le ht.2⟩))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : 2 ≠ 0),
      sub_zero] at hint
  rw [div_sub' hT.ne', abs_div, abs_of_pos hT, div_le_iff₀ hT]
  linarith only [hint]

/-- The two tangential values are L times m² at opposite ends of the isotopy.
Here K is m² along the flow, and S is the polynomial transfer along that flow. -/
theorem jump_estimate {K S v : ℝ → ℝ} {L M : ℝ} (hL : 0 < L)
    (hK : ∀ t, HasDerivAt K (Real.pi * S t) t)
    (hS : ∀ t, HasDerivAt S (v t) t)
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |v t| ≤ M) :
    |(L * K (1/L) - L * K 0) / Real.pi - S 0| ≤ M / (2 * L) := by
  have hc : Continuous S := continuous_iff_continuousAt.mpr (fun t => (hS t).continuousAt)
  have hF : (∫ t in (0 : ℝ)..1/L, Real.pi * S t) = K (1/L) - K 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hK t)
      ((continuous_const.mul hc).intervalIntegrable 0 (1/L))
  rw [intervalIntegral.integral_const_mul] at hF
  have he : (L * K (1/L) - L * K 0) / Real.pi =
      (∫ t in (0 : ℝ)..1/L, S t) / (1/L) := by
    rw [← mul_sub, ← hF]
    field_simp [Real.pi_ne_zero]
  rw [he, show M / (2 * L) = M * (1/L) / 2 by ring]
  exact mean_displacement (by positivity) hS hv

def leftJet (a : Angular) : ℝ := Band.leftValue a.frame a.x a.y a.ε
def rightJet (a : Angular) : ℝ := Band.rightValue a.frame a.x a.y a.ε
def longitude (a : Angular) : ℝ := Band.transfer a.frame a.x a.y a.ε

/-- The geometric hypotheses on the isotopy. Its existence, including the
contact calculation giving the derivative of m², is a separate obligation. -/
structure Isotopy (b : Cylinder) (a : Label → Angular) where
  G : ℝ → Label → Label
  start : ∀ q, G 0 q = q
  commutes : ∀ t s q, G t (b.φ s q) = b.φ s (G t q)
  continuousG : ∀ t, Continuous (G t)
  continuousLevel : Continuous b.clairaut
  continuousLeft : Continuous (fun q => leftJet (a q))
  continuousRight : Continuous (fun q => rightJet (a q))
  invLeft : ∀ s q, leftJet (a (b.φ s q)) = leftJet (a q)
  invRight : ∀ s q, rightJet (a (b.φ s q)) = rightJet (a q)
  level : ∀ q t, HasDerivAt (fun u => b.clairaut (G u q) ^ 2)
    (Real.pi * longitude (a (G t q))) t
  diffTransfer : ∀ q, Differentiable ℝ (fun t => longitude (a (G t q)))
  diffRight : ∀ q, Differentiable ℝ (fun t => rightJet (a (G t q)))

namespace Isotopy
variable {d : Data} {b : Cylinder} {a : Label → Angular} (g : Isotopy b a)

/-- Replace both scalar placeholders in Angular by values from the actual
finite gluing. The frame, modes and ε are unchanged. -/
def realized (L : ℝ) (q : Label) : Angular :=
  { a q with
    Δ := (L * b.clairaut (g.G (1/L) q) ^ 2 - L * b.clairaut q ^ 2) / Real.pi
    rightG := rightJet (a (g.G (1/L) q)) }

theorem continuous_jump (L : ℝ) :
    Continuous (fun q => (g.realized L q).Δ) :=
  ((continuous_const.mul ((g.continuousLevel.comp (g.continuousG (1/L))).pow 2)).sub
    (continuous_const.mul (g.continuousLevel.pow 2))).div_const Real.pi

theorem continuous_prediction (L : ℝ) (i : Side) :
    Continuous (fun q => prediction (g.realized L q) i) := by
  cases i with
  | minus => exact g.continuousLeft
  | plus => exact g.continuousRight.comp (g.continuousG _)

theorem continuous_value (L : ℝ) (i : Side) :
    Continuous (fun q => (g.realized L q).value i) := by
  cases i with
  | minus => exact (g.continuousLeft.sub (g.continuous_jump L)).div_const 2
  | plus => exact ((g.continuous_prediction L .plus).add (g.continuous_jump L)).div_const 2

theorem invariant_prediction (L : ℝ) (i : Side) (t : ℝ) (q : Label) :
    prediction (g.realized L (b.φ t q)) i = prediction (g.realized L q) i := by
  cases i with
  | minus => exact g.invLeft t q
  | plus =>
    change rightJet (a (g.G (1/L) (b.φ t q))) = rightJet (a (g.G (1/L) q))
    rw [g.commutes, g.invRight]

theorem invariant_value (L : ℝ) (i : Side) (t : ℝ) (q : Label) :
    (g.realized L (b.φ t q)).value i = (g.realized L q).value i := by
  have hj : (g.realized L (b.φ t q)).Δ = (g.realized L q).Δ := by
    simp only [realized, g.commutes, b.conserved]
  have hp := g.invariant_prediction L i t q
  cases i <;> simp only [prediction] at hp <;> simp only [Angular.value, hp, hj]

theorem controls {L M P gain err : ℝ} (hL : 0 < L) (q : Label)
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => longitude (a (g.G u q))) t| ≤ M)
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) (1/L), |deriv (fun u => rightJet (a (g.G u q))) t| ≤ P)
    (hm : M / (2*L) ≤ err) (hr : P / L ≤ err)
    (hg : gain ≤ Band.margin (a q).frame (a q).ε / 2) :
    (g.realized L q).Controlled gain err := by
  right
  refine ⟨hg, ?_, ?_⟩
  · have hj := jump_estimate hL (g.level q) (fun t => (g.diffTransfer q t).hasDerivAt) hs
    simp only [g.start] at hj
    exact hj.trans hm
  · have hj := displacement (show 0 < 1/L by positivity)
      (fun t => (g.diffRight q t).hasDerivAt) hp
    simp only [g.start, ← div_eq_mul_one_div] at hj
    exact hj.trans hr

/-- The open-cylinder tensor realizes the angular average uniformly once the
two pole values, continuity of the inward jets and return laws are established. -/
theorem uniform (g : Isotopy d.b a) (e : Tangential d) (L : ℝ)
    (h₀ : ∀ q, e.B 0 q = L * d.b.clairaut q ^ 2)
    (hπ : ∀ q, e.B Real.pi q = L * d.b.clairaut (g.G (1/L) q) ^ 2)
    (hj : ∀ i, Continuous (e.jet i))
    (hr : ∀ i q, ReturnLaw (fun t => e.jet i (d.b.φ t q) - prediction (g.realized L q) i)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ i q,
      |d.scale * blockMean d n i d.band q - d.scale * (g.realized L q).value i| ≤ ε := by
  have h : ∀ q, e.jump q = (g.realized L q).Δ := by
    intro q
    simp only [Tangential.jump, h₀, hπ, realized]
  have hc : Continuous e.jump := by rw [funext h]; exact g.continuous_jump L
  refine uniformBand_of_prefixes (e.continuous_moment hc hj) (g.continuous_value L)
    (g.invariant_value L) (prefixes e h hj (g.continuous_prediction L) ?_)
  intro i q
  simp only [g.invariant_prediction]
  exact hr i q

end Isotopy

/-- The prescribed single-period mean of one component of the normal jet. -/
structure PeriodMean (N : ℕ) (X : ℝ → ℝ) (x : ℝ) : Prop where
  continuous : Continuous X
  integral : (∫ t in (0 : ℝ)..2 * blockTime N, X t) = 2 * blockTime N * x

theorem PeriodMean.linear {N : ℕ} {X Y : ℝ → ℝ} {x y : ℝ}
    (hX : PeriodMean N X x) (hY : PeriodMean N Y y) (c s : ℝ) :
    PeriodMean N (fun t => c * X t + s * Y t) (c * x + s * y) := by
  have hc : Continuous (fun t => c * X t) := continuous_const.mul hX.continuous
  have hs : Continuous (fun t => s * Y t) := continuous_const.mul hY.continuous
  refine ⟨hc.add hs, ?_⟩
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hX.integral, hY.integral]
  ring

theorem PeriodMean.centered {N : ℕ} {X : ℝ → ℝ} {x : ℝ}
    (h : PeriodMean N X x) (hN : 0 < N) :
    ReturnLaw (fun t => X t - x) := by
  left
  refine ⟨N, hN, ?_⟩
  rw [intervalIntegral.integral_sub (h.continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), h.integral, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, sub_self]

/-- Project the two pole components after a reference rotation (c,s) and
the additional angle z. The angle is constant along each orbit. -/
def projected (c s z X Y : ℝ) : ℝ :=
  Real.cos z * (c * X + s * Y) + Real.sin z * (-s * X + c * Y)

theorem PeriodMean.project {N : ℕ} {X Y : ℝ → ℝ} {x y : ℝ}
    (hX : PeriodMean N X x) (hY : PeriodMean N Y y) (c s z : ℝ) :
    PeriodMean N (fun t => projected c s z (X t) (Y t)) (projected c s z x y) :=
  (hX.linear hY c s).linear (hX.linear hY (-s) c) (Real.cos z) (Real.sin z)

theorem ReturnLaw.left {N : ℕ} {X Y : ℝ → ℝ} {a : Angular} (hN : 0 < N)
    (hX : PeriodMean N X a.x) (hY : PeriodMean N Y a.y) :
    ReturnLaw (fun t => projected (Band.a a.frame) (Band.b a.frame)
      (a.ε * Band.dp a.frame a.x a.y) (X t) (Y t) - leftJet a) := by
  have he : leftJet a = projected (Band.a a.frame) (Band.b a.frame)
      (a.ε * Band.dp a.frame a.x a.y) a.x a.y := by
    unfold leftJet Band.leftValue Band.turn projected Band.p Band.dp
    ring
  rw [he]
  exact (hX.project hY _ _ _).centered hN

theorem ReturnLaw.right {N : ℕ} {C E : ℝ → ℝ} {a : Angular} (hN : 0 < N)
    (hC : PeriodMean N C (-a.x + a.frame.k * a.y))
    (hE : PeriodMean N E (-a.y + a.frame.k * a.x)) :
    ReturnLaw (fun t => projected a.frame.c a.frame.s
      (a.ε * Band.dq a.frame a.x a.y) (C t) (E t) - rightJet a) := by
  have he : rightJet a = projected a.frame.c a.frame.s
      (a.ε * Band.dq a.frame a.x a.y) (-a.x + a.frame.k * a.y) (-a.y + a.frame.k * a.x) := by
    unfold rightJet Band.rightValue Band.turn projected Band.q
    rw [Band.right_derivative]
    ring
  rw [he]
  exact (hC.project hE _ _ _).centered hN

/-- The two opposite longitude weights of the normal covector have conjugate
multipliers. Their real sum satisfies the required return law on every
nonresonant label, including when one component vanishes identically. -/
theorem ReturnLaw.of_conjugates {U V : ℝ → ℂ} {τ : ℝ} {ρ : ℂ}
    (hρ : ρ ≠ 1) (hu : ‖ρ‖ = 1)
    (hU : ∀ t, U (t+τ) = ρ * U t)
    (hV : ∀ t, V (t+τ) = star ρ * V t) :
    ReturnLaw (fun t => (U t).re + (V t).re) := by
  have hunit : ρ.re ^ 2 + ρ.im ^ 2 = 1 := by
    simpa only [hu, Complex.normSq_apply, sq, one_mul] using (Complex.sq_norm ρ).symm
  have hc : ρ.re ≠ 1 := by
    intro hr
    apply hρ
    apply Complex.ext
    · exact hr
    · rw [Complex.one_im]
      rw [hr] at hunit
      nlinarith
  refine ReturnLaw.of_rotation (g := fun t => (U t).im - (V t).im)
    (τ := τ) hc hunit ?_ ?_
  · intro t
    simp only [hU, hV, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · intro t
    simp only [hU, hV, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

end Twisted.BandRealization
end

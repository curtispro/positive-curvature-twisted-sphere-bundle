import FamBudgetContact
import FamTransfer

/-! Angular covering of the two annuli in the spin labels. The time-zero
meridian is fixed by x₀ > 0, x₂ < 0, x₁ = x₃ = 0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology Real

def clamp (u : ℝ) := max (-1) (min 1 u)
def r (u : ℝ) := √((1+u)/2)
def s (u : ℝ) := √((1-u)/2)
def meridian (u : ℝ) : Label :=
  ⟨![r (clamp u),0,-s (clamp u),0],by
    have hl : -1 ≤ clamp u := le_max_left _ _
    have hu : clamp u ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    simp [Fin.sum_univ_succ]
    unfold r s
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1+clamp u)/2),
      Real.sq_sqrt (by linarith : 0 ≤ (1-clamp u)/2)]
    ring⟩

theorem continuous_meridian : Continuous meridian := by
  unfold meridian
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp [r,s,clamp] <;> fun_prop

theorem clamp_eq {u : ℝ} (hu : |u| < 1) : clamp u = u := by
  rw [clamp,min_eq_right (abs_lt.mp hu).2.le,max_eq_right (abs_lt.mp hu).1.le]

theorem meridian_level {u : ℝ} (hu : |u| < 1) : roundClairaut (meridian u) = u := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  change m (meridian u).val = _
  simp [m,meridian,clamp_eq hu]
  unfold r s
  rw [Real.sq_sqrt (by linarith : 0 ≤ (1+u)/2),
    Real.sq_sqrt (by linarith : 0 ≤ (1-u)/2)]
  ring

def point (a p : ℝ) (z : Coord) : Label :=
  L (z.2.1/2) (flow a p z.2.2 (meridian z.1))

theorem point_continuous {a : ℝ} (ha : 0 < a) (p : ℝ) : Continuous (point a p) := by
  have hf : Continuous (fun z : Coord => flow a p z.2.2 (meridian z.1)) :=
    (fixed_continuous ha p).comp (f := fun z : Coord => (z.2.2,meridian z.1)) (continuous_snd.snd.prodMk
      (continuous_meridian.comp continuous_fst))
  exact ((left_smooth 0).continuous.comp (f := fun z : Coord => (z.2.1/2,(flow a p z.2.2 (meridian z.1)).val)) ((continuous_snd.fst.div_const 2).prodMk
    (continuous_subtype_val.comp hf))).subtype_mk _

theorem point_level {z : Coord} (hz : |z.1| < 1) (a p : ℝ) :
    roundClairaut (point a p z) = z.1 := by
  change m (point a p z).val = _
  rw [point,L,m_left]
  exact (conserved a p _ _).trans (meridian_level hz)

theorem flow_left {a : ℝ} (ha : 0 < a) (p t θ : ℝ) (q : Label) :
    flow a p t (L θ q) = L θ (flow a p t q) := by
  let u := (clock a).read t (p,q.val)
  have ht : (clock a).time u (p,(L θ q).val) = t := by
    have h := time_add a p u 0 θ q
    rw [add_zero,Hopf.spin_zero] at h
    simpa [u,Clock.time_read] using h.symm
  have hb : bend a u (p,(L θ q).val) = bend a u (p,q.val) := by
    have h := bend_add ha p u 0 θ q
    rw [add_zero,Hopf.spin_zero] at h
    simpa [bend,elapsed] using h.symm
  conv_lhs => rw [← ht,at_time]
  change glide a p u (L θ q) = L θ (glide a p u q)
  rw [glide,hb,← L_spin,← L_add,add_comm,L_add]
  rfl

theorem point_spin {a : ℝ} (ha : 0 < a) (p : ℝ) (z : Coord) (t : ℝ) :
    point a p (z+(0,0,t)) = flow a p t (point a p z) := by
  simp [point,flow_left ha,← flow_add ha,add_comm t]

theorem phase_chart {w : ℂ} (hw : w ≠ 0) :
    ∃ f : ℂ → ℝ, ContinuousAt f w ∧ ∀ z : ℂ,
      ‖z‖ * cos (f z) = z.re ∧ ‖z‖ * sin (f z) = z.im := by
  by_cases hs : w ∈ Complex.slitPlane
  · exact ⟨Complex.arg,Complex.continuousAt_arg hs,fun z =>
      ⟨Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩⟩
  have hn : -w ∈ Complex.slitPlane := by
    change ¬(0 < w.re ∨ w.im ≠ 0) at hs
    push Not at hs
    have hl : w.re ≠ 0 := fun h => hw (Complex.ext h hs.2)
    exact Or.inl (by rw [Complex.neg_re]; linarith [lt_of_le_of_ne hs.1 hl])
  refine ⟨fun z => (-z).arg + π,
    ((Complex.continuousAt_arg hn).comp (f := fun z => -z) continuousAt_id.neg).add
      continuousAt_const,?_⟩
  intro z
  simp only [cos_add_pi,sin_add_pi,mul_neg]
  simpa using And.intro (congrArg Neg.neg (Complex.norm_mul_cos_arg (-z)))
    (congrArg Neg.neg (Complex.norm_mul_sin_arg (-z)))

def A (q : Label) : ℂ := ⟨q.val 0,q.val 3⟩
def B (q : Label) : ℂ := ⟨-q.val 2,q.val 1⟩

theorem normA (q : Label) : ‖A q‖ = r (roundClairaut q) := by
  rw [Complex.norm_def]
  apply congrArg Real.sqrt
  have h := q.property
  simp [Fin.sum_univ_succ] at h
  change q.val 0 * q.val 0 + q.val 3 * q.val 3 = (1 + m q.val)/2
  unfold m
  linarith

theorem normB (q : Label) : ‖B q‖ = s (roundClairaut q) := by
  rw [Complex.norm_def]
  apply congrArg Real.sqrt
  have h := q.property
  simp [Fin.sum_univ_succ] at h
  change (-q.val 2) * (-q.val 2) + q.val 1 * q.val 1 = (1 - m q.val)/2
  unfold m
  linarith

theorem polar {u : ℝ} (hu : |u| < 1) (v t : ℝ) :
    (L v (Hopf.spin t (meridian u))).val =
      ![r u*cos (v+t),s u*sin (v-t),-s u*cos (v-t),r u*sin (v+t)] := by
  have hp (x y : ℝ) : left v (Hopf.rotate t ![x,0,-y,0]) =
      ![x*cos (v+t),y*sin (v-t),-y*cos (v-t),x*sin (v+t)] := by
    funext i
    fin_cases i <;> simp [left,leftGen,Hopf.rotate,Hopf.generator,Real.cos_add,Real.cos_sub,
      Real.sin_add,Real.sin_sub] <;> ring
  change left v (Hopf.rotate t ![r (clamp u),0,-s (clamp u),0]) = _
  rw [clamp_eq hu,hp]

def unwrap (a p : ℝ) (f g : ℂ → ℝ) (q : Label) : Coord :=
  let μ := roundClairaut q
  let t := (f (A q) - g (B q))/2
  let params := (p,(meridian μ).val)
  (μ, f (A q) + g (B q) - 2 * bend a t params, (clock a).time t params)

theorem unwrap_point (a p : ℝ) {f g : ℂ → ℝ}
    (hf : ∀ z : ℂ, ‖z‖ * cos (f z) = z.re ∧ ‖z‖ * sin (f z) = z.im)
    (hg : ∀ z : ℂ, ‖z‖ * cos (g z) = z.re ∧ ‖z‖ * sin (g z) = z.im)
    (q : Label) (hq : |roundClairaut q| < 1) :
    point a p (unwrap a p f g q) = q := by
  let t := (f (A q) - g (B q))/2
  let u := roundClairaut q
  let sumarg := f (A q) + g (B q)
  change L ((sumarg - 2*bend a t (p,(meridian u).val))/2)
    (flow a p ((clock a).time t (p,(meridian u).val)) (meridian u)) = q
  rw [at_time,glide,← L_add,show ∀ v : ℝ, (sumarg-2*v)/2 + v = sumarg/2 by intro v; ring]
  apply Subtype.ext
  rw [polar hq,show sumarg/2+t = f (A q) by unfold t sumarg; ring,
    show sumarg/2-t = g (B q) by unfold t sumarg; ring,← normA,← normB]
  funext i
  fin_cases i <;> simp [hf (A q),hg (B q),neg_mul] <;> simp [A,B]

theorem continuous_level : Continuous roundClairaut :=
  (smooth_m 0).continuous.comp continuous_subtype_val

theorem continuous_unwrap {a : ℝ} (ha : 0 < a) (p : ℝ) {f g : ℂ → ℝ} {q : Label}
    (hf : ContinuousAt f (A q)) (hg : ContinuousAt g (B q)) :
    ContinuousAt (unwrap a p f g) q := by
  have ev (i : Fin 4) : Continuous (fun q : Label => q.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hc : Continuous A := by
    change Continuous (fun q : Label => (⟨q.val 0,q.val 3⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (ev 0)).add
      ((Complex.continuous_ofReal.comp (ev 3)).mul continuous_const)
  have hd : Continuous B := by
    change Continuous (fun q : Label => (⟨-q.val 2,q.val 1⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp (ev 2).neg).add
      ((Complex.continuous_ofReal.comp (ev 1)).mul continuous_const)
  have hx := hf.comp hc.continuousAt
  have hy := hg.comp hd.continuousAt
  have hm := continuous_subtype_val.comp (continuous_meridian.comp continuous_level)
  have hu : ContinuousAt (fun q => ((f (A q)-g (B q))/2,p,(meridian (roundClairaut q)).val)) q :=
    ((hx.sub hy).div_const 2).prodMk (continuousAt_const.prodMk hm.continuousAt)
  let Z := fun q => ((f (A q)-g (B q))/2,p,(meridian (roundClairaut q)).val)
  have hz : ContinuousAt Z q := hu
  unfold unwrap
  exact continuous_level.continuousAt.prodMk
    (((hx.add hy).sub (continuousAt_const.mul
      ((elapsed_smooth (drift_smooth ha) 0).continuous.continuousAt.comp (f := Z) (x := q) hz))).prodMk
      ((elapsed_smooth (clock a).smooth 0).continuous.continuousAt.comp (f := Z) (x := q) hz))

theorem localLift {a : ℝ} (ha : 0 < a) (p : ℝ)
    (W : Set ℝ) (hW : IsOpen W) (hu : ∀ x ∈ W, |x| < 1)
    (q : Label) (h : roundClairaut q ∈ W) :
    ∃ U : Label → Coord, ContinuousAt U q ∧
      ∀ᶠ q' in 𝓝 q, (U q').1 ∈ W ∧ point a p (U q') = q' := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (hu _ h)
  have hA : A q ≠ 0 := norm_pos_iff.mp (by
    rw [normA,r]; exact Real.sqrt_pos.mpr (by linarith))
  have hB : B q ≠ 0 := norm_pos_iff.mp (by
    rw [normB,s]; exact Real.sqrt_pos.mpr (by linarith))
  obtain ⟨f,hf,hf'⟩ := phase_chart hA
  obtain ⟨g,hg,hg'⟩ := phase_chart hB
  refine ⟨unwrap a p f g,continuous_unwrap ha p hf hg,?_⟩
  filter_upwards [continuous_level.continuousAt.eventually (hW.mem_nhds h)] with y hy
  exact ⟨hy,unwrap_point a p hf' hg' y (hu _ hy)⟩

end Twisted.Schedule.Spin

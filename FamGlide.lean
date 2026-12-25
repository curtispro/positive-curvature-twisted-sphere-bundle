import FamGlideBase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 190000
namespace Twisted.Glide
open Return7 Topology Filter
abbrev Params := ℝ × Atlas.X

def track (r : ℝ × Params) := W (Hopf.rotate r.1 r.2.2)
def clock (a : ℝ) : Clock Params where
  rate r := 1 + r.2.1^2 * cap a (track r)
  smooth n := by
    have h : ContDiff ℝ n track :=
      (smooth_W n).comp (f := fun r : ℝ × Params => Hopf.rotate r.1 r.2.2) ((Hopf.rotate_smooth n).comp (f := fun r : ℝ × Params => (r.1,r.2.2)) (by fun_prop))
    exact contDiff_const.add ((show ContDiff ℝ n (fun r : ℝ × Params => r.2.1 ^ 2) by fun_prop).mul ((cap_smooth a n).comp h))
  lower r := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

def drift (a : ℝ) (r : ℝ × Params) :=
  r.2.1^2 * m r.2.2 * quotient a (track r)

def bend (a : ℝ) := elapsed (drift a)
def tauExt (a p : ℝ) (x : Atlas.X) := (clock a).time Real.pi (p,x)
def deltaExt (a p : ℝ) (x : Atlas.X) := 2 * bend a Real.pi (p,x)
def τ (a p : ℝ) (q : Label) := tauExt a p q.val
def δ (a p : ℝ) (q : Label) := deltaExt a p q.val

def ambient (a t p : ℝ) (x : Atlas.X) : Atlas.X :=
  let u := (clock a).read t (p,x)
  left (bend a u (p,x)) (Hopf.rotate u x)

def glide (a p u : ℝ) (q : Label) := L (bend a u (p,q.val)) (Hopf.spin u q)
def flow (a p : ℝ) : SpinFlow := fun t q => glide a p ((clock a).read t (p,q.val)) q

theorem ambient_val (a t p : ℝ) (q : Label) :
    ambient a t p q.val = (flow a p t q).val := rfl
variable {a : ℝ}
theorem drift_smooth (ha : 0 < a) (n : ℕ) : ContDiff ℝ n (drift a) := by
  have h : ContDiff ℝ n track :=
    (smooth_W n).comp (f := fun r : ℝ × Params => Hopf.rotate r.1 r.2.2) ((Hopf.rotate_smooth n).comp (f := fun r : ℝ × Params => (r.1,r.2.2)) (by fun_prop))
  exact ((show ContDiff ℝ n (fun r : ℝ × Params => r.2.1 ^ 2) by fun_prop).mul ((smooth_m n).comp (f := fun r : ℝ × Params => r.2.2) (by fun_prop))).mul
    ((quotient_smooth ha n).comp h)

theorem tau_smooth (a : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun x : Params => tauExt a x.1 x.2) :=
  (elapsed_smooth (clock a).smooth n).comp (f := fun r : Params => (Real.pi,r)) (by fun_prop)

theorem delta_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun x : Params => deltaExt a x.1 x.2) :=
  contDiff_const.mul ((elapsed_smooth (drift_smooth ha) n).comp (f := fun r : Params => (Real.pi,r)) (by fun_prop))

theorem flow_smooth (ha : 0 < a) (n : ℕ) :
    ContDiff ℝ n (fun r : ℝ × Params => ambient a r.1 r.2.1 r.2.2) := by
  have hr := (clock a).read_smooth n
  have h := (left_smooth n).comp
    (((elapsed_smooth (drift_smooth ha) n).comp (hr.prodMk (show ContDiff ℝ n (fun r : ℝ × Params => r.2) by fun_prop))).prodMk
       ((Hopf.rotate_smooth n).comp (hr.prodMk (show ContDiff ℝ n (fun r : ℝ × Params => r.2.2) by fun_prop))))
  exact h
theorem continuous_flow (ha : 0 < a) :
    Continuous (fun r : ℝ × ℝ × Label => flow a r.2.1 r.1 r.2.2) := by
  have hc := (flow_smooth ha 0).continuous.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_subtype_val.comp continuous_snd.snd)) :
        Continuous fun r : ℝ × ℝ × Label => (r.1,r.2.1,r.2.2.val))
  exact hc.subtype_mk _

theorem fixed_continuous (ha : 0 < a) (p : ℝ) :
    Continuous (fun r : ℝ × Label => flow a p r.1 r.2) :=
  (continuous_flow ha).comp (f := fun r : ℝ × Label => (r.1,p,r.2)) (by fun_prop)

theorem fixed_smooth (ha : 0 < a) (p : ℝ) :
    ∃ Φ : ℝ × Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n Φ) ∧
      ∀ t (q : Label), Φ (t,q.val) = (flow a p t q).val :=
  ⟨fun r => ambient a r.1 p r.2, fun n => (flow_smooth ha n).comp (f := fun r : ℝ × Atlas.X => (r.1,p,r.2)) (by fun_prop),fun _ _ => rfl⟩

theorem start (a p : ℝ) (q : Label) : flow a p 0 q = q := by
  simp [flow,glide,bend,elapsed,L_zero,Hopf.spin_zero]

theorem conserved (a p t : ℝ) (q : Label) :
    roundClairaut (flow a p t q) = roundClairaut q := by
  change m (flow a p t q).val = m q.val
  simp [flow,glide,L,Hopf.spin]
theorem round_time (a u : ℝ) (x : Atlas.X) : (clock a).time u (0,x) = u := by
  simp [Clock.time,clock,elapsed]

theorem round_flow (a t : ℝ) (q : Label) : flow a 0 t q = Hopf.spin t q := by
  have h : (clock a).read t (0,q.val) = t := by
    simpa only [round_time] using (clock a).read_time t (0,q.val)
  simp [flow,h,glide,bend,elapsed,drift,L_zero]

theorem limit {I : Type} {l : Filter I} {p : I → ℝ} (ha : 0 < a) (hp : Tendsto p l (𝓝 0))
    (t : ℝ) (q : Label) : Tendsto (fun r : I × Label => flow a (p r.1) t r.2)
      (l ×ˢ 𝓝 q) (𝓝 (Hopf.spin t q)) := by
  rw [← round_flow a]
  exact ((continuous_flow ha).tendsto (t,0,q)).comp (f := fun r : I × Label => (t,p r.1,r.2))
    (tendsto_const_nhds.prodMk_nhds ((hp.comp tendsto_fst).prodMk_nhds tendsto_snd))
end Twisted.Glide
end

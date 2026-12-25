import FamGlide

/-! Time and longitude increments are cocycles. After one round half-turn
the deck transformation belongs to the same axial circle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Glide
open Return7

theorem elapsed_add {f : ℝ × Params → ℝ} (hf : Continuous f) (x y : Params)
    (s t : ℝ) (h : ∀ u, f (u+t,x) = f (u,y)) :
    elapsed f (s+t) x = elapsed f s y + elapsed f t x := by
  have hc : Continuous (fun u => f (u,x)) := hf.comp (Continuous.prodMk_left x)
  have hi := intervalIntegral.integral_comp_add_right (a:=0) (b:=s) (fun u => f (u,x)) t
  simp only [h,zero_add] at hi
  unfold elapsed
  rw [hi,add_comm (∫ _ in _.._, _),intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (s+t))]

theorem shifted (p r t v : ℝ) (q : Label) :
    track (r+t,p,q.val) = track (r,p,(L v (Hopf.spin t q)).val) := by
  change W (Hopf.spin (r+t) q).val = W (Hopf.spin r (L v (Hopf.spin t q))).val
  rw [Hopf.spin_add,← L_spin]
  exact (W_left _ _).symm

theorem time_add (a p s t v : ℝ) (q : Label) :
    (clock a).time (s+t) (p,q.val) =
      (clock a).time s (p,(L v (Hopf.spin t q)).val) + (clock a).time t (p,q.val) := by
  apply elapsed_add ((clock a).smooth 0).continuous
  intro u
  simp only [clock,shifted p u t v q]
variable {a : ℝ}

theorem bend_add (ha : 0 < a) (p s t v : ℝ) (q : Label) :
    bend a (s+t) (p,q.val) =
      bend a s (p,(L v (Hopf.spin t q)).val) + bend a t (p,q.val) := by
  apply elapsed_add (drift_smooth ha 0).continuous
  intro u
  simp only [drift,shifted p u t v q,L,Hopf.spin,m_left,m_spin]

theorem glide_add (ha : 0 < a) (p s t : ℝ) (q : Label) :
    glide a p (s+t) q = glide a p s (glide a p t q) := by
  unfold glide
  rw [bend_add ha p s t (bend a t (p,q.val)) q,L_add,Hopf.spin_add,L_spin _ s]

theorem at_time (a p u : ℝ) (q : Label) :
    flow a p ((clock a).time u (p,q.val)) q = glide a p u q := by
  simp only [flow,Clock.read_time]

theorem flow_add (ha : 0 < a) (p s t : ℝ) (q : Label) :
    flow a p (s+t) q = flow a p s (flow a p t q) := by
  let v := (clock a).read t (p,q.val)
  let u := (clock a).read s (p,(glide a p v q).val)
  have ht : (clock a).time (u+v) (p,q.val) = s+t := by
    rw [time_add a p u v (bend a v (p,q.val)) q]
    exact congrArg₂ (· + ·) ((clock a).time_read s (p,(glide a p v q).val))
      ((clock a).time_read t (p,q.val))
  rw [← ht,at_time,glide_add ha]
  rfl

theorem turn (a p : ℝ) (q : Label) :
    flow a p (τ a p q) q = L (Real.pi+δ a p q/2) q := by
  unfold τ tauExt δ deltaExt
  rw [at_time,glide,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    add_comm Real.pi,L_add,L_pi]

theorem period (a p t : ℝ) (q : Label) :
    τ a p (flow a p t q) = τ a p q := by
  let u := (clock a).read t (p,q.val)
  have h := time_add a p Real.pi u (bend a u (p,q.val)) q
  rw [add_comm Real.pi,time_add a p u Real.pi (-Real.pi) q,
    ← L_pi,← L_add,neg_add_cancel,L_zero] at h
  exact add_right_cancel (h.symm.trans (add_comm _ _))

theorem invariant (ha : 0 < a) (p t : ℝ) (q : Label) :
    δ a p (flow a p t q) = δ a p q := by
  let u := (clock a).read t (p,q.val)
  have h := bend_add ha p Real.pi u (bend a u (p,q.val)) q
  rw [add_comm Real.pi,bend_add ha p u Real.pi (-Real.pi) q,
    ← L_pi,← L_add,neg_add_cancel,L_zero] at h
  exact congrArg (fun v : ℝ => 2*v) (add_right_cancel (h.symm.trans (add_comm _ _)))

end Twisted.Glide
end

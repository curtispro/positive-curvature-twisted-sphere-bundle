import FamPassForms

/-! Identify the six limiting covectors and compare the actual differential
of the chosen label extension with the one used for jet convergence. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 310000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Geo.Koszul
open scoped ContDiff

theorem path_label (q : Label) (i : Idx) (s : ℝ) :
    ∃ r : Label, (framePath 0 q i s).2 = r.val := by
  fin_cases i
  · exact ⟨q,rfl⟩
  · exact ⟨Hopf.spin s q,rfl⟩
  · exact ⟨End8.spinI s q,rfl⟩
  · exact ⟨Gauge9.spinJ s q,rfl⟩

theorem path_deriv (q : Label) (i : Idx) {F : Atlas.X → Atlas.X} (hF : Differentiable ℝ F) :
    HasDerivAt (fun s => F (framePath 0 q i s).2) (fderiv ℝ F q.val (frameVelocity q i).2) 0 := by
  have h := (hF _).hasFDerivAt.comp_hasDerivAt 0 (framePath_hasDerivAt 0 q i).snd
  rw [framePath_zero] at h
  exact h

theorem frame_deriv_eq {F G : Atlas.X → Atlas.X}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (he : ∀ q : Label, F q.val = G q.val) (q : Label) (i : Idx) :
    fderiv ℝ F q.val (frameVelocity q i).2 = fderiv ℝ G q.val (frameVelocity q i).2 := by
  apply (path_deriv q i hF).unique
  apply (path_deriv q i hG).congr_of_eventuallyEq
  filter_upwards with s
  obtain ⟨r,hr⟩ := path_label q i s
  rw [hr,he]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

theorem rightMap_deriv (n : ℕ) (q : Label) (i : Idx) :
    fderiv ℝ (rightMap Y n) q.val (frameVelocity q i).2 =
    fderiv ℝ ((Y.x n).tiltData (Adaptive.Active.bound Y n)).R q.val (frameVelocity q i).2 := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact frame_deriv_eq ((rightMap_smooth Y n 1).differentiable le_rfl)
    ((G.mapSmooth 1).differentiable le_rfl)
    (fun r => (rightMap_eq Y n r).trans (G.restrict r).symm) q i

theorem rightBase_chain (F : Atlas.X → Atlas.X) (h : Differentiable ℝ F)
    (he : ∀ q : Label, F q.val = (First9.P q).val) (q : Label) (i : Idx) :
    fderiv ℝ F q.val (frameVelocity q i).2 = Hopf.rotate (Real.pi/4) (frameVelocity q i).2 := by
  have hD := path_deriv q i h
  have he' : (fun s => F (framePath 0 q i s).2) =
      fun s => Hopf.rotate (Real.pi/4) (framePath 0 q i s).2 := by
    funext s
    obtain ⟨r,hr⟩ := path_label q i s
    rw [hr,he]
    rfl
  rw [he'] at hD
  exact hD.unique (Hopf.rotate_deriv (framePath_hasDerivAt 0 q i).snd (Real.pi/4))

theorem quarter_zero_diff {a : ℝ} (ha : 0 < a) : Differentiable ℝ (translateQuarter a 0) :=
  (((flow_smooth ha 1).comp (f:=fun x : Atlas.X => (Real.pi/4, (0:ℝ), x))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable le_rfl)

include Y in
theorem rightBase_deriv (q : Label) (i : Idx) :
    fderiv ℝ (rightBase (u^2)) q.val (frameVelocity q i).2 =
    Hopf.rotate (Real.pi/4) (frameVelocity q i).2 := by
  have hp : Differentiable ℝ projection := by
    rw [← contact_zero Y 0]
    exact (contact_smooth Y 0 _ 1).differentiable le_rfl
  exact rightBase_chain (rightBase (u^2)) ((quarter_zero_diff (sq_pos_of_pos Y.hu)).comp hp)
    (rightBase_eq _) q i

def sixUnit (i : Idx) : Six :=
  let f := unitFrame i
  (f.dt,f.k,f.j,-f.i,-f.i,-f.j)

theorem alpha_zero (a : ℝ) (x v : Atlas.X) : alpha a 0 x v = Hopf.σ₃ x v :=
  Mix.K_round a (0,x) (0,v)

theorem beta_zero (a : ℝ) (x v : Atlas.X) : beta a 0 x v = Hopf.σ₂ x v :=
  Mix.J_round a (0,x) (0,v)

theorem omega_zero (a : ℝ) (x v : Atlas.X) : omega a 0 x v / 2 = -Hopf.σ₁ x v := by
  rw [← Mix.I_round a (0,x) (0,v), Mix.I_apply]
  ring

include Y in
theorem sixBase_eq (t : ℝ) (q : Label) (i : Idx) :
    sixBase (u^2) i (t,q.val) = sixUnit i := by
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  simp only [sixBase,six,evalSix,show velocity i (t,q.val) = frameVelocity q i from rfl,
    he,ContinuousLinearMap.zero_apply,add_zero,rightBase_deriv Y,
    rightBase_eq,First9.P,Hopf.spin,alpha_zero,beta_zero,omega_zero,
    Hopf.σ₁_rotate,Hopf.σ₂_rotate,sixUnit,← frameVelocity_frame q i]
  rfl

end Twisted.Pass
end

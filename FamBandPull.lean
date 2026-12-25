import FamBandChart
import FamReeb

/-! Pullback of the actual geodesic contact form to the annular coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology
open scoped ContDiff

variable {a : ℝ}

theorem alpha_linear (a p : ℝ) (x u v : Atlas.X) (r : ℝ) :
    alpha a p x (u+r • v) = alpha a p x u + r * alpha a p x v := by
  simp [alpha,radialZ,dotProduct,Fin.sum_univ_succ]
  ring

theorem alpha_derivative (ha : 0 < a) (p : ℝ) {x y : ℝ → Atlas.X}
    {u v : Atlas.X} (hx : HasDerivAt x u 0) (hy : HasDerivAt y v 0) :
    HasDerivAt (fun s => alpha a p (x s) (y s))
      (deriv (fun s : ℝ => alpha a p (x 0 + s • u) (y 0)) 0 + alpha a p (x 0) v) 0 := by
  let f := fun z : Atlas.X × Atlas.X => alpha a p z.1 z.2
  have hc : Differentiable ℝ f := ((smooth_alpha ha 1).comp
    (f := fun z : Atlas.X × Atlas.X => (p,z)) (contDiff_const.prodMk contDiff_id)).differentiable le_rfl
  have hd := (hc (x 0,y 0)).hasFDerivAt
  have hu : HasDerivAt (fun s : ℝ => x 0 + s • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (x 0)
  have hv : HasDerivAt (fun s : ℝ => y 0 + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (y 0)
  have hu' := hd.comp_hasDerivAt_of_eq 0 (hu.prodMk (hasDerivAt_const _ (y 0))) (by simp)
  have hv' := hd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ (x 0)).prodMk hv) (by simp)
  have he : fderiv ℝ f (x 0,y 0) (0,v) = alpha a p (x 0) v := by
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const (alpha a p (x 0) v)).const_add
      (alpha a p (x 0) (y 0))
    rw [one_mul] at h
    exact hv'.unique (h.congr_of_eventuallyEq (Eventually.of_forall
      (fun s => alpha_linear _ _ _ _ _ s)))
  apply (hd.comp_hasDerivAt_of_eq 0 (hx.prodMk hy) rfl).congr_deriv
  rw [show (u,v) = (u,(0:Atlas.X))+(0,v) by simp,map_add,he]
  exact congrArg (· + alpha a p (x 0) v) hu'.deriv.symm

def develop (a p : ℝ) (z : Coord) : Atlas.X := (point a p z).val

def pullForm (a p : ℝ) (v z : Coord) : ℝ :=
  alpha a p (develop a p z) (fderiv ℝ (develop a p) z v)

theorem line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Coord → E}
    {q : Coord} (hf : DifferentiableAt ℝ f q) (v : Coord) :
    HasDerivAt (fun s : ℝ => f (q+s • v)) (fderiv ℝ f q v) 0 := by
  have h : HasDerivAt (fun s : ℝ => q+s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp)

theorem pull_derivative (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1) (u v : Coord) :
    HasDerivAt (fun s : ℝ => pullForm a p v (q+s • u))
      (deriv (fun s : ℝ => alpha a p (develop a p q+s • fderiv ℝ (develop a p) q u)
        (fderiv ℝ (develop a p) q v)) 0 +
       alpha a p (develop a p q) (fderiv ℝ (fderiv ℝ (develop a p)) q u v)) 0 := by
  have hc : ContDiffAt ℝ 2 (develop a p) q := smooth_point ha p hq 2
  have hx := line (hc.differentiableAt (by norm_num)) u
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hy := (ContinuousLinearMap.apply ℝ Atlas.X v).hasFDerivAt.comp_hasDerivAt 0 (line hd u)
  have he := alpha_derivative ha p hx hy
  simpa only [Function.comp_apply,ContinuousLinearMap.apply_apply,zero_smul,add_zero] using he

def axis : Coord := (0,0,1)

theorem point_velocity (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1) :
    fderiv ℝ (develop a p) q axis = field a p (develop a p q) := by
  have h : DifferentiableAt ℝ (develop a p) q :=
    (smooth_point ha p hq 1).differentiableAt le_rfl
  apply (line h axis).unique
  apply (flow_deriv ha p (point a p q)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => congrArg Subtype.val
    (by simpa [axis] using point_spin ha p q s)


theorem unit_tangent (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1) (v : Coord) :
    develop a p q ⬝ᵥ fderiv ℝ (develop a p) q v = 0 := by
  have h : DifferentiableAt ℝ (develop a p) q :=
    (smooth_point ha p hq 1).differentiableAt le_rfl
  have ht := Hopf.σ₀_tangent (line h v) (Eventually.of_forall fun s => by
    have hs := (point a p (q+s • v)).property
    simp [Fin.sum_univ_succ,sq,← add_assoc] at hs
    unfold Hopf.σ₀ develop
    linarith)
  simpa [Hopf.σ₀,dotProduct,Fin.sum_univ_succ,add_assoc] using ht

theorem pull_axis (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1) :
    pullForm a p axis q = 1 := by
  rw [pullForm,point_velocity ha p hq]
  exact alpha_field ha p (point a p q)

theorem variation_axis (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1) (v : Coord) :
    HasDerivAt (fun s : ℝ => pullForm a p v (q+s • axis)) 0 0 := by
  have h₁ := pull_derivative ha p hq axis v
  have h₂ := pull_derivative ha p hq v axis
  have he : (fun s : ℝ => (1:ℝ)) =ᶠ[𝓝 0] (fun s => pullForm a p axis (q+s • v)) := by
    have hc : Continuous (fun s : ℝ => |(q+s • v).1|) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (by simpa using hq : |(q+(0:ℝ) • v).1| < 1)] with s hs
    exact (pull_axis ha p hs).symm
  have h₃ := (h₂.congr_of_eventuallyEq he).unique (hasDerivAt_const 0 1)
  have hc : ContDiffAt ℝ 2 (develop a p) q := smooth_point ha p hq 2
  have hh := hc.isSymmSndFDerivAt (by simp) axis v
  have he' : dAlpha a p (develop a p q) (fderiv ℝ (develop a p) q axis)
      (fderiv ℝ (develop a p) q v) = 0 := by
    rw [point_velocity ha p hq]
    exact dAlpha_field ha p (point a p q) _ (unit_tangent ha p hq v)
  unfold dAlpha at he'
  exact h₁.congr_deriv (by rw [hh,sub_eq_zero.mp he']; exact h₃)

theorem independent_time (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1) (v : Coord) :
    pullForm a p v q = pullForm a p v (q.1,q.2.1,0) := by
  let f := fun t => pullForm a p v (q.1,q.2.1,t)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h := variation_axis ha p (q := (q.1,q.2.1,t)) hq v
    have hh : HasDerivAt (fun s : ℝ => pullForm a p v ((q.1,q.2.1,t)+s • axis)) 0 (t-t) := by
      rw [sub_self]; exact h
    have hd := hh.comp t (h := fun s => s-t) ((hasDerivAt_id' t).sub_const t)
    rw [zero_mul] at hd
    apply hd.congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by simp [f,axis]
  exact is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) q.2.2 0


open Real

theorem develop_turn (a p t : ℝ) {u : ℝ} (hu : |u| < 1) :
    develop a p (u,t,0) =
      ![r u * cos (t/2),s u * sin (t/2),-s u * cos (t/2),r u * sin (t/2)] := by
  simpa [develop,point,start,Hopf.spin_zero] using polar hu (t/2) 0

theorem turn_radial (ha : 0 < a) (p t : ℝ) {u : ℝ} (hu : |u| < 1) :
    pullForm a p (1,0,0) (u,t,0) = 0 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  have h₁ : DifferentiableAt ℝ r u :=
    (differentiableAt_const _ |>.add differentiableAt_id |>.div_const 2).sqrt
      (by change (1+u)/2 ≠ 0; linarith)
  have h₂ : DifferentiableAt ℝ s u :=
    (differentiableAt_const _ |>.sub differentiableAt_id |>.div_const 2).sqrt
      (by change (1-u)/2 ≠ 0; linarith)
  have hd : DifferentiableAt ℝ (develop a p) (u,t,0) :=
    (smooth_point ha p (z := (u,t,0)) hu 1).differentiableAt le_rfl
  let v : Atlas.X := ![deriv r u * cos (t/2),deriv s u * sin (t/2),
    -deriv s u * cos (t/2),deriv r u * sin (t/2)]
  have h : HasDerivAt (fun y => develop a p (y,t,0)) v u := by
    have hn : HasDerivAt (fun y => (![r y * cos (t/2),s y * sin (t/2),
        -s y * cos (t/2),r y * sin (t/2)] : Atlas.X)) v u := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact h₁.hasDerivAt.mul_const _
      · exact h₂.hasDerivAt.mul_const _
      · exact h₂.hasDerivAt.neg.mul_const _
      · exact h₁.hasDerivAt.mul_const _
    apply hn.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    exact develop_turn _ _ _ (abs_lt.mpr hy)
  have he : fderiv ℝ (develop a p) (u,t,0) (1,0,0) = v :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u (t,(0:ℝ)))) rfl).unique h
  rw [pullForm,he,develop_turn a p t hu]
  simp [alpha,y,dotProduct,Fin.sum_univ_succ,v]
  ring

theorem turn_angle (ha : 0 < a) (p t : ℝ) {u : ℝ} (hu : |u| < 1) :
    pullForm a p (0,1,0) (u,t,0) = u/2 := by
  have hd : DifferentiableAt ℝ (develop a p) (u,t,0) :=
    (smooth_point ha p (z := (u,t,0)) hu 1).differentiableAt le_rfl
  let x := develop a p (u,t,0)
  have h : HasDerivAt (fun l => develop a p (u,l,0)) ((1/2:ℝ) • leftGen x) t := by
    have hl := (hasDerivAt_id' t).div_const 2
    have hx := (hl.cos.smul_const (meridian u).val).add
      (hl.sin.smul_const (leftGen (meridian u).val))
    simp only [x,develop,point,start,L,left]
    apply hx.congr_deriv
    funext i
    fin_cases i <;> simp <;> ring
  have he : fderiv ℝ (develop a p) (u,t,0) (0,1,0) = (1/2:ℝ) • leftGen x :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_const t u).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))) rfl).unique h
  rw [pullForm,he,← zero_add ((1/2:ℝ) • leftGen x),alpha_linear,alpha_left]
  have hm : m x = u := point_level (z := (u,t,0)) hu a p
  change alpha a p x 0 + 1/2 * m x = _
  rw [hm]
  simp [alpha,radialZ]
  ring

theorem contact_coordinates (ha : 0 < a) (p : ℝ) {q : Coord} (hq : |q.1| < 1)
    (v : Coord) : pullForm a p v q = Resonant.form q v := by
  have hlin (x y : Coord) (c : ℝ) :
      pullForm a p (x+c • y) (q.1,q.2.1,0) =
        pullForm a p x (q.1,q.2.1,0) + c * pullForm a p y (q.1,q.2.1,0) := by
    simp only [pullForm,map_add,map_smul,alpha_linear]
  have hzero : pullForm a p 0 (q.1,q.2.1,0) = 0 := by simp [pullForm,alpha,radialZ]
  have he : v = 0 + v.1 • ((1,0,0):Coord) + v.2.1 • ((0,1,0):Coord) + v.2.2 • axis := by
    ext <;> simp [axis]
  rw [independent_time ha p hq]
  conv_lhs => rw [he,hlin,hlin,hlin,hzero,turn_radial ha p _ hq,turn_angle ha p _ hq,
    pull_axis ha p (q := (q.1,q.2.1,0)) hq]
  unfold Resonant.form
  ring

end Twisted.Schedule.Spin
end

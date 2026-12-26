import FamCoframe

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! Pullback of the actual geodesic contact form to the annular coordinates. -/
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology

variable {a : ℝ}

theorem alpha_linear (a p : ℝ) (x u v : Atlas.X) (r : ℝ) :
    alpha a p x (u+r • v) = alpha a p x u + r * alpha a p x v := by
  simp [alpha,radialZ,dotProduct,Fin.sum_univ_succ]
  poly_close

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
  poly_close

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
    fin_cases i <;> simp <;> poly_close
  have he : fderiv ℝ (develop a p) (u,t,0) (0,1,0) = (1/2:ℝ) • leftGen x :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_const t u).prodMk
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ)))) rfl).unique h
  rw [pullForm,he,← zero_add ((1/2:ℝ) • leftGen x),alpha_linear,alpha_left]
  have hm : m x = u := point_level (z := (u,t,0)) hu a p
  change alpha a p x 0 + 1/2 * m x = _
  rw [hm]
  simp [alpha,radialZ]
  poly_close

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
  poly_close

end Twisted.Schedule.Spin

/-!
# Strict contact on the label sphere

The differential is specified by its action on arbitrary differentiable
curves through a label. This avoids any dependence on how a map is
extended off the sphere.
-/
namespace Twisted.Schedule.Spin
open Resonant Glide Filter Topology

theorem descent_contact {b : Cylinder} {ρ w a P : ℝ} (ha : 0 < a)
    (c : Annulus b ρ w) (hproj : c.project = point a P) (hW : c.W = zone a)
    (hm : b.clairaut = roundClairaut) {p : Choice} {F : Flow (vector p ρ w)}
    (g : Generator p ρ w (vector p ρ w) F) (t : ℝ)
    {γ : ℝ → Label} {v : Atlas.X} (hγ : HasDerivAt (fun u => (γ u).val) v 0) :
    ∃ v' : Atlas.X, HasDerivAt (fun u => (c.descend F t (γ u)).val) v' 0 ∧
      alpha a P (c.descend F t (γ 0)).val v' = alpha a P (γ 0).val v := by
  have hc : ContinuousAt (fun s => roundClairaut (γ s)) 0 :=
    (smooth_m 0).continuous.continuousAt.comp (f := fun s => (γ s).val) hγ.continuousAt
  by_cases h : roundClairaut (γ 0) ∈ zone a
  · obtain ⟨U,hsU,hU⟩ := exists_chart ha P (γ 0) h.2
    let Z := fun s => U (γ s).val
    let z := Z 0
    have hz : z.1 ∈ c.W := by
      change (U (γ 0).val).1 ∈ c.W
      rw [hW,(hU (γ 0) h.2).1]; exact h
    have hy := c.stays g hz t
    rw [hW] at hy
    have h₀ : |z.1| < 1 := by rw [hW] at hz; exact hz.2
    let l := fderiv ℝ U (γ 0).val v
    have hl : HasDerivAt Z l 0 :=
      ((hsU 1).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hG := (F.smooth_fixed (smooth_vector p c.pos w) t 1).differentiable le_rfl z
    let l' := fderiv ℝ (F.G t) z l
    have hl' : HasDerivAt (fun s => F.G t (Z s)) l' 0 :=
      hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl
    have he : ∀ᶠ s in 𝓝 (0:ℝ), roundClairaut (γ s) ∈ zone a :=
      hc.eventually ((zone_open a).mem_nhds h)
    have h₁ : (fun s => (γ s).val) =ᶠ[𝓝 0] fun s => develop a P (Z s) := by
      filter_upwards [he] with s hs
      exact congrArg Subtype.val (hU (γ s) hs.2).2.symm
    have h₂ : (fun s => (c.descend F t (γ s)).val) =ᶠ[𝓝 0]
        fun s => develop a P (F.G t (Z s)) := by
      filter_upwards [he] with s hs
      have h₃ : (U (γ s).val).1 ∈ c.W := by
        rw [hW,(hU (γ s) hs.2).1]; exact hs
      have hh := c.lift g h₃ t
      rw [hproj,(hU (γ s) hs.2).2] at hh
      exact congrArg Subtype.val hh
    have hx : DifferentiableAt ℝ (develop a P) z :=
      (smooth_point ha P h₀ 1).differentiableAt le_rfl
    have hx' : DifferentiableAt ℝ (develop a P) (F.G t z) :=
      (smooth_point ha P hy.2 1).differentiableAt le_rfl
    have hv := hγ.unique ((hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl).congr_of_eventuallyEq h₁)
    refine ⟨_,(hx'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl' rfl).congr_of_eventuallyEq h₂,?_⟩
    have ee : (γ 0).val = develop a P z := h₁.eq_of_nhds
    have ee' : (c.descend F t (γ 0)).val = develop a P (F.G t z) := h₂.eq_of_nhds
    rw [ee',ee,hv]
    change pullForm a P l' (F.G t z) = pullForm a P l z
    rw [contact_coordinates ha P hy.2,contact_coordinates ha P h₀]
    exact F.strict_contact c.pos t z l
  · have hq : ¬active ρ (roundClairaut (γ 0)) := fun ha' => h (hW ▸ c.wide _ ha')
    have hga : IsClosed {u : ℝ | active ρ u} := isClosed_Icc.preimage continuous_id.abs
    have he : ∀ᶠ s in 𝓝 (0:ℝ), ¬active ρ (roundClairaut (γ s)) :=
      hc.eventually (hga.isOpen_compl.mem_nhds hq)
    have h₁ : (fun s => (c.descend F t (γ s)).val) =ᶠ[𝓝 0] (fun s => (γ s).val) := by
      filter_upwards [he] with s hs
      exact congrArg Subtype.val (c.stationary g (by rw [hm]; exact hs) t)
    exact ⟨v,hγ.congr_of_eventuallyEq h₁,congrArg (fun x => alpha a P x v) h₁.eq_of_nhds⟩

theorem Plan.strict {n : ℕ} {u ρ C : ℝ} {p : Choice}
    (x : Plan n u ρ C p) (t : ℝ)
    {γ : ℝ → Label} {v : Atlas.X} (hγ : HasDerivAt (fun s => (γ s).val) v 0) :
    ∃ v' : Atlas.X, HasDerivAt (fun s => (x.G t (γ s)).val) v' 0 ∧
      alpha (u^2) (amplitude n) (x.G t (γ 0)).val v' =
        alpha (u^2) (amplitude n) (γ 0).val v := by
  let c := (initialSetup n x.hu x.hρ x.hs x.h).chart
  exact descent_contact (P := amplitude n) (sq_pos_of_pos x.hu) c rfl rfl rfl
    (c.contact_generator p (frequency_pos n) (c.flow p (frequency_pos n))) t hγ

/-! Strict preservation of the contact form by the second factor of
the gluing, including the meridians and equator. -/
open Glide Filter Topology
def geoF (a p : ℝ) (z : Params) := ambient a z.1 p z.2
def clockAxis : Params := (1,0)
variable {a : ℝ}

theorem F_smooth (ha : 0 < a) (p : ℝ) (n : ℕ) : ContDiff ℝ n (geoF a p) :=
  (flow_smooth ha n).comp (f:=fun z : Params => (z.1,p,z.2)) (by fun_prop)

theorem F_velocity (ha : 0 < a) (p t : ℝ) (q : Label) :
    fderiv ℝ (geoF a p) (t,q.val) clockAxis = Glide.field a p (flow a p t q).val := by
  have hd := ((F_smooth ha p 1).differentiable (by norm_num) (t,q.val)).hasFDerivAt
  exact (hd.comp_hasDerivAt (f:=fun s => (s,q.val)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))).unique (flow_deriv_at ha p t q)

def formAt (a p : ℝ) (v : Params) (z : Params) :=
  alpha a p (geoF a p z) (fderiv ℝ (geoF a p) z v)

theorem formAt_deriv (ha : 0 < a) (p : ℝ) {r : ℝ → Params} {u : Params}
    (hr : HasDerivAt r u 0) (v : Params) :
    HasDerivAt (fun s => formAt a p v (r s))
      (deriv (fun s : ℝ => alpha a p (geoF a p (r 0)+s • fderiv ℝ (geoF a p) (r 0) u)
        (fderiv ℝ (geoF a p) (r 0) v)) 0 +
       alpha a p (geoF a p (r 0)) (fderiv ℝ (fderiv ℝ (geoF a p)) (r 0) u v)) 0 := by
  have hc : ContDiffAt ℝ 2 (geoF a p) (r 0) := (F_smooth ha p 2).contDiffAt
  have hx := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hr
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hy := (ContinuousLinearMap.apply ℝ Atlas.X v).hasFDerivAt.comp_hasDerivAt 0
    (hd.hasFDerivAt.comp_hasDerivAt 0 hr)
  exact alpha_derivative ha p hx hy

variable {γ : ℝ → Label} {v : Atlas.X}

theorem vary (ha : 0 < a) (p t : ℝ) (hγ : HasDerivAt (fun s => (γ s).val) v 0) :
    HasDerivAt (fun s => (flow a p t (γ s)).val)
      (fderiv ℝ (geoF a p) (t,(γ 0).val) (0,v)) 0 :=
  ((F_smooth ha p 1).differentiable (by norm_num) (t,(γ 0).val)).hasFDerivAt.comp_hasDerivAt
    (f:=fun s => (t,(γ s).val)) 0 ((hasDerivAt_const 0 t).prodMk hγ)

theorem strict_derivative (ha : 0 < a) (p t : ℝ) (hγ : HasDerivAt (fun s => (γ s).val) v 0) :
    HasDerivAt (fun s => formAt a p (0,v) (s,(γ 0).val)) 0 t := by
  have hr : HasDerivAt (fun s : ℝ => (t+s,(γ 0).val)) clockAxis 0 :=
    ((hasDerivAt_id' 0).const_add t).prodMk (hasDerivAt_const _ _)
  have h₁ := formAt_deriv ha p hr (0,v)
  simp only [add_zero] at h₁
  have h₂ := formAt_deriv ha p ((hasDerivAt_const 0 t).prodMk hγ) clockAxis
  have he : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0]
      (fun s => formAt a p clockAxis (t,(γ s).val)) := by
    apply Eventually.of_forall
    intro s
    change 1 = formAt a p clockAxis (t,(γ s).val)
    rw [formAt,F_velocity ha]
    exact (alpha_field ha p (flow a p t (γ s))).symm
  have h₃ := (h₂.congr_of_eventuallyEq he).unique (hasDerivAt_const 0 1)
  have hc : ContDiffAt ℝ 2 (geoF a p) (t,(γ 0).val) := (F_smooth ha p 2).contDiffAt
  have hh := hc.isSymmSndFDerivAt (by simp) clockAxis (0,v)
  have hv : (flow a p t (γ 0)).val ⬝ᵥ fderiv ℝ (geoF a p) (t,(γ 0).val) (0,v) = 0 := by
    have ht := Hopf.σ₀_tangent (vary ha p t hγ) (Eventually.of_forall fun s => by
      have hs := (flow a p t (γ s)).property
      simp [Fin.sum_univ_succ,sq,← add_assoc] at hs
      unfold Hopf.σ₀
      linarith)
    simpa [Hopf.σ₀,dotProduct,Fin.sum_univ_succ,add_assoc] using ht
  have hd : dAlpha a p (geoF a p (t,(γ 0).val))
      (fderiv ℝ (geoF a p) (t,(γ 0).val) clockAxis)
      (fderiv ℝ (geoF a p) (t,(γ 0).val) (0,v)) = 0 := by
    rw [F_velocity ha]
    exact dAlpha_field ha p (flow a p t (γ 0)) _ hv
  unfold dAlpha at hd
  have h₄ : HasDerivAt (fun r => formAt a p (0,v) (t+r,(γ 0).val)) 0 (t-t) := by
    rw [sub_self]
    apply h₁.congr_deriv
    rw [hh,sub_eq_zero.mp hd]
    exact h₃
  have h₅ := h₄.comp t (h:=fun r => r-t) ((hasDerivAt_id' t).sub_const t)
  rw [zero_mul] at h₅
  apply h₅.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by simp

theorem strict_flow (ha : 0 < a) (p t : ℝ) (hγ : HasDerivAt (fun s => (γ s).val) v 0) :
    ∃ v' : Atlas.X, HasDerivAt (fun s => (flow a p t (γ s)).val) v' 0 ∧
      alpha a p (flow a p t (γ 0)).val v' = alpha a p (γ 0).val v := by
  refine ⟨_,vary ha p t hγ,?_⟩
  have ht := strict_derivative ha p (γ:=γ) (v:=v)
  have he := is_const_of_deriv_eq_zero
    (fun s => (ht s hγ).differentiableAt) (fun s => (ht s hγ).deriv) t 0
  have hz := vary ha p 0 hγ
  simp only [start] at hz
  rw [formAt,formAt,hz.unique hγ] at he
  have h0 : geoF a p (0,(γ 0).val) = (γ 0).val :=
    congrArg Subtype.val (start a p _)
  rw [h0] at he
  exact he

theorem Plan.strict_shift {n : ℕ} {u ρ C : ℝ} {p : Choice}
    (x : Plan n u ρ C p) (s t : ℝ)
    (hγ : HasDerivAt (fun r => (γ r).val) v 0) :
    ∃ v' : Atlas.X, HasDerivAt (fun r => (x.shift s t (γ r)).val) v' 0 ∧
      alpha (u^2) (amplitude n) (x.shift s t (γ 0)).val v' =
        alpha (u^2) (amplitude n) (γ 0).val v := by
  obtain ⟨w,hw,he⟩ := x.strict s hγ
  obtain ⟨z,hz,he'⟩ := strict_flow (sq_pos_of_pos x.hu) (amplitude n) t
    (γ:=fun r => x.G s (γ r)) hw
  exact ⟨z,hz,he'.trans he⟩
end Twisted.Schedule.Spin

/-! A single choice of parameters with shrinking gluing and normal shifts.
The integer frequency is fixed before either smallness threshold. -/
namespace Twisted.Schedule.Spin
open Filter Topology Glide Weighted

structure Adaptive (u ρ B : ℝ) (Q : ℕ → ℝ → Prop) where
  hu : 0 < u
  hρ : 0 < ρ
  hs : ρ < 1/4
  hd : u < ρ/2
  τ : ℕ → ℝ
  pos : ∀ n, 0 < τ n
  small : ∀ n, τ n < min 1 (tolerance n) ∧
    Normal.Small (initialSetup n hu hρ hs hd) (n+4) (tolerance n) (τ n)
  x : ∀ n, Plan n u ρ B (smallChoice (τ n) (pos n))
  large : ∀ n : ℕ, (n:ℝ) < (x n).L
  side : ∀ n, Q n (1/(x n).L)
  close : ∀ n, Close (x n).G (n+4) (tolerance n) (1/(x n).L) ∧
    Close (x n).G (n+4) (tolerance n) (-(1/(x n).L))

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop}

theorem Adaptive.converges (Y : Adaptive u ρ B Q) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Normal.Small (initialSetup n Y.hu Y.hρ Y.hs Y.hd) k ε (Y.τ n) ∧
      Close (Y.x n).G k ε (1/(Y.x n).L) ∧ Close (Y.x n).G k ε (-(1/(Y.x n).L)) := by
  filter_upwards [eventually_ge_atTop k,tol_limit.eventually (gt_mem_nhds he)] with n hn ht
  exact ⟨fun i hi q => lt_trans ((Y.small n).2 i (by omega) q) ht,
    fun i hi q => lt_trans ((Y.close n).1 i (by omega) q) ht,
    fun i hi q => lt_trans ((Y.close n).2 i (by omega) q) ht⟩

end Twisted.Schedule.Spin

/-! Extend the physical spin-coordinate change to an ambient map.
The extra variable interpolates between no rotation and full rotation. -/
namespace Twisted.Schedule.Spin.Turning
open Filter Topology End8 Glide

def cut (s : ℝ) : ℝ := s * Real.smoothTransition (4-s^2)

theorem cut_eq (s : ℝ) (hs : |s| ≤ 1) : cut s = s := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  rw [cut, Real.smoothTransition.one_of_one_le (by nlinarith),mul_one]

theorem cut_smooth : ContDiff ℝ ∞ cut :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2)))

abbrev V := ℝ × Atlas.X

def action (f : ℝ → Atlas.X → ℝ) (t : ℝ) (z : V) : V :=
  (z.1,rotateI (-(cut z.1 * f t z.2)) z.2)

variable (f : ℝ → Atlas.X → ℝ)

theorem smooth {t : ℝ} (hf : ∀ k : ℕ, ContDiff ℝ k (f t)) (k : ℕ) :
    ContDiff ℝ k (action f t) := by
  have hx : ContDiff ℝ k (fun z : V => cut z.1) :=
    (contDiff_infty.mp cut_smooth k).comp contDiff_fst
  have hy : ContDiff ℝ k (fun z : V => f t z.2) := (hf k).comp contDiff_snd
  have hz : ContDiff ℝ k (fun z : V => (-(cut z.1 * f t z.2),z.2)) :=
    (hx.mul hy).neg.prodMk contDiff_snd
  have hr := (contDiff_infty.mp rotateI_smooth k).comp hz
  have h₁ : ContDiff ℝ k (fun z : V => z.1) := contDiff_fst
  unfold action
  simp only [Function.comp_def] at hr
  exact h₁.prodMk hr

theorem joint (hf : ∀ x, ∀ k : ℕ, ContDiffAt ℝ k (Function.uncurry f) (0,x))
    (x : V) (k : ℕ) : ContDiffAt ℝ k (Function.uncurry (action f)) (0,x) := by
  have hw : ContDiffAt ℝ k (fun z : ℝ × V => (z.1,z.2.2)) (0,x) :=
    contDiffAt_fst.prodMk contDiffAt_snd.snd
  have hg : ContDiffAt ℝ k (fun z : ℝ × V => f z.1 z.2.2) (0,x) :=
    (hf x.2 k).comp (g:=Function.uncurry f) (f:=fun z : ℝ × V => (z.1,z.2.2)) (0,x) hw
  have hc : ContDiffAt ℝ k (fun z : ℝ × V => cut z.2.1) (0,x) :=
    (contDiff_infty.mp cut_smooth k).contDiffAt.comp _ contDiffAt_snd.fst
  have hz : ContDiffAt ℝ k (fun z : ℝ × V => (-(cut z.2.1 * f z.1 z.2.2),z.2.2)) (0,x) :=
    (hc.mul hg).neg.prodMk contDiffAt_snd.snd
  have hr := (contDiff_infty.mp rotateI_smooth k).comp_contDiffAt (0,x) hz
  have h₁ : ContDiffAt ℝ k (fun z : ℝ × V => z.2.1) (0,x) := contDiffAt_snd.fst
  simp only [Function.comp_def] at hr
  exact h₁.prodMk hr

def region : Set V := Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0:Atlas.X) 2

theorem compact : IsCompact region := isCompact_Icc.prod (isCompact_closedBall _ _)

theorem initial (hf : f 0 = 0) : action f 0 = id := by ext z <;> simp [action,hf,rotateI]

theorem outside
    (hf : ∀ t x, x ∉ Metric.closedBall (0:Atlas.X) 2 → f t x = 0) :
    ∀ t, ∀ x ∉ region, action f t x = x := by
  intro t x hx
  by_cases he : x.2 ∈ Metric.closedBall (0:Atlas.X) 2
  · have hn : ¬ (-2 ≤ x.1 ∧ x.1 ≤ 2) := fun ht => hx ⟨ht,he⟩
    have hu : 4-x.1^2 ≤ 0 := by
      by_contra! h
      exact hn ⟨by nlinarith [sq_nonneg (x.1+2)],by nlinarith [sq_nonneg (x.1-2)]⟩
    simp [action,cut,Real.smoothTransition.zero_of_nonpos hu,rotateI]
  · simp [action,hf t x.2 he,rotateI]

end Twisted.Schedule.Spin.Turning

/-! Radial shell extension of the signed normal shifts. This construction
is smooth at the origin and vanishes off a common compact ball. -/
namespace Twisted.Schedule.Spin.Normal
open Glide Filter Topology Real LabelExtension

variable {n : ℕ} {u : ℝ} {d : Data} (h : Setup n d u) (i : Side)

def ambient (t : ℝ) (x : Atlas.X) : ℝ :=
  shell (square x) * reprAngle h i (project (t+π/2,x))

theorem ambient_eq (t : ℝ) (q : Label) : ambient h i t q.val = shift h i t q := by
  rw [ambient,project_eq,show square q.val = 1 from q.property,shell_one,one_mul,
    reprAngle,onLabel_eq,add_sub_cancel_right]

theorem ambient_inv (t s : ℝ) (q : Label) :
    ambient h i t (d.b.φ s q).val = ambient h i t q.val := by rw [ambient_eq,ambient_eq,fixed]

theorem ambient_zero : ambient h i 0 = 0 := by
  funext x
  simp [ambient,reprAngle,project,onLabel,shift,initial]

theorem ambient_joint_at {t : ℝ} (ht : |t| < 1) (x : Atlas.X) (k : ℕ) :
    ContDiffAt ℝ k (Function.uncurry (ambient h i)) (t,x) := by
  let p := (t+π/2,x)
  have hu : regular p.1 := by
    change 0 < t+π/2 ∧ t+π/2 < π
    constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2,Real.pi_gt_three]
  by_cases hx : 0 < square x
  · have he := ((smooth_repr h i k _ (project_mem (p := p) hu hx)).comp p
      (project_smooth k p hx).contDiffWithinAt
      (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds hu hx)
    have hf : ContDiff ℝ k (fun z : ℝ × Atlas.X => shell (square z.2)) :=
      (shell.contDiff.comp (square_smooth k)).comp contDiff_snd
    exact hf.contDiffAt.mul
      (he.comp (t,x) (f := fun z : ℝ × Atlas.X => (z.1+π/2,z.2)) (by fun_prop))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [shell_vanish (p := (t,x)) hx] with y hy
    change shell (square y.2) * reprAngle h i (project (y.1+π/2,y.2)) = 0
    rw [hy,zero_mul]

theorem ambient_joint (x : Atlas.X) (k : ℕ) :
    ContDiffAt ℝ k (Function.uncurry (ambient h i)) (0,x) :=
  ambient_joint_at h i (by norm_num) x k

theorem ambient_smooth {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    ContDiff ℝ k (ambient h i t) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (ambient_joint_at h i ht x k).comp x (f := fun y => (t,y))
    (contDiffAt_const.prodMk contDiffAt_id)

theorem ambient_out (t : ℝ) (x : Atlas.X) (hx : x ∉ Metric.closedBall (0 : Atlas.X) 2) :
    ambient h i t x = 0 := by
  have hs : 4 < square x := by
    by_contra! hle
    apply hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    intro j
    rw [Real.norm_eq_abs]
    have hj : x j ^ 2 ≤ square x :=
      Finset.single_le_sum (f := fun j : Fin 4 => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j)
    nlinarith [sq_abs (x j)]
  have hz : shell (square x) = 0 := by
    apply shell.zero_of_le_dist
    rw [Real.dist_eq]
    change 1/2 ≤ |square x - 1|
    exact (by linarith : 1/2 ≤ square x - 1).trans (le_abs_self _)
  rw [ambient,hz,zero_mul]

end Twisted.Schedule.Spin.Normal

/-! A small compactly supported perturbation of the identity is
uniformly small in the norm of the first derivative. -/
namespace Twisted.Tilt
open Filter Topology

local notation "E" => ℝ × Atlas.X

private theorem tube {K : Set E} (hK : IsCompact K) (P : ℝ → E → Prop)
    (h : ∀ x ∈ K, ∀ᶠ z : ℝ × E in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, P t x := by
  let S := {z : ℝ × E | P z.1 z.2}
  have he : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior he
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton 0))] with t ht
  exact fun x hx => (show (t,x) ∈ S from interior_subset (hsub (show (t,x) ∈ U ×ˢ V from ⟨ht,hv hx⟩)))

variable {K : Set E} (F : ℝ → E → E)
  (h0 : F 0 = id)
  (hs : ∀ x, ∀ k : ℕ, ContDiffAt ℝ k (Function.uncurry F) (0,x))
  (hK : IsCompact K)
  (hout : ∀ t, ∀ x ∉ K, F t x = x)

include h0 hs hK hout in
theorem derivative_small :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, ‖fderiv ℝ (F t - id) x‖ ≤ (1/2:ℝ) := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, ‖fderiv ℝ (F t - id) x‖ ≤ (1/2:ℝ) := by
    apply tube hK
    intro x _
    let G : (ℝ × E) → E → E := fun z => F z.1 - id
    have hg : ContDiffAt ℝ 1 (Function.uncurry G) ((0,x),x) := by
      have hp : ContDiffAt ℝ 1 (fun z : (ℝ × E) × E => (z.1.1,z.2)) ((0,x),x) := by
        fun_prop
      exact ((hs x 1).comp (f := fun z : (ℝ × E) × E => (z.1.1,z.2)) ((0,x),x) hp).sub contDiffAt_snd
    have hd : ContinuousAt (fun z : ℝ × E => ‖fderiv ℝ (F z.1 - id) z.2‖) (0,x) :=
      (hg.fderiv (g := Prod.snd) (m := 0) contDiffAt_snd (by simp)).continuousAt.norm
    have he : ‖fderiv ℝ (F 0 - id) x‖ < (1/2:ℝ) := by simp [h0]
    filter_upwards [hd.eventually (gt_mem_nhds he)] with y hy using le_of_lt hy
  filter_upwards [h] with t ht
  intro x
  by_cases hx : x ∈ K
  · exact ht x hx
  have he : F t - id =ᶠ[𝓝 x] (0 : E → E) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [hout t y hy]
  rw [he.fderiv_eq]
  simp

end Twisted.Tilt

/-! A global inverse for a smooth perturbation of the identity.
    A contraction produces each preimage. The finite-dimensional inverse
    function theorem then identifies the resulting inverse locally. -/
namespace Twisted.Schedule.Spin
open Filter
open scoped NNReal

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : E → E}

theorem tilt_nonsingular (hf : Differentiable ℝ F)
    (hbound : ∀ x, ‖fderiv ℝ (F - id) x‖ ≤ (1/2:ℝ)) (x : E) :
    ∃ D : E ≃L[ℝ] E, HasFDerivAt F (D : E →L[ℝ] E) x := by
  let D := fderiv ℝ F x
  have hi : LinearMap.ker D.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change fderiv ℝ F x v = 0 at hv
    have h := ((fderiv ℝ (F - id) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg v))
    rw [fderiv_sub (hf x) (differentiableAt_id),fderiv_id,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,hv,zero_sub,norm_neg] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  have hs := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp hi)
  exact ⟨ContinuousLinearEquiv.ofBijective D hi (LinearMap.range_eq_top.mpr hs),
    (hf x).hasFDerivAt⟩

theorem tilt_inverse_general (hf : ∀ k : ℕ, ContDiff ℝ k F)
    (hbound : ∀ x, ‖fderiv ℝ (F - id) x‖ ≤ (1/2:ℝ)) :
    ∃ G, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      ∀ k : ℕ, ContDiff ℝ k G := by
  have hd : Differentiable ℝ F := (hf 1).differentiable (by simp)
  have hl : LipschitzWith (1/2:ℝ≥0) (F - id) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hd.sub differentiable_id)
    intro x
    apply NNReal.coe_le_coe.mp
    simpa using hbound x
  let T := fun (y x : E) => y - ((F - id : E → E) x)
  have hc (y : E) : ContractingWith (1/2:ℝ≥0) (T y) := by
    refine ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro u v
    unfold T
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hl.norm_sub_le u v
  let G := fun y => ContractingWith.fixedPoint (T y) (hc y)
  have hL : Function.LeftInverse G F := by
    intro x
    exact ((hc (F x)).fixedPoint_unique (x:=x)
      (by change F x - (F x - x) = x; abel)).symm
  have hR : Function.RightInverse G F := by
    intro y
    have h := (hc y).fixedPoint_isFixedPt
    change y - (F (G y) - G y) = G y at h
    calc
      F (G y) = y - (y - (F (G y) - G y)) + G y := by abel
      _ = y := by rw [h]; abel
  refine ⟨G,hL,hR,?_⟩
  intro n
  rw [contDiff_iff_contDiffAt]
  intro y
  suffices ∀ x, ContDiffAt ℝ (↑(n+1:ℕ)) G (F x) by
    exact ((hR y) ▸ this (G y) : ContDiffAt ℝ (↑(n+1:ℕ)) G y).of_le
      (by exact_mod_cast Nat.le_succ n)
  intro x
  obtain ⟨D,hD⟩ := tilt_nonsingular hd hbound x
  have h := (hf (n+1)).contDiffAt (x:=x)
  have hn : (1 : WithTop ℕ∞) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  apply (h.to_localInverse hD hn).congr_of_eventuallyEq
  filter_upwards [(h.hasStrictFDerivAt' hD hn).eventually_right_inverse] with z hz
  exact (congrArg G hz).symm.trans (hL _)

end

theorem tilt_inverse {F : ℝ × Atlas.X → ℝ × Atlas.X}
    (hf : ∀ k : ℕ, ContDiff ℝ k F)
    (hbound : ∀ x, ‖fderiv ℝ (F - id) x‖ ≤ (1/2:ℝ)) :
    ∃ G, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      ∀ k : ℕ, ContDiff ℝ k G :=
  tilt_inverse_general hf hbound

end Twisted.Schedule.Spin

namespace Twisted.Glide
open Hopf.AngularCharts

structure TiltFamily (h : Atlas.X → ℝ) where
  map : ℝ → Label ≃ Label
  eq : ∀ t, |t| ≤ 1 → ∀ q, map t q = End8.spinI (-(t*h q.val)) q
  forward : ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → SmoothForward (fun t => map (r t))
  inverse : ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → SmoothInverse (fun t => map (r t))

/-!
# Restriction of an ambient normal rotation to the spin sphere

Both directions preserve the parameter and squared norm. A smooth
extension in the parameter lets the two endpoint rotations be used
at any smooth radial schedule.
-/
open Hopf.AngularCharts End8

def ambientTilt (c : ℝ → ℝ) (l : Atlas.X → ℝ) (z : ℝ × Atlas.X) :=
  (z.1,rotateI (-(c z.1 * l z.2)) z.2)

namespace TiltFamily
variable {l : Atlas.X → ℝ} {c : ℝ → ℝ}

theorem inverse_parameter {G : ℝ × Atlas.X → ℝ × Atlas.X}
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) (x : Atlas.X) :
    (G (t,x)).1 = t := congrArg Prod.fst (hj (t,x))

theorem inverse_value {G : ℝ × Atlas.X → ℝ × Atlas.X}
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) (x : Atlas.X) :
    rotateI (-(c t * l (G (t,x)).2)) (G (t,x)).2 = x := by
  have h := congrArg Prod.snd (hj (t,x))
  simp only [ambientTilt,inverse_parameter hj] at h
  exact h

theorem inverse_norm {G : ℝ × Atlas.X → ℝ × Atlas.X}
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) (x : Atlas.X) :
    (∑ i, (G (t,x)).2 i ^ 2) = ∑ i, x i ^ 2 := by
  rw [← rotateI_sq (-(c t * l (G (t,x)).2)), inverse_value hj]

def restriction (G : ℝ × Atlas.X → ℝ × Atlas.X)
    (hi : Function.LeftInverse G (ambientTilt c l))
    (hj : Function.RightInverse G (ambientTilt c l)) (t : ℝ) : Label ≃ Label where
  toFun := fun q => spinI (-(c t*l q.val)) q
  invFun := fun q => ⟨(G (t,q.val)).2,(inverse_norm hj t q.val).trans q.property⟩
  left_inv := fun q => Subtype.ext (congrArg Prod.snd (hi (t,q.val)))
  right_inv := fun q => Subtype.ext (inverse_value hj t q.val)

theorem forward_smooth (hl : ∀ q : Label, ContDiffAt ℝ ∞ l q.val)
    (hc : ContDiff ℝ ∞ c) (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiffOn ℝ n (onSphere (fun t q => rotateI (-(c (r t)*l q.val)) q.val))
      LabelExtension.regularLabels := by
  have hL : ContDiffOn ℝ n (fun z : ℝ × Atlas.X => l z.2)
      LabelExtension.regularLabels := by
    intro z hz
    let q : Label := ⟨z.2,hz.2⟩
    exact ((contDiffAt_infty.mp (hl q) n).comp z contDiffAt_snd).contDiffWithinAt
  have hc' : ContDiff ℝ n (fun z : ℝ × Atlas.X => c (r z.1)) :=
    (contDiff_infty.mp (hc.comp hr) n).comp contDiff_fst
  have hA := ((hc'.contDiffOn.mul hL).neg.prodMk contDiff_snd.contDiffOn)
  refine ((contDiff_infty.mp rotateI_smooth n).comp_contDiffOn hA).congr ?_
  exact fun z hz => onSphere_eq _ z.1 (⟨z.2,hz.2⟩ : Label)

theorem backward_smooth (G : ℝ × Atlas.X → ℝ × Atlas.X) (hg : ∀ k : ℕ, ContDiff ℝ k G)
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiffOn ℝ n (onSphere (fun t q => (G (r t,q.val)).2))
      LabelExtension.regularLabels := by
  have h : ContDiff ℝ n (fun z : ℝ × Atlas.X => (G (r z.1,z.2)).2) :=
    ((hg n).comp (((contDiff_infty.mp hr n).comp contDiff_fst).prodMk contDiff_snd)).snd
  refine h.contDiffOn.congr ?_
  exact fun z hz => onSphere_eq _ z.1 (⟨z.2,hz.2⟩ : Label)

def ofInverse (hl : ∀ q : Label, ContDiffAt ℝ ∞ l q.val)
    (hc : ContDiff ℝ ∞ c) (he : ∀ t, |t| ≤ 1 → c t = t)
    (G : ℝ × Atlas.X → ℝ × Atlas.X)
    (hi : Function.LeftInverse G (ambientTilt c l))
    (hj : Function.RightInverse G (ambientTilt c l))
    (hg : ∀ k : ℕ, ContDiff ℝ k G) : TiltFamily l where
  map := restriction G hi hj
  eq := fun t ht q => by
    change spinI (-(c t * l q.val)) q = _
    rw [he t ht]
  forward := forward_smooth hl hc
  inverse := backward_smooth G hg

end TiltFamily
end Twisted.Glide

/-! Smooth global invertibility for the two actual signed angular changes.
The quantifier in the smallness condition is inside the frequency choice. -/
namespace Twisted.Schedule.Spin.Normal
open Filter Topology Glide Turning
variable {n : ℕ} {u ρ : ℝ} {d : Data}

theorem angular_change (h : Setup n d u) (i : Side) :
    ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (TiltFamily (ambient h i t)) := by
  let f := ambient h i
  have hd := Tilt.derivative_small (action f) (Turning.initial f (ambient_zero h i))
    (Turning.joint f (ambient_joint h i)) compact (outside f (ambient_out h i))
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), |t| < 1 :=
    (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hd,hp] with t ht h₁
  have hs := ambient_smooth h i h₁
  obtain ⟨G,hG,hG',hg⟩ := tilt_inverse (Turning.smooth f hs) ht
  exact ⟨TiltFamily.ofInverse (l := f t) (c := cut)
    (fun _ => (contDiff_infty.mpr hs).contDiffAt) cut_smooth cut_eq G hG hG' hg⟩

def Both (h : Setup n d u) (t : ℝ) : Prop :=
  ∀ i, Nonempty (TiltFamily (ambient h i t))

theorem changes (h : Setup n d u) : ∀ᶠ t in 𝓝 (0:ℝ), Both h t := by
  filter_upwards [angular_change h .minus,angular_change h .plus] with t hm hp i
  cases i
  · exact hm
  · exact hp

end Twisted.Schedule.Spin.Normal

/-! The limiting graph polynomial in the five transverse coordinates.
Only four coordinates are free at first order on the Grassmannian.
The unused fifth coefficient may be any strictly positive number. -/
namespace Twisted.Weighted.Probe
open ScaledBlocks Geo PolarCalculation

def pair (i j : Fin 5) : Quadratic where
  toFun v := v i • (LinearMap.proj j : Vec →ₗ[ℝ] ℝ)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [mul_smul]

def polar (t b : ℝ) : Quadratic :=
  rad₁ t • pair 0 0 + ang₁ t • pair 1 1 - off₁ t • (pair 0 1 + pair 1 0) +
  rad₂ t • pair 4 4 + ang₂ t • pair 2 2 - off₂ t • (pair 4 2 + pair 2 4) +
  b • pair 3 3

theorem polar_apply (t b : ℝ) (x y : Vec) :
    polar t b x y =
      rad₁ t*(x 0*y 0) + ang₁ t*(x 1*y 1) - off₁ t*(x 0*y 1+x 1*y 0) +
      rad₂ t*(x 4*y 4) + ang₂ t*(x 2*y 2) - off₂ t*(x 4*y 2+x 2*y 4) +
      b*(x 3*y 3) := by simp [polar,pair,mul_add]

theorem polar_symm (t b : ℝ) (x y : Vec) : polar t b x y = polar t b y x := by
  rw [polar_apply,polar_apply]; poly_close

theorem polar_pd {t b : ℝ} (ht : regular t) (hb : 0 < b) (v : Vec) (hv : v ≠ 0) :
    0 < polar t b v v := by
  have h := leading_pos t ht 0 0 0 0 0 (graphMin t 0 0 0 0 0 - 1) b
    (sub_lt_self _ one_pos) hb 0 (-v 2) (v 1) (v 0) (v 4) (v 3) (by
      rintro ⟨_,h₂,h₁,h₀,h₄,h₃⟩
      apply hv
      have h₂' := neg_eq_zero.mp h₂
      funext i
      fin_cases i <;> simp [h₀,h₁,h₂',h₃,h₄])
  rw [polar_apply,off₁,off₂]
  unfold leading at h
  linarith only [h]

def entries (e₁ e₂ g₁ g₂ : ℝ) : Six → Six → ℝ :=
  let l : Six → ℝ := ![-e₁,g₂,-g₁,0,-e₂,0]
  fun i j => if i = 5 then l j else if j = 5 then l i else 0

def reference (t b k e₁ e₂ g₁ g₂ : ℝ) : Probe :=
  ⟨polar t b,entries e₁ e₂ g₁ g₂,k⟩

theorem eval_reference (t b k e₁ e₂ g₁ g₂ : ℝ) (v : Vec) (hv : v 3 = 0) :
    k + polar t b v v + 2*mixedRow (entries e₁ e₂ g₁ g₂) v =
      graphJet t k e₁ e₂ g₁ g₂ (-v 2) (v 1) (v 0) (v 4) := by
  simp [polar_apply,mixedRow_apply,Fin.sum_univ_succ,entries,hv,off₁,off₂,graphJet]
  poly_close

theorem reference_value {t b : ℝ} (ht : regular t) (hb : 0 < b) (k e₁ e₂ g₁ g₂ : ℝ) :
    (reference t b k e₁ e₂ g₁ g₂).value = graphMin t k e₁ e₂ g₁ g₂ := by
  have hl := (reference t b k e₁ e₂ g₁ g₂).exact_value (polar_pd ht hb) (polar_symm t b)
  obtain ⟨lower,ξ₁,ξ₂,η₁,η₂,he⟩ := graph_minimum t ht k e₁ e₂ g₁ g₂
  apply le_antisymm
  · let v : Vec := ![η₁,ξ₂,-ξ₁,0,η₂]
    apply hl.2
    refine ⟨v,rfl,?_⟩
    change _ = k + polar t b v v + 2*mixedRow (entries e₁ e₂ g₁ g₂) v
    rw [eval_reference _ _ _ _ _ _ _ _ (by rfl)]
    simpa [v] using he.symm
  · obtain ⟨v,hv,he'⟩ := hl.1
    rw [he']
    change _ ≤ k + polar t b v v + 2*mixedRow (entries e₁ e₂ g₁ g₂) v
    rw [eval_reference _ _ _ _ _ _ _ _ hv]
    exact lower _ _ _ _

def actualReference (δ b : ℝ) {t : ℝ} (ht : regular t) (q : Label) : Probe :=
  reference t b (areaTerm ht q (physical δ)) (E1 ht q (physical δ))
    (E2 ht q (physical δ)) (G1 ht q (physical δ)) (G2 ht q (physical δ))

theorem actual_minimum {b t : ℝ} (δ : ℝ) (hb : 0 < b) (ht : regular t) (q : Label) :
    (actualReference δ b ht q).value = geometricQ δ t q := by
  rw [geometricQ_eq,coefficient_eq,geomQ_eq δ ht]
  exact reference_value ht hb _ _ _ _ _

end Twisted.Weighted.Probe

/-! Pointwise convergence of slope polynomials implies convergence of
minima without controlling the unused entries of a curvature operator. -/
namespace Twisted.Weighted
open ScaledBlocks Filter Topology

structure Graph where
  p : Probe
  symm : ∀ v w, p.B v w = p.B w v
  pd : p.definite

namespace Graph

def poly (g : Graph) (v : schurSpace) :=
  g.p.fixed + g.p.B v.val v.val + 2 * mixedRow g.p.H v.val

instance : TopologicalSpace Graph := TopologicalSpace.induced poly inferInstance

theorem continuous_poly (v : schurSpace) : Continuous (fun g => poly g v) :=
  continuous_pi_iff.mp (show Continuous poly from continuous_induced_dom) v

theorem fixed : Continuous (fun g : Graph => g.p.fixed) := by
  simpa [poly] using continuous_poly 0

theorem row (v : schurSpace) :
    Continuous (fun g : Graph => mixedRow g.p.H v.val) := by
  convert ((continuous_poly v).sub (continuous_poly (-v))).div_const 4 using 1
  funext g
  simp [poly]
  poly_close

theorem bilinear (v w : schurSpace) : Continuous (fun g : Graph => g.p.B v.val w.val) := by
  convert ((((continuous_poly (v+w)).sub (continuous_poly v)).sub
    (continuous_poly w)).add fixed).div_const 2 using 1
  funext g
  simp only [poly,Submodule.coe_add,map_add,LinearMap.add_apply,g.symm w.val v.val]
  poly_close

local instance schurDualNorm : NormedAddCommGroup SchurDual := inferInstance
local instance schurDualSpace : NormedSpace ℝ SchurDual := inferInstance
local instance schurOpNorm : NormedAddCommGroup (schurSpace →L[ℝ] SchurDual) := inferInstance
local instance schurOpSpace : NormedSpace ℝ (schurSpace →L[ℝ] SchurDual) := inferInstance
local instance schurInvNorm : NormedAddCommGroup (SchurDual →L[ℝ] schurSpace) := inferInstance
local instance schurInvSpace : NormedSpace ℝ (SchurDual →L[ℝ] schurSpace) := inferInstance

theorem inverse (g : Graph) :
    ContinuousAt ContinuousLinearMap.inverse (schurOperator g.p.B) := by
  let e : schurSpace ≃L[ℝ] SchurDual :=
    LinearEquiv.toContinuousLinearEquiv (𝕜:=ℝ) (E:=schurSpace) (F:=SchurDual)
      ((LinearEquiv.ofBijective (schurMap g.p.B) (schur_bijective g.pd)).trans
        (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=schurSpace) (F':=ℝ)))
  have he : schurOperator g.p.B = (e : schurSpace →L[ℝ] SchurDual) := by ext; rfl
  rw [he]
  exact (contDiffAt_map_inverse (n:=0) e).continuousAt

theorem minimum_continuous : Continuous (fun g : Graph => g.p.value) := by
  have hB : Continuous (fun g : Graph => schurOperator g.p.B) :=
    continuous_clm_apply.mpr (fun v => continuous_clm_apply.mpr (bilinear v))
  have hL : Continuous (fun g : Graph => schurRight (mixedRow g.p.H)) :=
    continuous_clm_apply.mpr row
  have hI : Continuous (fun g : Graph => (schurOperator g.p.B).inverse) :=
    continuous_iff_continuousAt.mpr fun g => (inverse g).comp
      (f:=fun r : Graph => schurOperator r.p.B) hB.continuousAt
  exact fixed.sub (hL.clm_apply (hI.clm_apply hL))

theorem tendsto {I : Type*} {l : Filter I} {f : I → Graph} {g : Graph}
    (h : ∀ v : schurSpace, Tendsto (fun i => (f i).poly v) l (𝓝 (g.poly v))) :
    Tendsto (fun i => (f i).p.value) l (𝓝 g.p.value) := by
  have hh : Tendsto f l (𝓝 g) := by
    rw [nhds_induced,tendsto_comap_iff]
    exact tendsto_pi_nhds.mpr h
  exact (minimum_continuous.tendsto g).comp hh
end Graph
end Twisted.Weighted

/-! Pointwise convergence before minimizing. The collar estimate enters
only at the later integration step. -/
namespace Twisted.Weighted.Graph
open Geo First9 Topology Filter

def ref (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) : Graph :=
  ⟨Probe.actualReference δ 1 ht q,Probe.polar_symm _ _,Probe.polar_pd ht zero_lt_one⟩

theorem at_reference (δ : ℝ) {t : ℝ} (ht : regular t) (q : Label) (v : schurSpace) :
    (ref δ ht q).poly v = physicalJet δ ht q (-v.val 2) (v.val 1) (v.val 0) (v.val 4) :=
  Probe.eval_reference t 1 _ _ _ _ _ v.val v.property

end Twisted.Weighted.Graph

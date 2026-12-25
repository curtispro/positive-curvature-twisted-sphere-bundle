import FamBandGeodesic
/-! Strict preservation of the contact form by the second factor of
the gluing, including the meridians and equator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Schedule.Spin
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
end

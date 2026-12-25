import FamRealMetricFlat

/-! Bilinear form in the nonround atlas. The right two covectors
    are pulled through the complete contact gluing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide Background Filter Topology
open scoped ContDiff
open FamCollar (χ χ_smooth)
abbrev Line := Params →ₗ[ℝ] ℝ
abbrev Form := Params →ₗ[ℝ] Line
private def square (f : Line) : Form where
  toFun v := f v • f
  map_add' u v := by rw [map_add,add_smul]
  map_smul' c u := by simp [mul_smul]

variable {a p ε b : ℝ}

def gamma (a p : ℝ) (l : X → ℝ) (x : X) : Line where
  toFun v := vert a p l x v.2
  map_add' u v := by
    simp [vert,omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]
    ring
  map_smul' s u := (forms_smul a p x u.2 l s).2.2

def forward (G : Gluing a p) (x : X) : Params →ₗ[ℝ] Params where
  toFun v := (v.1,fderiv ℝ G.R x v.2)
  map_add' u v := by simp
  map_smul' s u := by simp

def tran (G : Gluing a p) (x : X) : Line :=
  (Mix.J a p (0,G.R x)).comp (forward G x)

def vertical (G : Gluing a p) (x : X) : Line :=
  (gamma a p G.r (G.R x)).comp (forward G x)

def coeff (ε b t : ℝ) := 1 - defect t * χ ε b t

def forms (G : Gluing a p) (ε b : ℝ) (z : Params) : Form :=
  square (Mix.T a p z) + square (Mix.K a p z) +
  (1-ramp z.1) • (coeff ε b z.1 • square (Mix.J a p z) +
    fSquared z.1 • square (gamma a p G.l z.2)) +
  ramp z.1 • (coeff ε b (Real.pi-z.1) • square (tran G z.2) +
    fSquared (Real.pi-z.1) • square (vertical G z.2))

theorem forms_apply (G : Gluing a p) (ε b : ℝ) (z u v : Params) :
    forms G ε b z u v =
    u.1 * v.1 + alpha a p z.2 u.2 * alpha a p z.2 v.2 +
    (1-ramp z.1) * (coeff ε b z.1 * (beta a p z.2 u.2 * beta a p z.2 v.2) +
      fSquared z.1 * (vert a p G.l z.2 u.2 * vert a p G.l z.2 v.2)) +
    ramp z.1 * (coeff ε b (Real.pi-z.1) *
      (beta a p (G.R z.2) (fderiv ℝ G.R z.2 u.2) *
       beta a p (G.R z.2) (fderiv ℝ G.R z.2 v.2)) +
      fSquared (Real.pi-z.1) *
      (vert a p G.r (G.R z.2) (fderiv ℝ G.R z.2 u.2) *
       vert a p G.r (G.R z.2) (fderiv ℝ G.R z.2 v.2))) := rfl

theorem forms_symm (G : Gluing a p) (ε b : ℝ) (z u v : Params) :
    forms G ε b z u v = forms G ε b z v u := by
  rw [forms_apply,forms_apply]; ring

theorem forms_T (G : Gluing a p) (ε b t : ℝ) (q : Label) (v : Params) :
    forms G ε b (t,q.val) (1,0) v = v.1 := by
  simp [forms_apply,alpha,beta,vert,omega,Coframe.i,Coframe.j,Coframe.k,radialZ]

theorem forms_X (ha : 0 < a) (G : Gluing a p) (ε b t : ℝ) (q : Label) (v : Params) :
    forms G ε b (t,q.val) (0,field a p q.val) v = alpha a p q.val v.2 := by
  simp [forms_apply,G.restrict,G.field_map ha,alpha_field ha,beta_field,vert,omega_field,
    flow_invariant_deriv ha (G.leftSmooth 1) G.leftInv,
    flow_invariant_deriv ha (G.rightSmooth 1) G.rightInv]

theorem forms_squared (G : Gluing a p) (ε b : ℝ) {t : ℝ} (ht : regular t)
    (q : Label) (v : Params) :
    forms G ε b (t,q.val) v v =
      squared (flatten Profile.psi ε b) ramp t (G.components q v) := by
  have hr := Gauge9.reflected_regular ht
  simp only [forms_apply,G.restrict,squared,orbit,Gluing.components,coeff,χ,
    Profile.extend_pos _ _ _ ht.1,Profile.extend_pos _ _ _ hr.1]
  ring

theorem f_smooth : ContDiff ℝ ∞ fSquared := by
  unfold fSquared
  fun_prop (disch := intro x; positivity)

theorem coeff_smooth (hε : 0 < ε) (hb : 0 < b) :
    ContDiff ℝ ∞ (coeff ε b) :=
  contDiff_const.sub ((contDiff_const.sub
    (f_smooth.comp (contDiff_const.sub contDiff_id))).mul (χ_smooth hε hb))

theorem forms_smooth (ha : 0 < a) (G : Gluing a p) (hε : 0 < ε) (hb : 0 < b) :
    ContDiff ℝ ∞ (fun z : Mix.Args => forms G ε b z.1 z.2.1 z.2.2) := by
  have hK : ContDiff ℝ ∞ (fun r : ℝ × X × X => alpha a r.1 r.2.1 r.2.2) :=
    contDiff_infty.mpr (smooth_alpha ha)
  have hJ : ContDiff ℝ ∞ (fun r : ℝ × X × X => beta a r.1 r.2.1 r.2.2) :=
    contDiff_infty.mpr (smooth_beta ha)
  have ho : ContDiff ℝ ∞ (fun r : ℝ × X × X => omega a r.1 r.2.1 r.2.2) :=
    contDiff_infty.mpr (smooth_omega ha)
  have hL := (contDiff_infty.mpr G.leftSmooth).fderiv_right (m:=∞) (by simp)
  have hR := (contDiff_infty.mpr G.rightSmooth).fderiv_right (m:=∞) (by simp)
  have hP := contDiff_infty.mpr G.mapSmooth
  have hD := hP.fderiv_right (m:=∞) (by simp)
  have f := f_smooth
  have g := coeff_smooth hε hb
  have h := ramp_smooth
  have k := hK.comp (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  have j := hJ.comp (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  have i := ho.comp (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  simp only [Function.comp_def] at k j i
  simp only [forms_apply,vert]
  fun_prop

end Twisted.Metric10
end


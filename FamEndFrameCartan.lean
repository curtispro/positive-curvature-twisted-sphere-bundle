import FamEndFrameExterior

/-! Cartan equations for the three one-forms, including the exact
normal tilt correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide
open scoped ContDiff
variable {a : ℝ} (ha : 0 < a) (p : ℝ) {L : X → ℝ} (hl : ContDiff ℝ ∞ L)

def contact : One where
  f := alpha a p
  add := by intro x y v; simp [alpha,dotProduct_add,radialZ]; ring
  mul := by intro x y t; simp [alpha,dotProduct_smul,radialZ]; ring
  diff := ((smooth_alpha ha 1).comp (f:=fun z : X × X => (p,z))
    (contDiff_const.prodMk contDiff_id)).differentiable le_rfl

def transverse : One where
  f := beta a p
  add := by intro x y v; simp [beta,dotProduct_add,radialZ]; ring
  mul := by intro x y t; simp [beta,dotProduct_smul,radialZ]; ring
  diff := ((smooth_beta ha 1).comp (f:=fun z : X × X => (p,z))
    (contDiff_const.prodMk contDiff_id)).differentiable le_rfl

def connection : One where
  f := omega a p
  add := by intro x y v; simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]; ring
  mul := by intro x y t; simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_smul]; ring
  diff := ((smooth_omega ha 1).comp (f:=fun z : X × X => (p,z))
    (contDiff_const.prodMk contDiff_id)).differentiable le_rfl

def tilted : One where
  f := vert a p L
  add := by intro x y v; simp [vert,omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]; ring
  mul := by intro x y t; exact (forms_smul a p x y L t).2.2
  diff := by
    have hd := (hl.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
    have h : Differentiable ℝ (fun z : X × X => fderiv ℝ L z.1 z.2) :=
      (hd.comp (f:=Prod.fst) differentiable_fst).clm_apply (u:=Prod.snd) differentiable_snd
    have hw : ContDiff ℝ 1 (fun z : X × X => omega a p z.1 z.2) :=
      (smooth_omega ha 1).comp (f:=fun z : X × X => (p,z)) (contDiff_const.prodMk contDiff_id)
    exact ((hw.div_const 2).differentiable le_rfl).add h

include ha hl in
theorem tilted_deriv (x u v : X) :
    deriv (fun s : ℝ => vert a p L (x + s • u) v) 0 =
      deriv (fun s : ℝ => omega a p (x + s • u) v) 0 / 2 +
      fderiv ℝ (fderiv ℝ L) x u v := by
  have h : HasDerivAt (fun s : ℝ => x+s • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have hw := ((connection ha p).diff _).hasFDerivAt.comp_hasDerivAt 0
    (h.prodMk (hasDerivAt_const _ v))
  have hd := ((hl.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h
  have he := (hw.div_const 2).add (hd.clm_apply (hasDerivAt_const _ v))
  have hm := he.deriv
  simp only [map_zero,add_zero,zero_smul,Function.comp_def] at hm
  exact hm.trans (by rw [One.position];rfl)

theorem tilted_eq (x u v : X) :
    (tilted ha p hl).exterior x u v = dOmega a p x u v / 2 := by
  change deriv (fun s : ℝ => vert a p L (x + s • u) v) 0 -
    deriv (fun s : ℝ => vert a p L (x + s • v) u) 0 = _
  rw [tilted_deriv ha p hl,tilted_deriv ha p hl,(contDiff_infty.mp hl 2).contDiffAt.isSymmSndFDerivAt
    (x:=x) (by norm_num) u v,dOmega]
  ring

theorem dir_const {G : Fields} {x : X} {f : X → ℝ} {a : ℝ}
    (h : ∀ᶠ z in 𝓝 x, f z = a) (i : I4) : dir G i f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => a := h
  unfold dir
  rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

theorem One.constant (w : One) {F : Fields} {Q : X → X} {x : X}
    (hf : ∀ i, DifferentiableAt ℝ (F i) x) (hQ : ContDiffAt ℝ 2 Q x)
    (u : I4 → ℝ)
    (hw : ∀ᶠ z in 𝓝 x, ∀ i, w.f (Q z) (dir F i Q z) = u i) (i j : I4) :
    w.f (Q x) (fderiv ℝ Q x (comm F i j x)) =
      -w.exterior (Q x) (dir F i Q x) (dir F j Q x) := by
  have h := w.formula hf hQ i j
  have hz (i j : I4) :
      dir F i (fun z => w.f (Q z) (dir F j Q z)) x = 0 :=
    dir_const (a:=u j) (hw.mono fun _ h => h j) i
  rw [hz,hz] at h
  linarith only [h]

end Twisted.EndFrame
end

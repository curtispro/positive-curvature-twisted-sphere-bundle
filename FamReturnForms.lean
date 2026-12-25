import FamReturnDual
import FamCartan
import StepVariation

/-! The explicit angular forms of Sections 2, 8, and 9, applied to both
    distinguished chart velocities. The normal quarter turn is computed
    on the original end tensors before the variable angle is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Glide
open Return7 End8 Kernel9 Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
    (hf : SmoothForward A) (hi : SmoothInverse A)

/-- A change of pole angle and an angular map in the common spin label.
    The conditions refer to the flow, not its linearization. -/
structure Gluing (a p : ℝ) where
  l : Atlas.X → ℝ
  r : Atlas.X → ℝ
  Q : Label → Label
  R : Atlas.X → Atlas.X
  leftSmooth : ∀ n : ℕ, ContDiff ℝ n l
  rightSmooth : ∀ n : ℕ, ContDiff ℝ n r
  mapSmooth : ∀ n : ℕ, ContDiff ℝ n R
  restrict : ∀ q : Label, R q.val = (Q q).val
  leftInv : ∀ t q, l (flow a p t q).val = l q.val
  rightInv : ∀ t q, r (flow a p t q).val = r q.val
  commutes : ∀ t q, Q (flow a p t q) = flow a p t (Q q)

variable {p} (G : Gluing a p)

include ha in
theorem flow_invariant_deriv {h : Atlas.X → ℝ} (hs : ContDiff ℝ 1 h)
    (hi : ∀ s q, h (flow a p s q).val = h q.val) (q : Label) :
    fderiv ℝ h q.val (field a p q.val) = 0 := by
  have hd := ((hs.differentiable le_rfl q.val).hasFDerivAt)
  have hh : HasFDerivAt h (fderiv ℝ h q.val) (flow a p 0 q).val := by rw [start]; exact hd
  have hx := hh.comp_hasDerivAt 0 (flow_deriv ha p q)
  simp only [Function.comp_def,hi] at hx
  exact hx.unique (hasDerivAt_const _ _)

include ha in
theorem Gluing.field_map (q : Label) :
    fderiv ℝ G.R q.val (field a p q.val) = field a p (G.Q q).val := by
  have hh : HasFDerivAt G.R (fderiv ℝ G.R q.val) (flow a p 0 q).val := by
    rw [start]; exact ((G.mapSmooth 1).differentiable (by simp) q.val).hasFDerivAt
  have hx := hh.comp_hasDerivAt 0 (flow_deriv ha p q)
  simp only [Function.comp_def,G.restrict,G.commutes] at hx
  exact hx.unique (flow_deriv ha p (G.Q q))

def vert (a p : ℝ) (u : Atlas.X → ℝ) (x v : Atlas.X) :=
  omega a p x v / 2 + fderiv ℝ u x v

def Gluing.components (q : Label) (v : ℝ × Atlas.X) : Background.Components :=
  let w := fderiv ℝ G.R q.val v.2
  ⟨v.1,alpha a p q.val v.2,beta a p q.val v.2,vert a p G.l q.val v.2,
    beta a p (G.Q q).val w,vert a p G.r (G.Q q).val w⟩

theorem forms_smul (a p : ℝ) (x v : Atlas.X) (u : Atlas.X → ℝ) (s : ℝ) :
    alpha a p x (s • v) = s * alpha a p x v ∧
    beta a p x (s • v) = s * beta a p x v ∧
    vert a p u x (s • v) = s * vert a p u x v := by
  simp only [alpha,beta,vert,omega,Coframe.i,Coframe.j,Coframe.k,radialZ,
    dotProduct_smul,Pi.smul_apply,map_smul,smul_eq_mul]
  exact ⟨by ring,by ring,by ring⟩

include ha in
theorem Gluing.flat_components (q : Label) (u v : ℝ) :
    G.components q (u,v • field a p q.val) = ⟨u,v,0,0,0,0⟩ := by
  have h₁ := forms_smul a p q.val (field a p q.val) G.l v
  have h₂ := forms_smul a p (G.Q q).val (field a p (G.Q q).val) G.r v
  have hl := flow_invariant_deriv ha (G.leftSmooth 1) G.leftInv q
  have hr := flow_invariant_deriv ha (G.rightSmooth 1) G.rightInv (G.Q q)
  simp only [components,map_smul,G.field_map ha,h₁.1,h₁.2.1,h₁.2.2,h₂.2.1,h₂.2.2,
    alpha_field ha,beta_field]
  simp [vert,omega_field,hl,hr]

include ha hf hi in
theorem Gluing.flatPair {t : ℝ} (ht : regular t) (q : Label) (u v : ℝ) :
    G.components q (pull A t q (u • (cylinder ha p hf hi).T t q +
      v • (cylinder ha p hf hi).X t q)) = ⟨u,v,0,0,0,0⟩ := by
  rw [read_pair ha p hf hi ht,G.flat_components ha]

def Gluing.orbitSquare (χ mix : ℝ → ℝ) (t : ℝ) (q : Label) (v : Atlas.X) :=
  Background.squared χ mix t (G.components q (0,v))

theorem Gluing.orbitZero (χ mix : ℝ → ℝ) (t : ℝ) (q : Label) :
    G.orbitSquare χ mix t q 0 = 0 := by
  simp [orbitSquare,Background.squared,Background.orbit,components,
    alpha,beta,vert,omega,Coframe.i,Coframe.j,Coframe.k,radialZ]

theorem Gluing.orbitSplit (χ mix : ℝ → ℝ) (t : ℝ) (q : Label) (v : ℝ × Atlas.X) :
    Background.squared χ mix t (G.components q v) = v.1^2 + G.orbitSquare χ mix t q v.2 := by
  simp only [Background.squared,orbitSquare,components]
  ring

include ha hf hi in
theorem Gluing.dual {g gi : Atlas.Tensor} (hg : Atlas.IsMetric g gi)
    (χ mix : ℝ → ℝ) (h : ∀ t q, regular t → ∀ u,
      Atlas.eval g ((cylinder ha p hf hi).chart t q) ((cylinder ha p hf hi).point t q) u u =
      Background.squared χ mix t (G.components q (pull A t q u))) :
    Return7.Dual (cylinder ha p hf hi) g :=
  dual_from_squares ha p hf hi hg (G.orbitZero χ mix) (fun t q ht u =>
    (h t q ht u).trans (G.orbitSplit χ mix t q _))

end Twisted.Glide

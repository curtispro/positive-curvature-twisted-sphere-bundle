import FamRealMetricPhase

/-! Path lifting at both spin ends, including the inverse of the
    normal rotation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff
variable {a p : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

def Strict (G : Gluing a p) : Prop := ∀ (s : ℝ → Label) (v : X),
    HasDerivAt (fun t => (s t).val) v 0 →
    alpha a p (G.Q (s 0)).val (fderiv ℝ G.R (s 0).val v) = alpha a p (s 0).val v

theorem Q_path (G : Gluing a p) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    HasDerivAt (fun t => (G.Q (s t)).val) (fderiv ℝ G.R (s 0).val v) 0 := by
  have hh := ((G.mapSmooth 1).differentiable (by simp) (s 0).val).hasFDerivAt.comp_hasDerivAt 0 hs
  simpa only [Function.comp_def,G.restrict] using hh

theorem plan_strict {n : ℕ} {u ρ C : ℝ} {p : Schedule.Choice}
    (x : Schedule.Spin.Plan n u ρ C p) {s : ℝ} (hs : |s| < 1) :
    Strict (x.tiltData hs) := by
  intro γ v h
  have hh := Q_path (x.tiltData hs) h
  change HasDerivAt (fun r => (x.glue 2 (γ r)).val) _ 0 at hh
  obtain ⟨w,hw,he⟩ := x.strict_shift (γ:=γ) (1/x.L) (Real.pi/4) h
  have hv : HasDerivAt (fun r => (x.glue 2 (γ r)).val) w 0 := by
    simp only [x.glue_right (t:=2) le_rfl]
    exact hw
  change alpha (u^2) (Glide.amplitude n) (x.glue 2 (γ 0)).val (fderiv ℝ (x.tiltData hs).R (γ 0).val v) = _
  rw [hh.unique hv,x.glue_right le_rfl]
  exact he

def Q (G : Gluing a p) (j : Bool) (q : Label) := if j then G.Q q else q
def l (G : Gluing a p) (j : Bool) : X → ℝ := if j then G.r else G.l
def dQ (G : Gluing a p) (j : Bool) (q : Label) (v : X) :=
  if j then fderiv ℝ G.R q.val v else v

def time₀ (j : Bool) : ℝ := if j then Real.pi-1/4 else 1/4
def shift (G : Gluing a p) (j : Bool) (q : Label) := -l G j (Q G j q).val
def pushV (G : Gluing a p) (j : Bool) (q : Label) (v : X) :=
  rotD (shift G j q) (-(fderiv ℝ (l G j) (Q G j q).val (dQ G j q v)))
    (Q G j q).val (dQ G j q v)
def undo (A : ℝ → Label ≃ Label) (j : Bool) :=
  labelExt (fun t => (A t).symm) (time₀ j)
def angle (G : Gluing a p) (A : ℝ → Label ≃ Label) (j : Bool) (x : X) :=
  if j then -G.r (G.R (undo A j x)) else -G.l (undo A j x)

theorem time₀_reg (j : Bool) : regular (time₀ j) := by
  unfold time₀
  split <;> constructor <;> linarith [Real.pi_gt_three]

theorem turn_at (he : Ends A G) (j : Bool) (q : Label) :
    A (time₀ j) q = spinI (shift G j q) (Q G j q) := by
  cases j
  · exact he.left _ (time₀_reg false) (by norm_num [time₀]) q
  · exact he.right _ (time₀_reg true) (by simp [time₀]; norm_num) q

theorem undo_smooth (hi : SmoothInverse A) (j : Bool) :
    ContDiff ℝ ∞ (undo A j) :=
  contDiff_infty.mpr (labelExt_smooth (A:=fun t => (A t).symm) hi (time₀_reg j))

theorem undo_eq (A : ℝ → Label ≃ Label) (j : Bool) (q : Label) :
    undo A j (A (time₀ j) q).val = q.val := by
  rw [undo,labelExt_eq,Equiv.symm_apply_apply]

theorem angle_smooth (G : Gluing a p) (hi : SmoothInverse A) (j : Bool) :
    ContDiff ℝ ∞ (angle G A j) := by
  cases j
  · exact ((contDiff_infty.mpr G.leftSmooth).comp (undo_smooth hi false)).neg
  · exact ((contDiff_infty.mpr G.rightSmooth).comp
      ((contDiff_infty.mpr G.mapSmooth).comp (undo_smooth hi true))).neg

theorem angle_eq (G : Gluing a p) (A : ℝ → Label ≃ Label) (j : Bool) (q : Label) :
    angle G A j (A (time₀ j) q).val = shift G j q := by
  simp only [angle,undo_eq,G.restrict,shift,Q,l]
  split <;> rfl

theorem path_tangent {s : ℝ → Label} {v : X} (hs : HasDerivAt (fun t => (s t).val) v 0) :
    (s 0).val ⬝ᵥ v = 0 := by
  have h := σ₀_tangent hs (Eventually.of_forall fun r => σ₀_unit (s r))
  simpa [σ₀,dotProduct,Fin.sum_univ_succ,add_assoc] using h

theorem dQ_path (G : Gluing a p) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    HasDerivAt (fun t => (Q G j (s t)).val) (dQ G j (s 0) v) 0 := by
  cases j
  · exact hs
  · exact Q_path G hs

theorem push_path (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) :
    HasDerivAt (fun t => (A (time₀ j) (s t)).val) (pushV G j (s 0) v) 0 := by
  have h := dQ_path G j hs
  have hh : ContDiff ℝ 1 (l G j) := by
    cases j
    · exact G.leftSmooth 1
    · exact G.rightSmooth 1
  have hd := (hh.differentiable le_rfl (Q G j (s 0)).val).hasFDerivAt.comp_hasDerivAt 0 h
  apply (rotD_path h hd.neg).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg Subtype.val (turn_at he j (s t))

theorem push_inj (hi : SmoothInverse A) (he : Ends A G) (j : Bool) {s : ℝ → Label} {v : X}
    (hs : HasDerivAt (fun t => (s t).val) v 0) (hz : pushV G j (s 0) v = 0) :
    v = 0 := by
  have ht := push_path he j hs
  rw [hz] at ht
  have hd := ((undo_smooth hi j).differentiable (by simp)
    (A (time₀ j) (s 0)).val).hasFDerivAt.comp_hasDerivAt 0 ht
  simp only [map_zero,Function.comp_def,undo_eq] at hd
  exact hs.unique hd

theorem read_path (hi : SmoothInverse A) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    ∃ s : ℝ → Label, s 0 = inverseLabel A c x hw ∧
      HasDerivAt (fun t => (s t).val) (fderiv ℝ (inverseMap A c) x v).2 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∃ h : Atlas.w (x + t • v) ≠ 0, s t = inverseLabel A c (x+t • v) h := by
  let γ : ℝ → X := fun t => x + t • v
  let s := fun t => if h : Atlas.w (γ t) ≠ 0 then inverseLabel A c (γ t) h else inverseLabel A c x hw
  have h0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he := hγ.continuousAt.eventually (w_smooth.continuous.continuousAt.eventually_ne
    (show Atlas.w (γ 0) ≠ 0 by rw [h0];exact hw))
  refine ⟨s,by simp [s,h0],?_,?_⟩
  · have h := ((inverseMap_smooth hi c (show Atlas.w (γ 0) ≠ 0 by rw [h0];exact hw)).differentiableAt
      (by simp)).hasFDerivAt.snd.comp_hasDerivAt 0 hγ
    rw [h0] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp [s,ht,inverseMap_eq A c ht]
  · filter_upwards [he] with t ht
    exact ⟨ht,dif_pos ht⟩
end Twisted.Metric10
end


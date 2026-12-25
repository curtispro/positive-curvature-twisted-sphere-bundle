import FamPassThird

/-! Differentiated contact and tilt data, suitable for the forms of the actual metric. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets

variable {I : Type*} {l : Filter I} {N : I → ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {z : I → J E} {p : J E}
  {X V : I → E → Atlas.X} {x v : E → Atlas.X}
  {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
  (hN : Tendsto N l atTop)
  (hx : Moves l z p X x) (hv : Moves l z p V v)
  (hs : ∀ i, ∃ q : Label, X i (z i).1.1 = q.val)

include hN hx hv hs in
theorem dshift_moves (s : Side) :
    Moves l z p (fun i w => fderiv ℝ ((Y.x (N i)).normShift s (Y.τ (N i)))
        (X i w) (V i w)) (fun _ => 0) := by
  have h := ((dangles_moves Y hN hx.tends hs).comp hx).apply hv
  let j : Fin 4 := match s with | .minus => 0 | .plus => 1
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) j
  have hg : ∀ n, (Y.x n).normShift s (Y.τ n) = L ∘ angles Y n := by
    intro n
    cases s <;> rfl
  have hd (n : ℕ) (y r : Atlas.X) :
      fderiv ℝ ((Y.x n).normShift s (Y.τ n)) y r =
        L (fderiv ℝ (angles Y n) y r) := by
    rw [hg, fderiv_comp _ L.differentiableAt ((angles_smooth Y n 1).differentiable le_rfl _),
      L.fderiv]
    rfl
  simp_rw [hd]
  have hl := h.map (g:=L) L.contDiff
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:Atlas.X)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  simpa only [Function.comp_def,he,ContinuousLinearMap.zero_apply,map_zero] using hl

def quarterFamily (a : ℝ) (x : ℝ × Atlas.X) := translateQuarter a x.1 x.2

theorem quarterFamily_smooth {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 3 (quarterFamily a) :=
  (flow_smooth ha 3).comp
    (f:=fun z => (Real.pi/4,z)) (contDiff_const.prodMk contDiff_id)

theorem quarter_push {a : ℝ} (ha : 0 < a) (p : ℝ) {H : Atlas.X → Atlas.X}
    (hH : Differentiable ℝ H) (x v : Atlas.X) :
    fderiv ℝ (translateQuarter a p ∘ H) x v =
      fderiv ℝ (quarterFamily a) (p,H x) (0,fderiv ℝ H x v) := by
  have ht := ((hasFDerivAt_const (𝕜:=ℝ) p x).prodMk (hH x).hasFDerivAt)
  have he := (((quarterFamily_smooth ha).differentiable (by norm_num) _).hasFDerivAt.comp x ht)
  exact congrArg (fun L : Atlas.X →L[ℝ] Atlas.X => L v) he.fderiv

include hN hx hv hs in
theorem dright_moves :
    Moves l z p (fun i w => fderiv ℝ (rightMap Y (N i)) (X i w) (V i w))
      (fun w => fderiv ℝ (rightBase (u^2)) (x w) (v w)) := by
  have ha := sq_pos_of_pos Y.hu
  have hc (n : ℕ) : Differentiable ℝ (contact Y n (1/(Y.x n).L)) :=
    (contact_smooth Y n _ 1).differentiable le_rfl
  have hp : Differentiable ℝ projection := by
    rw [← contact_zero Y 0]
    exact (contact_smooth Y 0 _ 1).differentiable le_rfl
  have hn := (contact_moves Y hN hx.tends hs).comp hx
  have hd := ((dcontact_moves Y hN hx.tends hs).comp hx).apply hv
  have hq := ((moves_const (decays.comp hN)).prod hn).map
    ((quarterFamily_smooth ha).fderiv_right (m:=2) (by norm_num))
  have hz := moves_const (z:=z) (q:=p) (show Tendsto (fun _ : I => (0:ℝ)) l (𝓝 0)
    from tendsto_const_nhds)
  simp only [rightMap,rightBase,quarter_push ha _ (hc _),quarter_push ha _ hp]
  exact hq.apply (hz.prod hd)

end Twisted.Pass
end

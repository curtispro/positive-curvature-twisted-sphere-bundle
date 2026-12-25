import FamSource
/-! The local plane calculation from a moving orthonormal frame.
Quantitative strict convexity away from the ends follows from the weights. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas ScaledBlocks Filter Topology

theorem size_control {η x w : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hx : η ≤ x) (hw : η ≤ w) (v : Vec) :
    η^3 * size v ≤ mass x w v := by
  have ha : η^3 ≤ η^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hu
  have h₁ := ha.trans (pow_le_one₀ hη.le hu)
  have h₂ := ha.trans (pow_le_pow_left₀ hη.le hx 2)
  have h₃ : η^3 ≤ x^2*w := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hη.le hx 2) hw hη.le (sq_nonneg _)
  simp only [size,Fin.sum_univ_succ,mass]
  change η^3*(v 0^2 + (v 1^2 + (v 2^2 + (v 3^2 + (v 4^2 + 0))))) ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 1)),
    mul_le_mul_of_nonneg_right h₂ (add_nonneg (sq_nonneg (v 2)) (sq_nonneg (v 3))),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (v 4))]

theorem Coframe.coercive {g h : Tensor} {κ C η : ℝ} {c : Chart} {p : X}
    (A : Coframe g h κ C c p) (hk : 0 < κ) (hη : 0 < η)
    (hx : η ≤ A.x) (hw : η ≤ A.W₀) (v : Vec) :
    size v ≤ (min κ (1/512)*η^3)⁻¹*A.B v := by
  have hp : 0 < min κ (1/512) := by positivity
  rw [le_inv_mul_iff₀ (by positivity : 0 < min κ (1/512)*η^3),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (size_control hη (hx.trans A.radius.2) hx hw v)
    hp.le).trans (A.blocks.mass_bound A.weight.1 v)

theorem J₁_cont {h : Tensor} (hh : Variation h) (c : Chart) :
    Continuous (J₁ h c) :=
  ((hh.continuous_eval c).comp (f := fun p : Triple => (p.1,p.2.1)) (by fun_prop)).add
    ((hh.continuous_eval c).comp (f := fun p : Triple => (p.1,p.2.2)) (by fun_prop))

namespace Probe
def loss (p : Probe) := schurLoss p.B (mixedRow p.H)

theorem loss_cont {Y : Type*} [TopologicalSpace Y] {P : Y → Probe} {y : Y}
    (h : ContinuousAt P y) (hp : ∀ᶠ z in 𝓝 y, (P z).definite) :
    ContinuousAt (fun z => (P z).loss) y := by
  have hc : Continuous evals := continuous_induced_dom
  have hv := value_limit hp.self_of_nhds hp h.tendsto
  have hl := ((hc.snd.snd.tendsto (P y)).comp h.tendsto).sub hv
  simpa only [Function.comp_def, evals, value, sub_sub_cancel,loss] using hl


variable {d : Data} {κ C : ℝ} {c : Chart} {x : Triple}

/-- Local information at a regular point. Only the transverse form and
row have to be read in a common continuous frame on a neighborhood. -/
structure Local (d : Data) (κ C : ℝ) (c : Chart) (x : Triple) where
  P : X → Probe
  cont : ContinuousAt P x.1
  definite : ∀ᶠ y in 𝓝 x.1, (P y).definite
  η : ℝ
  pos : 0 < η
  frame : ∀ᶠ y in 𝓝 x.1, y ∈ Metric.closedBall (0 : X) 1 →
    ∃ A : Coframe d.g d.h₁ κ C c y, (∀ v, A.B v = (P y).B v v) ∧ A.H = (P y).H ∧
      (∀ u v, (P y).B u v = (P y).B v u) ∧ η ≤ A.x ∧ η ≤ A.W₀

theorem Local.regular (L : Local d κ C c x) (hk : 0 < κ) (hh : Variation d.h₁) :
    ∃ R D : ℝ, ∀ᶠ y in 𝓝 x, y ∈ unitFrames d.g c →
      RegularAt d.g d.h₁ c y κ C (L.P y.1).loss R D := by
  let e : Vec := Pi.single 3 1
  let u := fun z => (L.P z).B e e
  have hu : ContinuousAt u x.1 := by
    have h : Continuous evals := continuous_induced_dom
    have h' : Continuous (fun r : Probe => r.B e e) :=
      (continuous_apply e).comp ((continuous_apply e).comp h.fst)
    exact h'.continuousAt.comp L.cont
  have hl := loss_cont L.cont L.definite
  let R := max (max C (u x.1)) (max (L.P x.1).loss |J₁ d.h₁ c x|) + 1
  have hR : C < R ∧ u x.1 < R ∧ (L.P x.1).loss < R ∧ |J₁ d.h₁ c x| < R := by
    unfold R
    refine ⟨?_,?_,?_,?_⟩ <;> exact lt_add_of_le_of_pos (by simp) zero_lt_one
  have hf : Tendsto Prod.fst (𝓝 x) (𝓝 x.1) := continuous_fst.tendsto _
  refine ⟨R,(min κ (1/512)*L.η^3)⁻¹,?_⟩
  filter_upwards [hf.eventually L.definite,hf.eventually L.frame,
    hf.eventually (hu.eventually (gt_mem_nhds hR.2.1)),
    hf.eventually (hl.eventually (gt_mem_nhds hR.2.2.1)),
    (J₁_cont hh c).abs.continuousAt.eventually (gt_mem_nhds hR.2.2.2)] with y hp hA hU hL hJ
  intro hy
  obtain ⟨A,hB,hH,hs,hx,hw⟩ := hA hy.1
  refine ⟨A,(L.P y.1).B,hB,?_,le_of_lt hJ⟩
  refine ⟨hs,hp,fun v => ?_,le_of_lt hU,A.rows.flat,
    fun i j => (A.rows.all i j).trans hR.1.le,?_,le_of_lt hL⟩
  · rw [← hB]
    exact A.coercive hk L.pos hx hw v
  · rw [hH,loss,schurLoss_eq _ hp]
    have hn (v : Vec) : 0 ≤ (L.P y.1).B v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hp v hv).le
    exact (schur_minimum hs hn (schurSolution_mem _ _) (schurSolution_stationary _ hp)).1

structure Readout (d : Data) (κ C : ℝ) (c : Chart) (x : Triple) where
  frame : Local d κ C c x
  t : ℝ
  q : Label
  regular : Twisted.regular t
  point : SamePoint (d.b.chart t q) (d.b.point t q) c x.1
  fixed : (frame.P x.1).fixed = quadraticAt d.g d.h₁ 0 c x
  source : d.Q t q = (frame.P x.1).value
  variation : ∀ k, Variation k → deriv (frameSection d.g k 0 c x) 0 = d.b.lin k t q

theorem regular_calculation (hk : 0 < κ) (hh : Variation d.h₁)
    (hr : ∀ c x, x ∈ unitFrames d.g c → Atlas.w x.1 ≠ 0 →
      frameSection d.g d.h₁ 0 c x 0 ≤ 0 → Nonempty (Readout d κ C c x)) :
    RegularCalculation d κ C := by
  intro c x hx hw hz
  obtain ⟨r⟩ := hr c x hx hw hz
  obtain ⟨R,D,h⟩ := r.frame.regular hk hh
  refine ⟨r.t,r.q,fun y => (r.frame.P y.1).loss,R,D,r.regular,r.point,
    (loss_cont r.frame.cont r.frame.definite).comp continuousAt_fst,?_,r.variation,h⟩
  rw [r.source, value, r.fixed,sub_sub_cancel]
  rfl

end Probe
end Twisted.Weighted
end

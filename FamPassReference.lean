import FamPassMix

/-! Exact values of the two limiting pole lifts. The right quarter
translation produces the negative sign on the KI term. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Geo Geo.Koszul Pole End8
open scoped ContDiff

theorem trace_apply {T : Pole.Tensor} (h : TraceFreeSymm T) (x y : Pair) :
    T Pole.axis x y = T Pole.axis Pole.axis Pole.axis * (x 0 * y 0 - x 1 * y 1) +
      T Pole.axis Pole.axis perp * (x 0 * y 1 + x 1 * y 0) := by
  have hd (v : Pair) : v 0 • Pole.axis + v 1 • perp = v := by
    funext i
    fin_cases i <;> simp [Pole.axis,perp]
  have hp : T Pole.axis perp perp = -T Pole.axis Pole.axis Pole.axis := eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (h.2 Pole.axis))
  conv_lhs => rw [← hd x,← hd y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hp,h.1 Pole.axis perp Pole.axis]
  ring

theorem distorted_zero (a : ℝ) (x v : Atlas.X) :
    distorted a 0 x v = ![Hopf.σ₃ x v,Hopf.σ₂ x v] := by
  simp [distorted,warp,Core.tangent]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

include Y in
theorem branchBase_smooth (s : Side) : ContDiff ℝ ∞ (branchBase (u^2) s) := by
  cases s
  · exact contDiff_id
  · have hp : ContDiff ℝ ∞ projection := by
      rw [← contact_zero Y 0]
      exact contDiff_infty.mpr (contact_smooth Y 0 0)
    have hq : ContDiff ℝ ∞ (translateQuarter (u^2) 0) :=
      (contDiff_infty.mpr (flow_smooth (sq_pos_of_pos Y.hu))).comp
        (f:=fun x : Atlas.X => (Real.pi/4,(0:ℝ),x))
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    exact hq.comp hp

include Y in
theorem liftBase_smooth (s : Side) (i j : Idx) :
    ContDiff ℝ ∞ (liftBase (u^2) s i j) :=
  lifted_smooth (sq_pos_of_pos Y.hu) 0 s (branchBase_smooth Y s) i j

theorem left_base (a t : ℝ) (q : Label) (i j : Idx) :
    liftBase a .minus i j (t,q.val) = Kernel9.bMinus t *
      (minus q * ((unitFrame i).k * (unitFrame j).k - (unitFrame i).j * (unitFrame j).j) +
        Hm q * ((unitFrame i).k * (unitFrame j).j + (unitFrame i).j * (unitFrame j).k)) := by
  simp only [liftBase,lifted,evalPole,branchBase,fderiv_id,ContinuousLinearMap.id_apply,
    id_eq,poleTensor_eq,asContinuous_apply,pole]
  rw [trace_apply (tensorMinus_trace q),tensorMinus_value]
  simp only [distorted_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
    ← frameVelocity_frame q i,← frameVelocity_frame q j]
  rfl

include Y in
theorem right_base (t : ℝ) (q : Label) (i j : Idx) :
    liftBase (u^2) .plus i j (t,q.val) = Kernel9.bPlus t *
      (First9.Fp q * ((unitFrame i).k * (unitFrame j).k - (unitFrame i).i * (unitFrame j).i) -
        First9.Hp' q * ((unitFrame i).k * (unitFrame j).i + (unitFrame i).i * (unitFrame j).k)) := by
  have h (k : Idx) : velocity k (t,q.val) = frameVelocity q k := rfl
  simp only [liftBase,lifted,evalPole,branchBase,h,rightBase_deriv Y,rightBase_eq,
    poleTensor_eq,asContinuous_apply,pole]
  rw [trace_apply (tensorPlus_trace _),tensorPlus_value]
  simp only [distorted_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
    ← frameVelocity_frame q i,← frameVelocity_frame q j,First9.P,Hopf.spin,Hopf.σ₃_rotate,
    Hopf.σ₂_rotate,Relabel.frame,profile,First9.Fp,First9.Hp',Hp]
  ring

theorem pole_limit (s : Side) (i j : Idx) {t : ℝ} (ht : regular t) (q : Label) :
    ScalarJet ht q (fun n => smoothR (liftAt_smooth Y n s i j))
      (smoothR (liftBase_smooth Y s i j)) := by
  apply scalar_of_moves (G:=fun n => liftAt Y n s i j) (g:=liftBase (u^2) s i j)
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro k r
    exact lift_moves Y tendsto_fst (moving_tangent (t:=t) q k r) (fun z => ⟨z.2,rfl⟩) s i j

end Twisted.Pass
end

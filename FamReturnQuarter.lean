import FamReturnPlan

/-! The right pole of the reference construction uses the translation
    by π/4. Convergence of the original angular gauge factors to the
    identity gives this translated limit for the radial correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Twisted.Glide
open End8 Return7 Return7.Jets Filter Topology
open scoped ContDiff

variable {a : ℝ}

theorem spatial_round_P (ha : 0 < a) {P : Atlas.X → Atlas.X}
    (hP : ∀ q : Label, P q.val = (First9.P q).val) (t : ℝ) (q : Label) :
    spatialRadial ha 0 (fun _ => 0) (fun _ => 0) P (t,q.val) =
      Kernel9.kTT minus First9.Fp t q := by
  have hr := round_plus id continuous_id (fun _ _ => rfl)
  have hR := (round_slice ha).pExt_eq roundReturn (R := id) (P := id)
    (fun _ => contDiff_id) (fun _ => rfl) continuous_id (fun _ _ => rfl) (First9.P q)
  rw [hr] at hR
  have hp (f : Label → ℝ) :
      Kernel9.primitive (fun r => f (First9.P r)) = fun r => Kernel9.primitive f (First9.P r) := by
    have hc (u : ℝ) (r : Label) : First9.P (Hopf.spin u r) = Hopf.spin u (First9.P r) := by
      rw [First9.P,First9.P,← Hopf.spin_add,add_comm,Hopf.spin_add]
    funext r; simp only [Kernel9.primitive,hc]
  have hp' : Kernel9.U First9.Fp = fun r => Kernel9.U plus (First9.P r) := by
    unfold Kernel9.U First9.Fp
    rw [hp,hp]
  unfold spatialRadial radialFamily
  rw [left_round ha (fun _ => rfl),Kernel9.kTT,hp']
  simp only [Family.rightExt,hP,Real.cos_zero,Real.sin_zero,one_mul,neg_zero,zero_mul,
    add_zero,hR,id_eq]

theorem spatial_limit_P {I : Type*} {l : Filter I} {p : I → ℝ}
    {α β : I → Atlas.X → ℝ} {P : I → Atlas.X → Atlas.X} {P₀ : Atlas.X → Atlas.X}
    (ha : 0 < a) (hp : Tendsto p l (𝓝 0))
    (hα : Converges l α (fun _ => 0)) (hβ : Converges l β (fun _ => 0))
    (hP : Converges l P P₀) :
    Converges l (fun i => spatialRadial ha (p i) (α i) (β i) (P i))
      (spatialRadial ha 0 (fun _ => 0) (fun _ => 0) P₀) := by
  have hx := fixed l (show ContDiff ℝ 2 (Prod.snd : E → Atlas.X) from contDiff_snd)
  have hz := fixed l (show ContDiff ℝ 2 (id : E → E) from contDiff_id)
  have hc := constant (X := E) hp
  have hy := hP.comp hx
  exact (fixed l (evalRadial_smooth ha)).comp
    (hc.prod (hz.prod (hy.prod ((hα.comp hx).prod (hβ.comp hy)))))

def translateQuarter (a p : ℝ) (x : Atlas.X) := ambient a (Real.pi/4) p x

theorem translateQuarter_zero (a : ℝ) (q : Label) :
    translateQuarter a 0 q.val = (First9.P q).val :=
  (ambient_val a _ _ _).trans (congrArg Subtype.val (round_flow _ _ _))

theorem shifted_spatial_limit {I : Type*} {l : Filter I} {p : I → ℝ}
    {α β : I → Atlas.X → ℝ} {G : I → Atlas.X → Atlas.X}
    (ha : 0 < a) (hp : Tendsto p l (𝓝 0))
    (hα : Converges l α (fun _ => 0)) (hβ : Converges l β (fun _ => 0))
    (hG : Converges l G id) :
    Converges l
      (fun i => spatialRadial ha (p i) (α i) (β i) (translateQuarter a (p i) ∘ G i))
      (spatialRadial ha 0 (fun _ => 0) (fun _ => 0) (translateQuarter a 0)) := by
  have h : ContDiff ℝ 2 (fun z : E => translateQuarter a z.1 z.2) := by
    have h' := (flow_smooth ha 2).comp
      (f := fun z : E => (Real.pi/4,z)) (contDiff_const.prodMk contDiff_id)
    simpa only [Nat.cast_ofNat,Function.comp_def,translateQuarter] using h'
  have hh := (fixed l h).comp ((constant (X:=Atlas.X) hp).prod hG)
  apply spatial_limit_P (P := fun i => translateQuarter a (p i) ∘ G i)
    (P₀ := translateQuarter a 0) ha hp hα hβ
  simpa only [Function.comp_def,id_eq] using hh

end Twisted.Glide

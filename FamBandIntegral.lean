import FamBandFlow
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace Twisted.Resonant.Flow
open Set MeasureTheory Topology Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E}

abbrev Segment (E : Type) [TopologicalSpace E] := C(Icc (0:ℝ) 1,E)

def extend (x : Segment E) (s : ℝ) : E := x (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extend_continuous (x : Segment E) : Continuous (extend x) :=
  x.continuous.comp continuous_projIcc

def integrate : Segment E →L[ℝ] Segment E := by
  let i : Segment E →ₗ[ℝ] Segment E :=
    { toFun := fun x => ⟨fun t => ∫ s in (0:ℝ)..t.val, extend x s,
        (intervalIntegral.continuous_primitive
          (fun a b => (extend_continuous x).intervalIntegrable a b) 0).comp
            continuous_subtype_val⟩
      map_add' := fun x y => by
        ext t
        exact intervalIntegral.integral_add ((extend_continuous x).intervalIntegrable _ _)
          ((extend_continuous y).intervalIntegrable _ _)
      map_smul' := fun a x => by ext t; exact intervalIntegral.integral_smul a (extend x) }
  refine i.mkContinuous 1 ?_
  intro x
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  have h : ‖∫ s in (0:ℝ)..t.val, extend x s‖ ≤ ‖x‖ * |t.val - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => x.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

def path (F : Flow v) (q : ℝ × E) : Segment E :=
  ⟨fun s => F.G (q.1*s.val) q.2,
    F.joint.comp (continuous_const.prodMk (continuous_const.mul continuous_subtype_val))⟩

omit [CompleteSpace E] in
theorem path_continuous (F : Flow v) : Continuous F.path := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact F.joint.comp (continuous_fst.snd.prodMk
    (continuous_fst.fst.mul (continuous_subtype_val.comp continuous_snd)))

theorem path_integral (F : Flow v) (hv : Continuous v) (q : ℝ × E) :
    F.path q - q.1 • integrate ((⟨v,hv⟩ : C(E,E)).comp (F.path q)) =
      (ContinuousLinearMap.const ℝ (Icc (0:ℝ) 1)) q.2 := by
  ext t
  let g := fun s => v (F.G (q.1*s) q.2)
  have hg : Continuous g :=
    hv.comp (F.joint.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
  have hd (s : ℝ) : HasDerivAt (fun r => F.G (q.1*r) q.2) (q.1 • g s) s := by
    simpa [g,Function.comp_def] using
      (F.ode q.2 (q.1*s)).scomp s ((hasDerivAt_id' s).const_mul q.1)
  have he : (∫ s in (0:ℝ)..t.val, extend ((⟨v,hv⟩ : C(E,E)).comp (F.path q)) s) =
      ∫ s in (0:ℝ)..t.val, g s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.property.2⟩
    unfold extend
    rw [projIcc_of_mem _ hs']
    rfl
  change F.G (q.1*t.val) q.2 - q.1 •
    (∫ s in (0:ℝ)..t.val, extend ((⟨v,hv⟩ : C(E,E)).comp (F.path q)) s) = q.2
  rw [he,← intervalIntegral.integral_smul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((continuous_const.smul hg).intervalIntegrable _ _)]
  simp [F.start]

end Twisted.Resonant.Flow
end

import FamBandFlow

/-!
# Smooth composition on the Banach space of continuous paths

The differential acts at each point of the path. Uniform control follows
by testing the derivative on constant translates of the entire path.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace Twisted.Resonant.Flow
open Metric Filter Topology Set Asymptotics
open scoped ContDiff

variable {I E B : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

def applyPath : C(I,E →L[ℝ] B) →L[ℝ] C(I,E) →L[ℝ] C(I,B) := by
  let l : C(I,E →L[ℝ] B) →ₗ[ℝ] C(I,E) →ₗ[ℝ] C(I,B) :=
    { toFun := fun A => {
        toFun := fun x => ⟨fun i => A i (x i),A.continuous.clm_apply x.continuous⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun r x => by ext; simp }
      map_add' := fun A B => by ext; rfl
      map_smul' := fun r A => by ext; rfl }
  refine l.mkContinuous₂ (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) (E := C(I,E →L[ℝ] B)) (F := C(I,E)) (G := C(I,B)) 1 ?_
  intro A x
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  exact ((A i).le_opNorm (x i)).trans (mul_le_mul
    (A.norm_coe_le_norm i) (x.norm_coe_le_norm i) (norm_nonneg (x i)) (norm_nonneg A))

theorem post_deriv (f : C(E,B)) (hf : Differentiable ℝ f)
    (hc : Continuous (fderiv ℝ f)) (x : C(I,E)) :
    HasFDerivAt f.comp
      (applyPath (I := I) (E := E) (B := B) ((⟨fderiv ℝ f,hc⟩ : C(E,E →L[ℝ] B)).comp x)) x := by
  let D : C(E,E →L[ℝ] B) := ⟨_,hc⟩
  let c : E →L[ℝ] C(I,E) := ContinuousLinearMap.const ℝ I
  have hd : Continuous (fun y : E => D.comp (x+c y)) :=
    D.continuous_postcomp.comp (continuous_const.add c.continuous)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 (0:E), ‖D.comp (x+c y) - D.comp x‖ < ε := by
    have hcont : Continuous (fun y : E => ‖D.comp (x+c y) - D.comp x‖) :=
      (continuous_norm (E := C(I,E →L[ℝ] B))).comp (hd.sub continuous_const)
    have he : ‖D.comp (x + c 0) - D.comp x‖ < ε := by rw [map_zero,add_zero,sub_self]; exact lt_of_eq_of_lt (@norm_zero C(I,E →L[ℝ] B) _) hε
    exact hcont.continuousAt.eventually_lt continuousAt_const he
  obtain ⟨δ,hδ,hd'⟩ := Metric.mem_nhds_iff.mp hb
  have hbound (i : I) (y : E) (hy : y ∈ ball (x i) δ) :
      ‖fderiv ℝ f y - fderiv ℝ f (x i)‖ ≤ ε := by
    have hdist : dist (y - x i) 0 < δ := by
      simpa [mem_ball,dist_eq_norm] using hy
    have h : ‖D.comp (x+c (y-x i)) - D.comp x‖ < ε := hd' hdist
    have he := ((D.comp (x+c (y-x i)) - D.comp x).norm_coe_le_norm i).trans h.le
    change ‖D (x i + (y-x i)) - D (x i)‖ ≤ ε at he
    rw [add_sub_cancel] at he
    exact he
  filter_upwards [ball_mem_nhds (0:C(I,E)) hδ] with h hh
  have hnorm : ‖h‖ < δ := by simpa [mem_ball,dist_eq_norm] using hh
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  have hmem : x i + h i ∈ ball (x i) δ := by
    simpa [mem_ball,dist_eq_norm] using (h.norm_coe_le_norm i).trans_lt hnorm
  have he := (convex_ball (x i) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf x) (hbound i) (mem_ball_self hδ) hmem
  rw [add_sub_cancel_left] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm i) hε.le)

theorem smooth_post (n : ℕ) (f : C(E,B)) (hf : ∀ k : ℕ, ContDiff ℝ k f) :
    ContDiff ℝ n (fun g : C(I,E) => f.comp g) := by
  induction n generalizing B with
  | zero => simpa [contDiff_zero] using (f.continuous_postcomp (X := I))
  | succ n ih =>
    have hd := (hf 1).differentiable le_rfl
    have hc := (hf 1).continuous_fderiv le_rfl
    let D : C(E,E →L[ℝ] B) := ⟨_,hc⟩
    have hD : ∀ k : ℕ, ContDiff ℝ k D := fun k =>
      (hf (k+1)).fderiv_right (by exact_mod_cast le_rfl)
    have he (x : C(I,E)) := post_deriv f hd hc x
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (he x).differentiableAt,by simp,?_⟩
    have hE : fderiv ℝ (fun g : C(I,E) => f.comp g) =
        fun g => applyPath (I := I) (E := E) (B := B) (D.comp g) := funext fun g => (he g).fderiv
    rw [hE]
    exact (applyPath (I := I) (E := E) (B := B)).contDiff.comp (ih D hD)

end Twisted.Resonant.Flow
end

import GeoPlanes
import GeoDefinite
import GeoArea

/-!
# Attainment of the minimum over all two-planes

The unit Plücker quadric is compact. We construct a spanning pair for
every point by selecting any nonvanishing coordinate. Normalizing a
nonzero bivector preserves the quotient of the two quadratic forms.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Geo.Koszul

private def skew (z : Six) : Idx → Idx → ℝ :=
  ![![0, z 0, z 1, z 2], ![-z 0, 0, -z 3, -z 4],
    ![-z 1, z 3, 0, z 5], ![-z 2, z 4, -z 5, 0]]

private def rowX (z : Six) : Fin 6 → Idx → ℝ :=
  ![skew z 0,skew z 0,skew z 0,skew z 2,skew z 3,skew z 2]

private def rowY (z : Six) : Fin 6 → Idx → ℝ :=
  ![skew z 1,skew z 2,skew z 3,skew z 1,skew z 1,skew z 3]

private theorem pivot (z : Six) (i : Fin 6)
    (h : z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0) :
    minors (rowX z i) (rowY z i) = z i • z := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [minors,minor,rowX,rowY,skew] <;>
    first | ring1 | linear_combination h | linear_combination -h

private theorem minors_scale (a : ℝ) (x y : Idx → ℝ) :
    minors (a • x) y = a • minors x y := by
  funext k
  fin_cases k <;> simp [minors,minor] <;> ring

theorem plucker_of_slots (z : Six) (hz : z ≠ 0)
    (h : z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0) :
    ∃ x y : Idx → ℝ, minors x y = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  change z i ≠ 0 at hi
  exact ⟨(z i)⁻¹ • rowX z i,rowY z i,
    by rw [minors_scale,pivot z i h,inv_smul_smul₀ hi]⟩

private def unitPlanes : Set Six :=
  Metric.sphere 0 1 ∩ {z : Six | z 0 * z 5 + z 1 * z 4 - z 2 * z 3 = 0}

private theorem unitPlanes_compact : IsCompact unitPlanes := by
  apply (isCompact_sphere (0 : Six) 1).inter_right
  exact isClosed_eq (by fun_prop) continuous_const

private theorem unitPlanes_ne {z : Six} (h : z ∈ unitPlanes) : z ≠ 0 := by
  have he := h.1
  intro hz
  simp [hz] at he

private theorem normalized_mem (x y : Idx → ℝ) (h : minors x y ≠ 0) :
    ‖minors x y‖⁻¹ • minors x y ∈ unitPlanes := by
  constructor
  · rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℝ) h
  · rw [← minors_scale]
    exact plucker _ _

private theorem unitPlanes_nonempty : unitPlanes.Nonempty := by
  let x : Idx → ℝ := ![1,0,0,0]
  let y : Idx → ℝ := ![0,1,0,0]
  refine ⟨_,normalized_mem x y ?_⟩
  intro h
  have he := congrFun h 0
  simp [minors,minor,x,y] at he

theorem sixSquare_smul (a : ℝ) (z : Six) (A : Components) :
    sixSquare (a • z) A = a^2 * sixSquare z A := by
  simp [sixSquare,sixEval]
  ring

private theorem sixSquare_cont (A : Components) : Continuous (fun z => sixSquare z A) := by
  unfold sixSquare sixEval
  fun_prop

variable {t : ℝ} (ht : regular t) (q : Label)

private def quotient (g : Form) (z : Six) : ℝ :=
  sixSquare z (curvature ht q g) / sixSquare z (gramCurv (atMat ht q g))

private theorem quotient_minors (g : Form) (x y : Idx → ℝ) :
    quotient ht q g (minors x y) = wedgeSquare x y (curvature ht q g) / area ht q g x y := by
  rw [quotient,wedgeSquare_eq,sixSquare_gram]
  rfl

private theorem unit_pos (g : Form) (hg : (atMat ht q g).PosDef)
    (z : Six) (hz : z ∈ unitPlanes) :
    0 < sixSquare z (gramCurv (atMat ht q g)) := by
  have hn := unitPlanes_ne hz
  obtain ⟨x,y,rfl⟩ := plucker_of_slots z hn hz.2
  rw [sixSquare_gram]
  exact (area_pos_iff ht q g hg x y).mpr hn

private theorem quotient_cont (g : Form) (hg : (atMat ht q g).PosDef) :
    ContinuousOn (quotient ht q g) unitPlanes :=
  (sixSquare_cont (curvature ht q g)).continuousOn.div
    (sixSquare_cont (gramCurv (atMat ht q g))).continuousOn
      fun z hz => (unit_pos ht q g hg z hz).ne'

private theorem values_eq_image (g : Form) (hg : (atMat ht q g).PosDef) :
    values ht q g = quotient ht q g '' unitPlanes := by
  ext r
  constructor
  · rintro ⟨x,y,hp,rfl⟩
    have hn := (area_pos_iff ht q g hg x y).mp hp
    refine ⟨_,normalized_mem x y hn,?_⟩
    rw [← quotient_minors,quotient,sixSquare_smul,sixSquare_smul]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hn)))
  · rintro ⟨z,hz,rfl⟩
    have hn := unitPlanes_ne hz
    obtain ⟨x,y,rfl⟩ := plucker_of_slots z hn hz.2
    exact ⟨x,y,(area_pos_iff ht q g hg x y).mpr hn,quotient_minors ht q g x y⟩

theorem values_compact (g : Form) (hg : (atMat ht q g).PosDef) :
    IsCompact (values ht q g) := by
  rw [values_eq_image ht q g hg]
  exact unitPlanes_compact.image_of_continuousOn (quotient_cont ht q g hg)

theorem values_nonempty (g : Form) (hg : (atMat ht q g).PosDef) :
    (values ht q g).Nonempty := by
  rw [values_eq_image ht q g hg]
  exact unitPlanes_nonempty.image _

/-- The pointwise infimum is achieved by a genuine two-plane. -/
theorem fiber_attained (g : Form) (hg : (atMat ht q g).PosDef) :
    fiberMin ht q g ∈ values ht q g :=
  (values_compact ht q g hg).sInf_mem (values_nonempty ht q g hg)

end Twisted.Geo.Koszul
end

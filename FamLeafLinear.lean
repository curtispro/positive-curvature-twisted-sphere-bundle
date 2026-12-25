import FamLeafPull

/-! Linearity of the intrinsic part, and the vanishing derivative of
the two acceleration products at a totally geodesic flat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

theorem coeff_smooth (hg : Variation g) (hf : ContDiffAt ℝ 3 F p) (a b : X) :
    ContDiffAt ℝ 2 (coeff g d F a b) p := by
  have hL (x : X) : ContDiffAt ℝ 2 (fun y => transD F y x) p :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  unfold coeff
  simp only [coordinateForm_eval,eval]
  refine ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => ?_))
  exact ((((hg.smooth d i j 2).contDiffAt.comp p (hf.of_le (by norm_num))).mul
    (contDiffAt_pi.mp (hL a) i))).mul (contDiffAt_pi.mp (hL b) j)

theorem D₁_diff (hg : Variation g) (hf : ContDiffAt ℝ 3 F p) (a b w : X) :
    DifferentiableAt ℝ (fun y => D₁ g d F y a b w) p :=
  (((coeff_smooth hg hf a b).fderiv_right (m := 1) (by norm_num)).differentiableAt
    le_rfl).clm_apply (differentiableAt_const _)

theorem D₁_family (hg : Variation g) (hk : Variation k) (hf : ContDiffAt ℝ 3 F p)
    (s : ℝ) (a b w : X) :
    D₁ (family g k 0 s) d F p a b w = D₁ g d F p a b w + s * D₁ k d F p a b w := by
  have he : coeff (family g k 0 s) d F a b =
      fun y => coeff g d F a b y + s * coeff k d F a b y := by
    funext y
    simp [coeff,coordinateForm_eval,eval_family,show ∀ u v : X, eval 0 d (F y) u v = 0
      from fun u v => by simp [eval]]
  unfold D₁
  rw [he,(((coeff_smooth hg hf a b).differentiableAt (by norm_num)).hasFDerivAt.fun_add
     (((coeff_smooth hk hf a b).differentiableAt (by norm_num)).hasFDerivAt.const_mul s)).fderiv]
  rfl

theorem D₂_family (hg : Variation g) (hk : Variation k) (hf : ContDiffAt ℝ 3 F p)
    (s : ℝ) (a b w z : X) :
    D₂ (family g k 0 s) d F p a b w z = D₂ g d F p a b w z + s * D₂ k d F p a b w z := by
  have he : (fun y => D₁ (family g k 0 s) d F y a b w) =ᶠ[𝓝 p]
      fun y => D₁ g d F y a b w + s * D₁ k d F y a b w :=
    (hf.eventually (by simp)).mono (fun _ h => D₁_family hg hk h s a b w)
  unfold D₂
  rw [he.fderiv_eq,((D₁_diff hg hf a b w).hasFDerivAt.fun_add
    ((D₁_diff hk hf a b w).hasFDerivAt.const_mul s)).fderiv]
  rfl

theorem intrinsic_family (hg : Variation g) (hk : Variation k) (hf : ContDiffAt ℝ 3 F p)
    (s : ℝ) (i j : X) :
    intrinsic (family g k 0 s) d F p i j =
      intrinsic g d F p i j + s * intrinsic k d F p i j := by
  simp only [intrinsic,D₂_family hg hk hf]
  ring

theorem nearby (hg : IsMetric g h) (hk : Variation k) :
    ∀ᶠ s : ℝ in 𝓝 0, IsMetric (family g k 0 s) (inverseField (family g k 0 s)) := by
  obtain ⟨r,hr,he⟩ := hg.open_family hk zero_variation
  filter_upwards [Ioo_mem_nhds (show -r < (0:ℝ) by linarith) hr] with s hs
  exact he s (abs_lt.mpr hs)

theorem mixed_smooth (hg : IsMetric g h) (hk : Variation k) (p a b : X) (i : I4) :
    DifferentiableAt ℝ (fun s => mixedGamma (family g k 0 s) d p a b (e i)) 0 := by
  let R (s : ℝ) := family g k 0 s
  have hh : (fun s => mixedGamma (R s) d p a b (e i)) =ᶠ[𝓝 (0:ℝ)]
      fun s => ∑ l : I4, (∑ r : I4, christoffel (R s) d p l r i * b r) * a l := by
    filter_upwards [nearby hg hk] with s hs
    rw [mixedGamma_first]
    apply Finset.sum_congr rfl
    intro l _
    rw [mixedGamma_second]
    simp only [R,mixedGamma_basis hs]
  apply DifferentiableAt.congr_of_eventuallyEq _ hh
  simp only [R,christoffel_family hg.variation hk zero_variation]
  fun_prop

theorem accel_diff (hg : IsMetric g h) (hk : Variation k) (a b : X) (i : I4) :
    DifferentiableAt ℝ (fun s => accel (family g k 0 s)
      (inverseField (family g k 0 s)) d F p a b i) 0 := by
  simp only [accel,gammaVec,raiseVec,Pi.add_apply]
  apply DifferentiableAt.add _ (differentiableAt_const _)
  apply DifferentiableAt.fun_sum
  intro j _
  exact ((inverseField_family_contDiffAt hg k 0 d (F p) i j 1).differentiableAt
    (by simp)).mul (mixed_smooth hg hk _ _ _ _)

def bend (g k : Tensor) (d : Chart) (F : X → X) (p a b i j : X) (s : ℝ) :=
  pair (family g k 0 s) (inverseField (family g k 0 s)) d F p a b i j

theorem bend_deriv (hg : IsMetric g h) (hk : Variation k) {a b i j : X}
    (ha : accel g (inverseField g) d F p a b = 0)
    (hb : accel g (inverseField g) d F p i j = 0) :
    HasDerivAt (bend g k d F p a b i j) 0 0 := by
  let L := fun u v r s => accel (family g k 0 s) (inverseField (family g k 0 s)) d F p u v r
  have hz (r : I4) : L a b r 0 = 0 ∧ L i j r 0 = 0 := by
    simp [L,family_at_zero,ha,hb]
  have he (l m : I4) : HasDerivAt (fun s =>
      family g k 0 s d (F p) l m * L i j l s * L a b m s) 0 0 := by
    have H : DifferentiableAt ℝ (fun s => family g k 0 s d (F p) l m) 0 := by
      unfold family
      fun_prop
    have D (u v : X) (r : I4) : DifferentiableAt ℝ (L u v r) 0 := accel_diff hg hk u v r
    apply ((H.hasDerivAt.fun_mul (D i j l).hasDerivAt).fun_mul (D a b m).hasDerivAt).congr_deriv
    simp only [(hz m).1,(hz l).2,mul_zero,zero_mul,add_zero]
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => he l m))
  unfold bend pair
  simpa only [Finset.sum_const_zero,bend,pair,coordinateForm_eval,eval,L] using H

end Twisted.Atlas.Leaf
end

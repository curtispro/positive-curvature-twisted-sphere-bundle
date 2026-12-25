import FamReturnAssembly
import FamCylinder
import FamTautological

/-! Radial duality on the actual perturbed cylinder. Pulling the chart
    velocities back by the inverse parametrization gives (1,0) and (0,X).
    The radial correction can also be made without assuming any background
    metric, by using the intrinsic covector dt on the regular set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Twisted.Glide
open Return7 Kernel9 Atlas Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
  (hf : SmoothForward A) (hi : SmoothInverse A)

abbrev coords := OrbitCoordinates.of_injective (angular ha p hf hi).injective

theorem core_charts : (coords ha p hf hi).CoreCharts := (angular ha p hf hi).coreCharts

theorem regular_charts : (coords ha p hf hi).RegularCharts := regular_atlas ha p hf hi

theorem readT {t : ℝ} (ht : regular t) (q : Label) :
    pull A t q ((cylinder ha p hf hi).T t q) = (1,0) :=
  (along_path hf hi (τ:=id) (σ:=fun _ => q)
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)) ht rfl rfl).2

theorem readX {t : ℝ} (ht : regular t) (q : Label) :
    pull A t q ((cylinder ha p hf hi).X t q) = (0,field a p q.val) :=
  (along_path hf hi (τ:=fun _ => t) (σ:=fun s => flow a p s q)
    ((hasDerivAt_const (0:ℝ) t).prodMk (flow_deriv ha p q)) ht rfl (start _ _ _)).2

theorem read_pair {t : ℝ} (ht : regular t) (q : Label) (u v : ℝ) :
    pull A t q (u • (cylinder ha p hf hi).T t q + v • (cylinder ha p hf hi).X t q) =
    (u,v • field a p q.val) := by
  rw [map_add,map_smul,map_smul,readT ha p hf hi ht,readX ha p hf hi ht]
  ext <;> simp

theorem radial_read {t : ℝ} (ht : regular t) (q : Label) (u : Atlas.X) :
    form .radial ((cylinder ha p hf hi).chart t q) ((cylinder ha p hf hi).point t q) u =
      (pull A t q u).1 := by
  let b := cylinder ha p hf hi
  let c := b.chart t q
  let x := b.point t q
  have hw : Atlas.w x ≠ 0 := (angular ha p hf hi).nonzero (q := q) ht (.refl _ _)
  have hD := ((Hopf.coord_smooth c hw).differentiableAt (by simp)).hasFDerivAt.fst
  have hI := ((inverseMap_smooth hi c hw).differentiableAt (by simp)).hasFDerivAt.fst
  exact DFunLike.congr_fun (hD.unique hI) u

/-- The metric identity in the inverse chart coordinates. Its angular
    bilinear form need not be diagonal and may vary through the gluing. -/
def SplitFormula (b : Cylinder) (A : ℝ → Label ≃ Label) (g : Tensor)
    (H : ℝ → Label → Atlas.X →ₗ[ℝ] Atlas.X →ₗ[ℝ] ℝ) : Prop :=
  ∀ t q, regular t → ∀ u v,
    eval g (b.chart t q) (b.point t q) u v =
      (pull A t q u).1 * (pull A t q v).1 + H t q (pull A t q u).2 (pull A t q v).2

theorem dual_from_split {g : Tensor} {H : ℝ → Label → Atlas.X →ₗ[ℝ] Atlas.X →ₗ[ℝ] ℝ}
    (hg : SplitFormula (cylinder ha p hf hi) A g H) :
    Return7.Dual (cylinder ha p hf hi) g := by
  constructor <;> intro t q ht <;> unfold Cylinder.pull <;>
    rw [hg t q ht] <;> simp only [readT ha p hf hi ht,readX ha p hf hi ht,map_zero,
      LinearMap.zero_apply,mul_one,mul_zero,add_zero]

/-- The tensor dt² itself is needed only on the regular set. The cutoff
    multiplying it below is identically zero near both cores. -/
def radialSq : Tensor := pair .radial .radial (fun _ _ => 1)

theorem radialSq_dual : Return7.Dual (cylinder ha p hf hi) radialSq := by
  constructor <;> intro t q ht <;> unfold Cylinder.pull radialSq <;>
    simp only [eval_pair,radial_read ha p hf hi ht] <;>
    simp only [readT ha p hf hi ht,readX ha p hf hi ht,mul_one,mul_zero]
  exact value_selected (fun _ _ => 1) ht (A t q)

end Twisted.Glide

namespace Twisted.Glide
open Return7 Kernel9 Atlas Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (p : ℝ)
  (hf : SmoothForward A) (hi : SmoothInverse A)

theorem background_dual {d : Data} (m : Background.Model d) : Return7.Dual d.b d.g :=
  ⟨fun t q ht => (m.flat_gram t q ht).1,fun t q ht => (m.flat_gram t q ht).2.2.1⟩

/-- It is enough to realize the sum of the radial square and an arbitrary
    homogeneous angular quadratic form in actual inverse coordinates.
    The mixed pairing is obtained by polarization. -/
theorem dual_from_squares {g gi : Tensor} (hg : IsMetric g gi)
    {H : ℝ → Label → Atlas.X → ℝ} (h0 : ∀ t q, H t q 0 = 0)
    (hsq : ∀ t q, regular t → ∀ u,
      eval g ((cylinder ha p hf hi).chart t q) ((cylinder ha p hf hi).point t q) u u =
        (pull A t q u).1 ^ 2 + H t q (pull A t q u).2) :
    Return7.Dual (cylinder ha p hf hi) g := by
  constructor
  · intro t q ht
    unfold Cylinder.pull
    rw [hsq t q ht,readT ha p hf hi ht]
    simp [h0]
  · intro t q ht
    let b := cylinder ha p hf hi
    have h := hsq t q ht (b.T t q + b.X t q)
    rw [eval_diagonal_sum,hg.eval_symm _ _ (b.X t q) (b.T t q),
      hsq t q ht,hsq t q ht,map_add] at h
    simp only [b,readT ha p hf hi ht,readX ha p hf hi ht,Prod.fst_add,Prod.snd_add,
      add_zero,zero_add,h0] at h
    unfold Cylinder.pull
    linarith only [h]

/-- Only local regularity away from the cores is necessary for the
    auxiliary tensor. The gain is that no metric realization is required. -/
theorem radialSq_smooth {n : ℕ} {x : Atlas.X} {U : Atlas.X → Atlas.X}
    (hu : ContDiffAt ℝ n U x) (hw : Atlas.w x ≠ 0) (c : Chart) (j : I4) :
    ContDiffAt ℝ n (fun y => dualRow radialSq c y (U y) j) x := by
  unfold dualRow
  apply ContDiffAt.sum
  intro i _
  have hei : ContDiff ℝ n (fun z : Atlas.X => z i) := by fun_prop
  have hc : SmoothField (fun _ _ => 1) := ⟨fun _ => 1,fun _ => contDiff_const,fun _ _ => rfl⟩
  exact (contDiffAt_infty.mp (pair_smooth_regular .radial .radial hc c hw i j) n).mul
    (hei.contDiffAt.comp x hu)

theorem radialSq_variation {v : FieldOnCylinder} (hv : SmoothField v) (hs : InteriorSupport v) :
    Variation ((coords ha p hf hi).square radialSq OrbitPoint.T v) := by
  let r := coords ha p hf hi
  refine ⟨?_, r.square_symm _ _ _,r.square_compatible
    (pair_compatible _ _ _) _ (fun _ _ => rfl) _⟩
  intro c i j n
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : r.read c x = none
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [r.square_zero (core_charts ha p hf hi) radialSq OrbitPoint.T hs c x hx]
      with y hy
    exact hy i j
  have hw : Atlas.w x ≠ 0 := fun h => hx ((angular ha p hf hi).radialCharts.none.mpr h)
  obtain ⟨u,hr,hu⟩ := regular_charts ha p hf hi c x hx
  obtain ⟨f,hf',he⟩ := hv
  have h₁ := (hf' n).contDiffAt.comp x ((hu n).1.prodMk (hu n).2.1)
  have h₂ := radialSq_smooth (hu n).2.2.1 hw c
  apply ((h₁.mul (h₂ i)).mul (h₂ j)).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simp only [OrbitCoordinates.square,hy,Function.comp_apply,he]

end Twisted.Glide

namespace Twisted.Glide
open Return7 End8 Kernel9 Atlas Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {a : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a)
    {N : ℕ} (hn : 3 ≤ N) (hf : SmoothForward A) (hi : SmoothInverse A)
    {l r : Label → ℝ} {Q : Label → Label} {k g gi : Atlas.Tensor}

local notation "bₙ" => cylinder ha (scaled N) hf hi
local notation "oₙ" => coords ha (scaled N) hf hi

include hn in
theorem kernel_of_split {H : ℝ → Label → Atlas.X → ℝ}
    (hg : IsMetric g gi) (h0 : ∀ t q, H t q 0 = 0)
    (hsq : ∀ t q, regular t → ∀ u, eval g ((bₙ).chart t q) ((bₙ).point t q) u u =
        (pull A t q u).1 ^ 2 + H t q (pull A t q u).2)
    (hk : Atlas.Variation k)
    (ht : Tangential bₙ k (tilted l minus) (fun q => tilted r plus (Q q)))
    (hl : ∀ t q, l ((bₙ).φ t q) = l q) (hsl : SmoothLabel l)
    (hr : ∀ t q, r ((bₙ).φ t q) = r q) (hsr : SmoothLabel r)
    (hQ : ∀ t q, Q ((bₙ).φ t q) = (bₙ).φ t (Q q))
    (hsQ : ∃ R : Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n R) ∧
      ∀ q : Label, R q.val = (Q q).val) :
    ∃ h₁ : Atlas.Tensor, Atlas.Variation h₁ ∧
      (∀ t q, regular t → (bₙ).lin h₁ t q = 0) ∧
      (∀ c x, (oₙ).read c x = none → ∀ᶠ y in 𝓝 x, ∀ i j, h₁ c y i j = k c y i j) ∧
      (∀ t q, regular t → (bₙ).pull h₁ (bₙ).X (bₙ).X t q = (bₙ).pull k (bₙ).X (bₙ).X t q) ∧
      (∀ t q, regular t → (bₙ).pull h₁ (bₙ).T (bₙ).X t q = 0) :=
  assemble_kernel ha hn rfl oₙ (core_charts _ _ _ _) (regular_charts _ _ _ _)
    hg.variation (dual_from_squares _ _ _ _ hg h0 hsq)
    hk ht hl hsl hr hsr hQ hsQ

/- Stronger form specialized to the actual cylinder. The smoothness
    and kernel computation here are independent of background curvature,
    positivity and the choice of auxiliary metric. -/
include hn in
theorem kernel_from_tangential (hk : Atlas.Variation k)
    (ht : Tangential bₙ k (tilted l minus) (fun q => tilted r plus (Q q)))
    (hl : ∀ t q, l ((bₙ).φ t q) = l q) (hsl : SmoothLabel l)
    (hr : ∀ t q, r ((bₙ).φ t q) = r q) (hsr : SmoothLabel r)
    (hQ : ∀ t q, Q ((bₙ).φ t q) = (bₙ).φ t (Q q))
    (hsQ : ∃ R : Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n R) ∧
      ∀ q : Label, R q.val = (Q q).val) :
    ∃ h₁ : Atlas.Tensor, Atlas.Variation h₁ ∧
      (∀ t q, regular t → (bₙ).lin h₁ t q = 0) ∧
      (∀ c x, Atlas.w x = 0 → ∀ᶠ y in 𝓝 x, ∀ i j, h₁ c y i j = k c y i j) ∧
      (∀ t q, regular t → (bₙ).pull h₁ (bₙ).X (bₙ).X t q = (bₙ).pull k (bₙ).X (bₙ).X t q) ∧
      (∀ t q, regular t → (bₙ).pull h₁ (bₙ).T (bₙ).X t q = 0) := by
  let h := N_return ha hn
  let C : Solution (bₙ).φ (tilted l minus) := h.leftSolution hl
  let D : Solution (bₙ).φ (fun q => tilted r plus (Q q)) := h.rightSolution hr Q hQ
  have hC : SmoothLabel C.u := left_smooth_label ha h hl hsl
  have hD : SmoothLabel D.u := right_smooth_label ha h hr hsr hQ hsQ
  have hv := radialSq_variation ha (scaled N) hf hi (correction_smooth hC hD)
    (correction_support C D)
  have he := fill_entries oₙ C D (radialSq_dual ha (scaled N) hf hi) ht
  refine ⟨fill oₙ radialSq k C D,?_,he.kernel,
    fun c x hx => fill_germ oₙ (core_charts _ _ _ _) radialSq k C D c x
      ((angular _ _ _ _).radialCharts.none.mpr hx),
    fun t q h' => (he.xx t q h').trans (ht.xx t q h').symm,he.tx⟩
  exact ⟨fun c i j n => (hk.smooth c i j n).add (hv.smooth c i j n),
    fun c x i j => congrArg₂ (· + ·) (hk.symmetry c x i j) (hv.symmetry c x i j),
    compatible_add hk.transition hv.transition⟩

end Twisted.Glide

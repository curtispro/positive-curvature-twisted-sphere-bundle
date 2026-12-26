import GeoKoszulGamma

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! Joint continuity of the rescaled curvature expression at zero parameter.
No inverse with a vanishing denominator is introduced by this rescaling. -/

namespace Twisted.Geo.Koszul
open Filter Topology

private theorem sixEval_cont (z : Six) (u : ℝ × Six → Six)
    (A : ℝ × Six → Idx → Idx → ℝ)
    (hu : ∀ i, ContinuousAt (fun p => u p i) (0,z))
    (hA : ∀ i j, ContinuousAt (fun p => A p i j) (0,z)) :
    ContinuousAt (fun p => sixEval (u p) (A p)) (0,z) := by
  unfold sixEval
  repeat' first | apply ContinuousAt.add | exact (hu _).mul (hA _ _)

private theorem sixSquare_cont (z : Six) (u : ℝ × Six → Six)
    (A : ℝ × Six → Components)
    (hu : ∀ i, ContinuousAt (fun p => u p i) (0,z))
    (hA : ∀ i j k l, ContinuousAt (fun p => A p i j k l) (0,z)) :
    ContinuousAt (fun p => sixSquare (u p) (A p)) (0,z) :=
  sixEval_cont z u (fun p i j => sixEval (u p) (A p i j)) hu
    (fun i j => sixEval_cont z u (fun p => A p i j) hu (hA i j))

theorem scaledForm_cont {t : ℝ} (ht : regular t) (q : Label) (v : Form) (c : ℝ) (z : Six) :
    ContinuousAt (fun p : ℝ × Six => scaledForm ht q v c p.1 p.2) (0,z) := by
  have hz (i : Fin 6) : ContinuousAt (fun p : ℝ × Six => p.2 i) (0,z) :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hh : ContinuousAt (fun p : ℝ × Six => flatProfile ht q v p.1) (0,z) :=
    (flat_cont ht q v).comp (f:=fun p : ℝ × Six => p.1) (x:=((0:ℝ),z)) continuousAt_fst
  have hr (k l : Idx) : ContinuousAt (fun p : ℝ × Six => rowProfile ht q v k l p.1) (0,z) :=
    (row_cont ht q v k l).comp (f:=fun p : ℝ × Six => p.1) (x:=((0:ℝ),z)) continuousAt_fst
  have hA (i j k l : Idx) : ContinuousAt
      (fun p : ℝ × Six => curvature ht q (family v p.1) i j k l) (0,z) :=
    (curvature_cont ht q v i j k l).comp (f:=fun p : ℝ × Six => p.1) (x:=((0:ℝ),z)) continuousAt_fst
  have hg (i j : Idx) : ContinuousAt
      (fun p : ℝ × Six => atMat ht q (family v p.1) i j) (0,z) := by
    simp only [atMat,Matrix.of_apply,family,map_add,map_mul,scalar_at]
    fun_prop
  have h₁ := sixSquare_cont z (fun p => flatScale 0 p.2)
    (fun p => curvature ht q (family v p.1))
    (by intro i; fin_cases i <;> simp [flatScale] <;> fun_prop) hA
  have h₂ := sixSquare_cont z (fun p => restScale p.1 p.2)
    (fun p => gramCurv (atMat ht q (family v p.1)))
    (by intro i; fin_cases i <;> simp [restScale] <;> fun_prop)
    (fun i j k l => ((hg i k).mul (hg j l)).sub ((hg i l).mul (hg j k)))
  unfold scaledForm adjust
  refine ContinuousAt.sub (ContinuousAt.sub (ContinuousAt.add
    (ContinuousAt.add (hh.mul ((hz 0).pow 2)) ?_) h₁) ?_) (continuousAt_const.mul h₂)
  · exact (continuousAt_const.mul (hz 0)).mul
      (((((hr 2 1).mul (hz 3)).add ((hr 3 1).mul (hz 4))).sub
        ((hr 2 0).mul (hz 1))).sub ((hr 3 0).mul (hz 2)))
  · exact ((hA 0 1 2 3).add (hA 2 3 0 1)).mul
      (((hz 1).mul (hz 4)).sub ((hz 2).mul (hz 3)))

/-! Uniform positivity in the perturbation parameter on a compact sphere
of directions. Only local positivity in the product filter is required. -/
theorem stable_pos (F : ℝ → (Fin 6 → ℝ) → ℝ)
    (hom : ∀ s a z, F s (a • z) = a^2 * F s z)
    (h : ∀ z, 0 < ‖z‖ →
      ∀ᶠ p : ℝ × (Fin 6 → ℝ) in (𝓝[≠] 0) ×ˢ 𝓝 z, 0 < F p.1 p.2) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z, z ≠ 0 → 0 < F s z := by
  let K := Metric.sphere (0 : Fin 6 → ℝ) 1
  have hc : IsCompact K := isCompact_sphere _ _
  have hu : ∀ᶠ p : ℝ × (Fin 6 → ℝ) in (𝓝[≠] 0) ×ˢ 𝓝ˢ K, 0 < F p.1 p.2 := by
    apply hc.mem_prod_nhdsSet_of_forall
    intro z hz
    apply h
    rw [show ‖z‖ = 1 from by simpa [K,Metric.mem_sphere] using hz]
    exact zero_lt_one
  filter_upwards [hu.curry] with s hs
  intro z hz
  have he : ‖z‖⁻¹ • z ∈ K := by
    unfold K
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hz
  have hp : 0 < F s (‖z‖⁻¹ • z) := hs.self_of_nhdsSet _ he
  rw [hom] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem stable_nonneg (F : ℝ → (Fin 6 → ℝ) → ℝ)
    (hom : ∀ s a z, F s (a • z) = a^2 * F s z)
    (h : ∀ z, 0 < ‖z‖ →
      ∀ᶠ p : ℝ × (Fin 6 → ℝ) in (𝓝[≠] 0) ×ˢ 𝓝 z, 0 < F p.1 p.2) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z, 0 ≤ F s z := by
  filter_upwards [stable_pos F hom h] with s hs
  intro z
  by_cases hz : z = 0
  · have he : F s 0 = 0 := by simpa using hom s 0 0
    rw [hz,he]
  · exact (hs z hz).le

/-! All pairs with positive Gram determinant. There is no graph condition. -/
open PolarCalculation Filter Topology

variable {t : ℝ} (ht : regular t) (q : Label)

def area (g : Form) (x y : Idx → ℝ) : ℝ :=
  graphPair ht q g x x * graphPair ht q g y y -
    graphPair ht q g x y * graphPair ht q g y x

def values (g : Form) : Set ℝ :=
  {r | ∃ x y, 0 < area ht q g x y ∧
    r = wedgeSquare x y (curvature ht q g) / area ht q g x y}

def fiberMin (g : Form) : ℝ := sInf (values ht q g)

theorem adjusted_plane (δ : ℝ) (n : Fin 3 → R) (c s : ℝ)
    (hd : (atMat ht q (family (variation (physical δ) n) s)).det ≠ 0)
    (x y : Idx → ℝ) :
    let v := variation (physical δ) n
    let g := family v s
    scaledForm ht q v c s (flatScale s (minors x y)) =
      wedgeSquare x y (curvature ht q g) - c * s^2 * area ht q g x y := by
  let z := physical δ
  let v := variation z n
  let g := family v s
  have hf : tk ht q g 0 1 = s ^ 2 * flatProfile ht q v s := by
    simp only [g,v,z,flat_factor,physical_kernel,map_zero,mul_zero,zero_div,zero_add]
  have ex := exchange_tk ht q z n s
  have h₁ : tk ht q g 0 2 = -(s * rowProfile ht q v 2 0 s) :=
    (tk_skew ht q z n s 2 0).trans (congrArg Neg.neg (row_factor ht q v s 2 (Or.inl rfl)))
  have h₂ : tk ht q g 0 3 = -(s * rowProfile ht q v 3 0 s) :=
    (tk_skew ht q z n s 3 0).trans (congrArg Neg.neg (row_factor ht q v s 3 (Or.inl rfl)))
  have he := adjust_eq s _ _ _ _ _ c (curvature ht q g)
    (gramCurv (atMat ht q g)) _ (plucker x y) hf h₁ h₂
    (row_factor ht q v s 2 (Or.inr rfl)) (row_factor ht q v s 3 (Or.inr rfl))
    (ex 0 2 hd) (ex 0 3 hd) (ex 2 1 hd) (ex 3 1 hd)
  rw [sixSquare_gram] at he
  exact he

theorem test_planes (δ : ℝ) (n : Fin 3 → R) :
    let v := variation (physical δ) n
    ∃ r : ℝ → ℝ, (∀ᶠ s in 𝓝[≠] 0, r s ∈ values ht q (family v s)) ∧
      Tendsto (fun s => r s / s^2) (𝓝[≠] 0) (𝓝 (geomQ δ t q)) := by
  let v := variation (physical δ) n
  obtain ⟨x,y,a,b,he⟩ := (geomQ_minimum δ ht q).2
  refine ⟨fun s => graphSection ht q (family v s) s x y a b,?_,?_⟩
  · filter_upwards [(tendsto_order.mp (gram_limit ht q v x y a b)).1 0 zero_lt_one] with s hs
    exact ⟨planeX t s x y,planeY t s a b,hs,rfl⟩
  · rw [← he]
    exact graph_limit ht q δ n x y a b

theorem planes_lower (δ : ℝ) (n : Fin 3 → R) (c : ℝ) (hc : c < geomQ δ t q) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ r ∈ values ht q (family (variation (physical δ) n) s),
      c * s^2 ≤ r := by
  let v := variation (physical δ) n
  have ha : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z, 0 ≤ scaledForm ht q v c s z := by
    apply stable_nonneg
    · exact fun s a z => adjust_hom s _ _ _ _ _ c _ _ a z
    · intro z hz
      have he := (tendsto_order.mp (scaledForm_cont ht q v c z).tendsto).1 0
        (scaledForm_pos ht q δ n c hc z hz)
      rw [nhds_prod_eq] at he
      exact he.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  filter_upwards [ha,det_eventually ht q v] with s hs hd
  rintro r ⟨x,y,hp,rfl⟩
  apply (le_div_iff₀ hp).2
  have hh := hs (flatScale s (minors x y))
  rw [adjusted_plane ht q δ n c s hd x y] at hh
  exact sub_nonneg.mp hh

/-- The infimum over all planes is taken before the limit in s. -/
theorem fiber_limit (δ : ℝ) (n : Fin 3 → R) :
    Tendsto (fun s => fiberMin ht q (family (variation (physical δ) n) s) / s^2)
      (𝓝[≠] 0) (𝓝 (geomQ δ t q)) := by
  obtain ⟨r,hr,hl⟩ := test_planes ht q δ n
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    filter_upwards [planes_lower ht q δ n b hb,hr,self_mem_nhdsWithin] with s hs hmem hn
    exact hab.trans_le ((le_div_iff₀ (sq_pos_of_ne_zero (show s ≠ 0 from hn))).2
      (le_csInf ⟨_,hmem⟩ hs))
  · intro b hb
    filter_upwards [planes_lower ht q δ n _ (sub_lt_self _ zero_lt_one),hr,
      (tendsto_order.mp hl).2 b hb] with s hs hmem hu
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (csInf_le ⟨_,hs⟩ hmem) (sq_nonneg _)) hu

end Twisted.Geo.Koszul

/-!
# Positivity of the perturbed metric matrix at each regular orbit point

A common two-sided parameter neighborhood works for all vectors in a fixed
tangent space.  This does not assert uniformity as the point approaches a core.
-/

namespace Twisted.Geo.Koszul
open Filter Topology PolarCalculation

variable {t : ℝ} (ht : regular t) (q : Label)

theorem family_symm (z : Slice) (n : Fin 3 → R) (s : ℝ) :
    (atMat ht q (family (variation z n) s)).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem back_posDef : (atMat ht q back).PosDef := by
  have h : atMat ht q back = Matrix.diagonal ![1,1,f₁ t ^ 2,f₂ t ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atMat,back]
  rw [h]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> simp [sq_pos_of_pos (f₁_pos ht),sq_pos_of_pos (f₂_pos ht)]

private theorem posDef_near_zero (A : ℝ → Matrix Idx Idx ℝ)
    (ha : ∀ i j, Continuous (fun s => A s i j))
    (hsym : ∀ s, (A s).IsSymm) (h0 : (A 0).PosDef) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (A s).PosDef := by
  let W := {x : ℝ × (Idx → ℝ) | 0 < dotProduct x.2 ((A x.1).mulVec x.2)}
  have ho : IsOpen W := by
    apply isOpen_lt continuous_const
    simp only [dotProduct,Matrix.mulVec]
    apply continuous_finset_sum
    intro i _
    refine ((continuous_apply i).comp continuous_snd).mul ?_
    apply continuous_finset_sum
    intro j _
    exact ((ha i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  let K := Metric.sphere (0 : Idx → ℝ) 1
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ W := by
    rintro ⟨s,v⟩ ⟨hs,hv⟩
    change s = 0 at hs
    subst s
    have hn : v ≠ 0 := by
      intro h
      change v ∈ Metric.sphere (0 : Idx → ℝ) 1 at hv
      simp [h] at hv
    change 0 < dotProduct v ((A 0).mulVec v)
    simpa only [star_trivial] using h0.2 v hn
  obtain ⟨U,V,hU,_,hu,hv,hprod⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact K from isCompact_sphere _ _) ho hsub
  filter_upwards [hU.mem_nhds (hu (Set.mem_singleton 0))] with s hs
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact congrArg (fun B : Matrix Idx Idx ℝ => B i j) (hsym s)
  · intro v hn
    let a : ℝ := ‖v‖⁻¹
    have he : a • v ∈ K := by
      unfold K
      rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hn
    have hp : 0 < dotProduct (a • v) ((A s).mulVec (a • v)) :=
      hprod (show (s,a • v) ∈ U ×ˢ V from ⟨hs,hv he⟩)
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq] at hp
    rw [star_trivial]
    exact pos_of_mul_pos_right hp (sq_nonneg a)

theorem family_posDef (z : Slice) (n : Fin 3 → R) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (atMat ht q (family (variation z n) s)).PosDef := by
  apply posDef_near_zero _ _ (family_symm ht q z n)
  · rw [family_zero]
    exact back_posDef ht q
  · intro i j
    simp only [atMat,Matrix.of_apply,family,map_add,map_mul,scalar_at]
    fun_prop

end Twisted.Geo.Koszul

/-! Positive Gram determinant is equivalent to a nonzero exterior product.
We use the orthogonal component multiplied by the squared norm of x, so
the argument needs no division. -/
namespace Twisted.Geo.Koszul

variable {t : ℝ} (ht : regular t) (q : Label)

private theorem pair_dot (g : Form) (x y : Idx → ℝ) :
    graphPair ht q g x y = dotProduct x ((atMat ht q g).mulVec y) := by
  simp only [graphPair,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  poly_close

private theorem pair_pos (g : Form) (hg : (atMat ht q g).PosDef)
    (x : Idx → ℝ) (hx : x ≠ 0) : 0 < graphPair ht q g x x := by
  rw [pair_dot]
  simpa only [star_trivial] using hg.2 x hx

private theorem minors_sub (x y : Idx → ℝ) (a b : ℝ) :
    minors x (a • y - b • x) = a • minors x y := by
  funext i
  fin_cases i <;> simp [minors,minor] <;> poly_close

private theorem pair_project (g : Form) (x y : Idx → ℝ) :
    let z := graphPair ht q g x x • y - graphPair ht q g x y • x
    graphPair ht q g z z = graphPair ht q g x x * area ht q g x y := by
  simp only [area,pair_dot,Matrix.mulVec_sub,Matrix.mulVec_smul,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  poly_close

theorem area_pos_iff (g : Form) (hg : (atMat ht q g).PosDef) (x y : Idx → ℝ) :
    0 < area ht q g x y ↔ minors x y ≠ 0 := by
  constructor
  · intro hp hz
    rw [area,← sixSquare_gram,hz] at hp
    simp [sixSquare,sixEval] at hp
  · intro hm
    have hx : x ≠ 0 := by
      rintro rfl
      apply hm
      funext i
      fin_cases i <;> simp [minors,minor]
    have ha := pair_pos ht q g hg x hx
    let z := graphPair ht q g x x • y - graphPair ht q g x y • x
    have hz : z ≠ 0 := by
      intro hz
      have hh : minors x z ≠ 0 := by
        rw [show z = _ from rfl,minors_sub]
        exact smul_ne_zero ha.ne' hm
      apply hh
      rw [hz]
      funext i
      fin_cases i <;> simp [minors,minor]
    have hp := pair_pos ht q g hg z hz
    rw [show graphPair ht q g z z = _ from pair_project ht q g x y] at hp
    exact pos_of_mul_pos_right hp ha.le

end Twisted.Geo.Koszul

/-!
# Section 5 at the round reference

Read the perturbed metric itself, take the infimum of sectional
curvature over all pairs of positive area, then take the two-sided
second-order limit. Only after those operations take the two integrals.
-/
namespace Twisted.Geo
open First9 PolarCalculation Filter Topology

def readMetric (k : Atlas.Tensor)
    (h : ∀ i j, Kernel9.RegularField (fun t q => atlasMatrix k t q i j)) :
    Koszul.Form := fun i j => liftR (h i j)

def roundLine (δ s : ℝ) : Koszul.Form :=
  readMetric (Atlas.family roundCylinder (h₁ δ) 0 s) (family_represents δ s).regularEntry

theorem roundLine_eq (δ s : ℝ) :
    roundLine δ s = Koszul.family (Koszul.variation (physical δ) normalBlock) s :=
  funext fun i => funext fun j => (family_represents δ s).entry i j

variable {t : ℝ}

theorem roundLine_pos (δ : ℝ) (ht : regular t) (q : Label) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (Koszul.atMat ht q (roundLine δ s)).PosDef := by
  simp only [roundLine_eq]
  exact Koszul.family_posDef ht q (physical δ) normalBlock

def minRatio (δ : ℝ) (ht : regular t) (q : Label) (s : ℝ) :=
  Koszul.fiberMin ht q (roundLine δ s) / s^2

def coefficient (δ : ℝ) : FieldOnCylinder := by
  classical
  exact fun t q => if ht : regular t then limUnder (𝓝[≠] (0 : ℝ)) (minRatio δ ht q) else 0

theorem minRatio_limit (δ : ℝ) (ht : regular t) (q : Label) :
    Tendsto (minRatio δ ht q) (𝓝[≠] 0) (𝓝 (geomQ δ t q)) := by
  unfold minRatio
  simp only [roundLine_eq]
  exact Koszul.fiber_limit ht q δ normalBlock

theorem coefficient_eq (δ : ℝ) : coefficient δ = geomQ δ := by
  funext t q
  by_cases ht : regular t
  · rw [coefficient,dif_pos ht]
    exact (minRatio_limit δ ht q).limUnder_eq
  · simp only [coefficient,geomQ,dif_neg ht]

theorem coefficient_limit (δ : ℝ) (ht : regular t) (q : Label) :
    Tendsto (minRatio δ ht q) (𝓝[≠] 0) (𝓝 (coefficient δ t q)) := by
  rw [coefficient_eq]
  exact minRatio_limit δ ht q

def sectionMean (δ : ℝ) (q : Label) (i : Side) :=
  (∫ s in (0:ℝ)..(2 * Real.pi), moment i (coefficient δ) (Hopf.spin s q)) / (2 * Real.pi)

theorem sectionMean_eq (δ : ℝ) (q : Label) (i : Side) :
    sectionMean δ q i = geomMean δ q i := by rw [sectionMean,coefficient_eq]; rfl

theorem both_means (q : Label) (hq : special q) :
    1/2 < sectionMean width q .minus ∧ 1/2 < sectionMean width q .plus := by
  rw [sectionMean_eq,sectionMean_eq]
  exact mean_both q hq

def roundReference (d : Data) : Data :=
  { reference d width with Q := coefficient width }

theorem round_bound (d : Data) : ∃ C, OpenRadial (roundReference d).Q C := by
  simp only [roundReference,coefficient_eq]
  exact geomQ_open width_spec.1 width_spec.2.1

end Twisted.Geo

/-!
# Attainment of the minimum over all two-planes

The unit Plücker quadric is compact. We construct a spanning pair for
every point by selecting any nonvanishing coordinate. Normalizing a
nonzero bivector preserves the quotient of the two quadratic forms.
-/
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
  fin_cases i <;> fin_cases k <;> dsimp [minors,minor,rowX,rowY,skew] <;>
    (try simp) <;> grind only

private theorem minors_scale (a : ℝ) (x y : Idx → ℝ) :
    minors (a • x) y = a • minors x y := by
  funext k
  fin_cases k <;> simp [minors,minor] <;> poly_close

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
  poly_close

private theorem sixSquare_fixed_cont (A : Components) : Continuous (fun z => sixSquare z A) := by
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
  (sixSquare_fixed_cont (curvature ht q g)).continuousOn.div
    (sixSquare_fixed_cont (gramCurv (atMat ht q g))).continuousOn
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

/-!
# The Levi-Civita connection of the regular cylinder metric

The two Koszul identities use only skew symmetry of the bracket.
For the spin frame we raise the covectors using the actual inverse
metric and recover the first-kind curvature from metric compatibility.
No differentiation of a pointwise inverse across a singularity is used.
-/
namespace Twisted.Geo.Koszul
open Filter Topology

/-- Twice the lower connection, allowing any skew bracket pairing. -/
def symbols (B : Vec → Form) (g : Form) (i j : Idx) : Vec := fun k =>
  dir i (g j k) + dir j (g i k) - dir k (g i j) -
  B (g i) j k + B (g j) k i + B (g k) i j

theorem symbols_metric {B : Vec → Form} (hB : ∀ v i j, B v i j = -B v j i)
    {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    symbols B g i j k + symbols B g i k j = 2 * dir i (g j k) := by
  unfold symbols
  rw [hg k j,hB (g i) k j,hB (g j) k i,hB (g k) j i,two_mul]
  abel

theorem symbols_torsion {B : Vec → Form} (hB : ∀ v i j, B v i j = -B v j i)
    {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    symbols B g i j k - symbols B g j i k = 2 * B (g k) i j := by
  unfold symbols
  rw [hg j i,hB (g i) j k,hB (g j) k i,hB (g k) j i,two_mul]
  abel

theorem bracket_skew (u : Vec) (i j : Idx) : bracket u i j = -bracket u j i := by
  fin_cases i <;> fin_cases j <;> simp [bracket]

theorem gamma_metric_compat {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    gamma g i j k + gamma g i k j = 2 * dir i (g j k) :=
  symbols_metric bracket_skew hg i j k

theorem gamma_torsion_free {g : Form} (hg : ∀ i j, g i j = g j i) (i j k : Idx) :
    gamma g i j k - gamma g j i k = 2 * bracket (g k) i j :=
  symbols_torsion bracket_skew hg i j k

abbrev PointVec := Idx → ℝ

/-- Structure coefficients of the unnormalized T,K,I,J frame. -/
def structureCoeff : Idx → Idx → PointVec :=
  ![![0,0,0,0],![0,0,![0,0,0,2],![0,0,-2,0]],
    ![0,![0,0,0,-2],0,![0,2,0,0]],![0,![0,0,2,0],![0,-2,0,0],0]]

variable {t : ℝ} (ht : regular t) (q : Label)

theorem bracket_eval (u : Vec) (i j : Idx) :
    atR ht q (bracket u i j) = ∑ m, atR ht q (u m) * structureCoeff i j m := by
  fin_cases i <;> fin_cases j <;> simp [bracket,structureCoeff,Fin.sum_univ_four,mul_comm]

/-- The lower symbols as regular scalar fields. -/
def first (g : Form) (i j : Idx) : Vec := fun k => scalar (1/2) * gamma g i j k

/-- Components in the moving frame of the covariant derivative of eⱼ in direction eᵢ. -/
def raised (g : Form) (i j : Idx) : PointVec :=
  (atMat ht q g)⁻¹.mulVec (fun k => atR ht q (first g i j k))

def lower (g : Form) (v : PointVec) := (atMat ht q g).mulVec v

def metricPair (g : Form) (u v : PointVec) := dotProduct (lower ht q g u) v

theorem first_at (g : Form) (i j k : Idx) :
    atR ht q (first g i j k) = atR ht q (gamma g i j k) / 2 := by
  rw [first,map_mul,scalar_at]
  poly_close

theorem lower_raised {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j k : Idx) :
    lower ht q g (raised ht q g i j) k = atR ht q (first g i j k) := by
  unfold lower raised
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

theorem lower_injective {g : Form} (hd : (atMat ht q g).det ≠ 0) :
    Function.Injective (lower ht q g) := by
  intro x y h
  have he := congrArg (fun v => ((atMat ht q g)⁻¹).mulVec v) h
  simpa only [lower,Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec] using he

theorem raised_metric {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j k : Idx) :
    lower ht q g (raised ht q g i j) k + lower ht q g (raised ht q g i k) j =
      atR ht q (dir i (g j k)) := by
  rw [lower_raised ht q hd,lower_raised ht q hd,first_at,first_at,
    ← add_div,← map_add,gamma_metric_compat hg,map_mul,at_two]
  poly_close

theorem raised_torsion {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j : Idx) :
    raised ht q g i j - raised ht q g j i = structureCoeff i j := by
  apply lower_injective ht q hd
  rw [show lower ht q g (raised ht q g i j - raised ht q g j i) =
      lower ht q g (raised ht q g i j) - lower ht q g (raised ht q g j i)
      from Matrix.mulVec_sub _ _ _]
  funext k
  rw [Pi.sub_apply,lower_raised ht q hd,lower_raised ht q hd,first_at,first_at,
    ← sub_div,← map_sub,gamma_torsion_free hg,map_mul,at_two,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),bracket_eval]
  rfl

theorem raised_pair {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j k l : Idx) :
    metricPair ht q g (raised ht q g i j) (raised ht q g k l) =
      pair ht q g (gamma g i j) (gamma g k l) / 4 := by
  unfold metricPair dotProduct pair
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [lower_raised ht q hd, first_at]
  simp only [raised,Matrix.mulVec,dotProduct,first_at,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  poly_close

theorem first_deriv (g : Form) (i j l k : Idx) :
    atR ht q (dir i (first g j l k)) = atR ht q (dir i (gamma g j l k)) / 2 := by
  fin_cases i <;> simp [dir,first] <;> poly_close

theorem bracket_first {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    (∑ m, structureCoeff i j m * lower ht q g (raised ht q g m l) k) =
      atR ht q (bracket (fun m => gamma g m l k) i j) / 2 := by
  rw [bracket_eval,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  rw [lower_raised ht q hd, first_at]
  poly_close

/-- The first-kind curvature formula. Differentiating a lowered connection
    coefficient costs the pairing with the derivative of the last basis vector. -/
def firstCurvature (g : Form) (i j k l : Idx) : ℝ :=
  atR ht q (dir i (first g j l k)) - atR ht q (dir j (first g i l k)) -
    (∑ m, structureCoeff i j m * lower ht q g (raised ht q g m l) k) -
    metricPair ht q g (raised ht q g j l) (raised ht q g i k) +
    metricPair ht q g (raised ht q g i l) (raised ht q g j k)

theorem firstCurvature_eq {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j k l : Idx) :
    firstCurvature ht q g i j k l = curvature ht q g i j k l := by
  rw [firstCurvature,first_deriv,first_deriv,bracket_first ht q hd,
    raised_pair ht q hd,raised_pair ht q hd,curvature,linear,map_sub,map_sub]
  poly_close

end Twisted.Geo.Koszul

/-! The four cylinder derivations are the directional derivatives in the
actual chart frame, including the radial shear in the relabelling. -/
namespace Twisted.Geo
open Kernel9 Filter Topology
open scoped ContDiff

/-- The four trajectories through a regular point, expressed in the ambient
space of the cylinder. -/
def framePath (t : ℝ) (q : Label) (i : Koszul.Idx) (s : ℝ) : ℝ × Atlas.X :=
  ![(t+s,q.val),(t,(Hopf.spin s q).val),(t,(End8.spinI s q).val),
    (t,(Gauge9.spinJ s q).val)] i

def frameVelocity (q : Label) (i : Koszul.Idx) : ℝ × Atlas.X :=
  ![(1,0),(0,Hopf.generator q.val),(0,End8.generatorI q.val),
    (0,Gauge9.generatorJ q.val)] i

private theorem spinJ_start (q : Label) : Gauge9.spinJ 0 q = q := by
  apply Subtype.ext
  simp [Gauge9.spinJ,Gauge9.rotateJ]

@[simp] theorem framePath_zero (t : ℝ) (q : Label) (i : Koszul.Idx) :
    framePath t q i 0 = (t,q.val) := by
  fin_cases i <;> simp [framePath,Hopf.spin_zero,End8.spinI_zero,spinJ_start]

theorem framePath_hasDerivAt (t : ℝ) (q : Label) (i : Koszul.Idx) :
    HasDerivAt (framePath t q i) (frameVelocity q i) 0 := by
  have h (v : Atlas.X) : HasDerivAt (fun s => Real.cos s • q.val + Real.sin s • v) v 0 := by
    have hd := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
      ((Real.hasDerivAt_sin 0).smul_const v)
    simpa only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] using hd
  have hk := Hopf.spin_hasDerivAt q 0
  rw [Hopf.spin_zero] at hk
  fin_cases i
  · exact ((hasDerivAt_id' (0:ℝ)).const_add t).prodMk (hasDerivAt_const (0:ℝ) q.val)
  · exact (hasDerivAt_const (0:ℝ) t).prodMk hk
  · exact (hasDerivAt_const (0:ℝ) t).prodMk (h (End8.generatorI q.val))
  · exact (hasDerivAt_const (0:ℝ) t).prodMk (h (Gauge9.generatorJ q.val))

theorem frameVelocity_frame (q : Label) (i : Koszul.Idx) :
    Relabel.frame q (frameVelocity q i) = unitFrame i := by
  have h := Hopf.σ₀_unit q
  unfold Hopf.σ₀ at h
  fin_cases i <;> simp [Relabel.frame,Relabel.Frame.mk.injEq,unitFrame,frameVelocity,
    Hopf.σ₁,Hopf.σ₂,Hopf.σ₃,Hopf.generator,End8.generatorI,Gauge9.generatorJ] <;>
    (repeat' apply And.intro) <;> first | ring1 | linear_combination h

section
open Atlas Relabel

variable {t : ℝ} (ht : regular t) (q : Label)
include ht

end

variable {t : ℝ} (ht : regular t) (q : Label)
include ht

theorem frameVelocity_dir (i : Koszul.Idx) {f : FieldOnCylinder} (hf : RegularField f)
    {F : ℝ × Atlas.X → ℝ} (hF : DifferentiableAt ℝ F (t,q.val))
    (he : ∀ r (p : Label), regular r → F (r,p.val) = f r p) :
    fderiv ℝ F (t,q.val) (frameVelocity q i) = atR ht q (Koszul.dir i (liftR hf)) := by
  have hs : DifferentiableAt ℝ F (framePath t q i 0) := by rw [framePath_zero]; exact hF
  have hd := (hs.hasFDerivAt.comp_hasDerivAt 0 (framePath_hasDerivAt t q i)).deriv
  rw [framePath_zero] at hd
  fin_cases i
  · have hs := hF.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val))
    have hu : (fun r => F (r,q.val)) =ᶠ[𝓝 t] (fun r => f r q) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using he r q hr
    change fderiv ℝ F (t,q.val) (1,0) = atR ht q (D (liftR hf))
    rw [D_lift]
    exact hs.deriv.symm.trans hu.deriv_eq
  · change _ = atR ht q (U (liftR hf))
    rw [U_lift,← hd]
    change deriv (fun s => F (t,(Hopf.spin s q).val)) 0 = _
    simp only [he t _ ht]
    rfl
  · change _ = atR ht q (L (liftR hf))
    rw [L_lift,← hd]
    change deriv (fun s => F (t,(End8.spinI s q).val)) 0 = _
    simp only [he t _ ht]
    rfl
  · change _ = atR ht q (M (liftR hf))
    rw [M_lift,← hd]
    change deriv (fun s => F (t,(Gauge9.spinJ s q).val)) 0 = _
    simp only [he t _ ht]
    rfl

end Twisted.Geo

/-! Attainment and the two actual period means with a single choice of width. -/
namespace Twisted.Geo
open First9 PolarCalculation Filter Topology Koszul
variable {t : ℝ}

/-- The first-kind curvature formula evaluated on every independent pair.
The six minors are in the order 01,02,03,21,31,23. -/
def sectionValues (ht : regular t) (q : Label) (g : Form) : Set ℝ :=
  {r | ∃ x y, minors x y ≠ 0 ∧
    r = wedgeSquare x y (firstCurvature ht q g) / area ht q g x y}

theorem sectionValues_eq (ht : regular t) (q : Label) (g : Form)
    (hg : (atMat ht q g).PosDef) :
    sectionValues ht q g = values ht q g := by
  have h : firstCurvature ht q g = curvature ht q g :=
    funext fun i => funext fun j => funext fun k => funext fun l =>
      firstCurvature_eq ht q hg.det_pos.ne' i j k l
  simp only [sectionValues,values,h,area_pos_iff ht q g hg]

theorem minimum_attained (δ : ℝ) (ht : regular t) (q : Label) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (atMat ht q (roundLine δ s)).PosDef ∧
      IsLeast (sectionValues ht q (roundLine δ s)) (fiberMin ht q (roundLine δ s)) := by
  filter_upwards [roundLine_pos δ ht q] with s hs
  rw [sectionValues_eq ht q _ hs]
  exact ⟨hs, fiber_attained ht q _ hs,
    fun _ hr => csInf_le (values_compact ht q _ hs).bddBelow hr⟩

end Twisted.Geo

namespace Twisted.Geo.Koszul
open Filter Topology
variable {t : ℝ} (ht : regular t) (q : Label)

/-- To differentiate a raised coefficient, solve the differentiated
    linear system g Γ′ = (g Γ)′ − g′ Γ. -/
def raisedDir (g : Form) (i j l : Idx) : PointVec :=
  (atMat ht q g)⁻¹.mulVec (fun k => atR ht q (dir i (first g j l k)) -
    ∑ m, atR ht q (dir i (g k m)) * raised ht q g j l m)

theorem lower_raisedDir {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    lower ht q g (raisedDir ht q g i j l) k =
      atR ht q (dir i (first g j l k)) -
      ∑ m, atR ht q (dir i (g k m)) * raised ht q g j l m := by
  unfold lower raisedDir
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

/-- This derivative is independent of which smooth path represents the
    specified first derivatives of the metric and the lower symbols. -/
theorem raisedDir_derivative {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l : Idx)
    {x : ℝ} {A : ℝ → Matrix Idx Idx ℝ} {v : ℝ → PointVec}
    (hA : A x = atMat ht q g) (hv : ∀ k, v x k = atR ht q (first g j l k))
    (hs : ∀ k m, ContDiffAt ℝ 1 (fun s => A s k m) x)
    (hA' : ∀ k m, HasDerivAt (fun s => A s k m) (atR ht q (dir i (g k m))) x)
    (hv' : ∀ k, HasDerivAt (fun s => v s k) (atR ht q (dir i (first g j l k))) x)
    (k : Idx) :
    HasDerivAt (fun s => (A s)⁻¹.mulVec (v s) k) (raisedDir ht q g i j l k) x := by
  let w := fun s => (A s)⁻¹.mulVec (v s)
  have hx : (A x).det ≠ 0 := hA.symm ▸ hd
  have he : w x = raised ht q g j l := by
    unfold w raised
    rw [hA,show v x = fun m => atR ht q (first g j l m) from funext hv]
  have hm : ContDiffAt ℝ 1 (fun s => (A s).det) x := by
    simp only [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.mul contDiffAt_const
    apply contDiffAt_prod
    exact fun m _ => hs (σ m) m
  have hw : ∀ a, DifferentiableAt ℝ (fun s => w s a) x := by
    intro a
    unfold w Matrix.mulVec dotProduct
    apply DifferentiableAt.fun_sum
    intro m _
    exact ((Atlas.inverse_contDiffAt (n:=1) hs hx a m).differentiableAt (by simp)).mul
      (hv' m).differentiableAt
  let d := fun a => deriv (fun s => w s a) x
  have hdw : d = raisedDir ht q g i j l := by
    apply lower_injective ht q hd
    funext a
    rw [lower_raisedDir ht q hd]
    have H : HasDerivAt (fun s => ∑ m, A s a m * w s m)
        (∑ m, (atR ht q (dir i (g a m)) * w x m + A x a m * d m)) x := by
      apply HasDerivAt.fun_sum
      exact fun m _ => (hA' a m).fun_mul (hw m).hasDerivAt
    have H' : (fun s => ∑ m, A s a m * w s m) =ᶠ[𝓝 x] (fun s => v s a) := by
      filter_upwards [hm.continuousAt.eventually (isOpen_ne.mem_nhds hx)] with s h
      change (A s).mulVec ((A s)⁻¹.mulVec (v s)) a = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
        Matrix.one_mulVec]
    have e := (H.congr_of_eventuallyEq H'.symm).unique (hv' a)
    rw [Finset.sum_add_distrib,hA,he] at e
    exact eq_sub_of_add_eq' e
  rw [← hdw]
  exact (hw k).hasDerivAt

def nested (g : Form) (i j l : Idx) : PointVec :=
  raisedDir ht q g i j l + ∑ m, raised ht q g j l m • raised ht q g i m

/-- R(eᵢ,eⱼ)eₗ computed by iterated covariant derivatives in the moving frame. -/
def connectionCurvature (g : Form) (i j l : Idx) : PointVec :=
  nested ht q g i j l - nested ht q g j i l -
    ∑ m, structureCoeff i j m • raised ht q g m l

theorem metricPair_swap {g : Form} (hg : ∀ i j, g i j = g j i) (u v : PointVec) :
    metricPair ht q g u v = metricPair ht q g v u := by
  simp only [metricPair,lower,Matrix.mulVec,dotProduct,atMat,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hg i j]
  poly_close

theorem lower_nested {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    lower ht q g (nested ht q g i j l) k =
      atR ht q (dir i (first g j l k)) -
      metricPair ht q g (raised ht q g j l) (raised ht q g i k) := by
  rw [metricPair_swap ht q hg]
  have h : lower ht q g (nested ht q g i j l) k =
      lower ht q g (raisedDir ht q g i j l) k +
      ∑ m, raised ht q g j l m * lower ht q g (raised ht q g i m) k := by
    simp only [lower,nested,Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_smul,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,lower_raisedDir ht q hd,metricPair,dotProduct,show ∀ x y z : ℝ, x - y + z = x - (y - z) by intros; poly_close,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [← raised_metric ht q hg hd i k m]
  poly_close

theorem lower_curvature {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j k l : Idx) :
    lower ht q g (connectionCurvature ht q g i j l) k = curvature ht q g i j k l := by
  have h : lower ht q g (connectionCurvature ht q g i j l) k =
      lower ht q g (nested ht q g i j l) k - lower ht q g (nested ht q g j i l) k -
      ∑ m, structureCoeff i j m * lower ht q g (raised ht q g m l) k := by
    simp only [lower,connectionCurvature,Matrix.mulVec_sub,Matrix.mulVec_sum,Matrix.mulVec_smul,
      Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,lower_nested ht q hg hd,lower_nested ht q hg hd,
    ← firstCurvature_eq ht q hd,firstCurvature]
  poly_close

def IsLeviCivita (g : Form) (C : Idx → Idx → PointVec) : Prop :=
  (∀ i j, C i j - C j i = structureCoeff i j) ∧
  (∀ i j k, lower ht q g (C i j) k + lower ht q g (C i k) j = atR ht q (dir i (g j k)))

theorem raised_leviCivita {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) :
    IsLeviCivita ht q g (raised ht q g) :=
  ⟨raised_torsion ht q hg hd, raised_metric ht q hg hd⟩

theorem leviCivita_unique {g : Form} (hd : (atMat ht q g).det ≠ 0)
    {p r : Idx → Idx → PointVec}
    (hp : IsLeviCivita ht q g p) (hr : IsLeviCivita ht q g r) : p = r := by
  have h (i j k : Idx) : lower ht q g (p i j) k - lower ht q g (p j i) k =
      lower ht q g (r i j) k - lower ht q g (r j i) k := by
    simpa only [lower,Matrix.mulVec_sub,Pi.sub_apply] using
      congrArg (fun v => lower ht q g v k) ((hp.1 i j).trans (hr.1 i j).symm)
  funext i j
  apply lower_injective ht q hd
  funext k
  linarith only [h i j k,h i k j,h j k i,
    hp.2 i j k,hp.2 j i k,hp.2 k i j, hr.2 i j k,hr.2 j i k,hr.2 k i j]

/-- The actual regular family has the unique Levi-Civita symbols above.
    The neighborhood in the parameter can depend on the orbit point. -/
theorem physical_connection (δ : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := family (variation (physical δ) normalBlock) s
      (atMat ht q g).PosDef ∧
      (∀ C, IsLeviCivita ht q g C ↔ C = raised ht q g) ∧
      (∀ i j k, lower ht q g (raised ht q g i j) k = atR ht q (gamma g i j k) / 2) ∧
      (∀ i j k l, lower ht q g (connectionCurvature ht q g i j l) k =
        curvature ht q g i j k l) := by
  filter_upwards [family_posDef ht q (physical δ) normalBlock] with s hs
  let g := family (variation (physical δ) normalBlock) s
  have hg : ∀ i j, g i j = g j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : (atMat ht q g).det ≠ 0 := hs.det_pos.ne'
  have hc := raised_leviCivita ht q hg hd
  refine ⟨hs,fun C => ⟨fun h => leviCivita_unique ht q hd h hc,?_⟩,?_,
    lower_curvature ht q hg hd⟩
  · rintro rfl
    exact hc
  · intro i j k
    exact (lower_raised ht q hd i j k).trans (first_at ht q g i j k)

end Twisted.Geo.Koszul

/-! A nonzero neighborhood of the special levels with both bounds.
No perturbed family is required for this conclusion. -/
namespace Twisted.Geo
open First9 PolarCalculation Filter Topology Weighted Atlas

/-- A reference record. Only the flow, Clairaut function and Q enter
the limiting comparisons. Auxiliary correction slots are unused. -/
def base : Data where
  b := Relabel.cylinder
  g := roundCylinder
  h₁ := First9.first
  kBand := 0
  Q := coefficient width
  scale := 0
  F := 0
  cut := 0
  β := 0
  δ := 1/8
  δpos := by norm_num
  δsmall := by norm_num

theorem base_bound : ∃ C, OpenRadial base.Q C := round_bound base
theorem base_matched : Matched (actualMeans base) := both_means

theorem radius :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ EndMargin base (2*r) := by
  obtain ⟨_,hQ⟩ := base_bound
  exact reference_radius hQ (fun _ => rfl) (fun _ _ _ => rfl) base_matched

end Twisted.Geo

import FamCoreBackContinuous

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2100000

/-! Linearity of the intrinsic part, and the vanishing derivative of
the two acceleration products at a totally geodesic flat. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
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
  poly_close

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
    refine Finset.sum_congr rfl fun l _ => ?_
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

/-! Exact first variation on a flat leaf. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

structure Parallel (g : Tensor) (d : Chart) (F : X → X) (p i j : X) : Prop where
  ii : accel g (inverseField g) d F p i i = 0
  ij : accel g (inverseField g) d F p i j = 0
  ji : accel g (inverseField g) d F p j i = 0
  jj : accel g (inverseField g) d F p j j = 0

theorem bend_zero {a b i j : X} (ha : accel g (inverseField g) d F p a b = 0) :
    bend g k d F p a b i j 0 = 0 := by simp [bend,pair,family_at_zero,ha]

theorem first_variation (hg : IsMetric g h) (hk : Variation k) (hf : ContDiffAt ℝ 3 F p)
    {i j : X} (ha : Parallel g d F p i j) (hl : intrinsic g d F p i j = 0)
    (hu : areaSquared g d (F p) (transD F p i) (transD F p j) = 1) :
    HasDerivAt (frameSection g k 0 d (F p,transD F p i,transD F p j))
      (intrinsic k d F p i j) 0 := by
  let A := fun s => areaSquared (family g k 0 s) d (F p) (transD F p i) (transD F p j)
  have hA : DifferentiableAt ℝ A 0 := by
    simp only [A,areaSquared,eval_family]
    fun_prop
  have hz : A 0 = 1 := by simp only [A,family_at_zero,hu]
  have hl' := (((hasDerivAt_id' (0:ℝ)).mul_const (intrinsic k d F p i j)).fun_add
    (bend_deriv hg hk ha.ij ha.ji)).fun_sub (bend_deriv hg hk ha.ii ha.jj)
  have hd := hl'.fun_div hA.hasDerivAt (ne_of_eq_of_ne hz one_ne_zero)
  apply HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_)
  · filter_upwards [nearby hg hk] with s hs
    simp only [frameSection,sectionalAt_directional hs,gauss hs hf,intrinsic_family hg.variation hk hf,
      hl,zero_add,bend,A]
  · simp only [bend_zero ha.ij,bend_zero ha.ii,hz,zero_mul,one_mul,mul_one,sub_zero,add_zero,
      one_pow,div_one]

theorem along_line {f : X → ℝ} (hd : DifferentiableAt ℝ f p) (v : X) :
    deriv (fun s : ℝ => f (p + s • v)) 0 = fderiv ℝ f p v := by
  have h : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv

theorem along_twice (hk : Variation k) (hf : ContDiffAt ℝ 3 F 0) (a b w z : X) :
    deriv (fun r : ℝ => deriv (fun s : ℝ => coeff k d F a b (r • z + s • w)) 0) 0 =
      D₂ k d F 0 a b w z := by
  let f := coeff k d F a b
  have he : (fun r : ℝ => deriv (fun s : ℝ => f (r • z + s • w)) 0) =ᶠ[𝓝 0]
       fun r => D₁ k d F (r • z) a b w := by
    have hh : Tendsto (fun r : ℝ => r • z) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul continuous_const :
        Continuous (fun r : ℝ => r • z)).tendsto 0)
    filter_upwards [hh.eventually (hf.eventually (by simp))] with r hr
    exact along_line ((coeff_smooth hk hr a b).differentiableAt (by norm_num)) w
  refine he.deriv_eq.trans ?_
  simpa only [zero_add] using along_line (D₁_diff (d:=d) hk hf a b w) z

theorem D₂_swap (hk : Variation k) (hf : ContDiffAt ℝ 3 F p) (a b w z : X) :
    D₂ k d F p a b w z = D₂ k d F p a b z w := by
  have h := coeff_smooth (d:=d) hk hf a b
  have H := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  unfold D₂ D₁
  rw [fderiv_clm_apply H (differentiableAt_const w), fderiv_clm_apply H (differentiableAt_const z)]
  simpa using h.isSymmSndFDerivAt (by norm_num) z w

theorem coeff_swap (hk : Variation k) (F : X → X) (a b : X) :
    coeff k d F a b = coeff k d F b a := by
  funext x
  simp only [coeff,coordinateForm_eval,eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hk.symmetry]
  ring

theorem intrinsic_eq (hk : Variation k) (hf : ContDiffAt ℝ 3 F p) (i j : X) :
    intrinsic k d F p i j = D₂ k d F p i j j i - D₂ k d F p j j i i / 2 -
      D₂ k d F p i i j j / 2 := by
  have hh : D₂ k d F p j i i j = D₂ k d F p i j j i := by
    rw [D₂_swap hk hf]
    unfold D₂ D₁
    rw [coeff_swap hk F j i]
  unfold intrinsic
  rw [hh]
  poly_close

end Twisted.Atlas.Leaf

/-! Intrinsic curvature of the pullback to a leaf. The chart is held
fixed over a neighborhood and may differ from the preferred chart. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

def sheet (r s : ℝ) : X := r • e 0 + s • e 1

theorem pull_tt (hk : Variation k) (hf : ContDiffAt ℝ 3 F 0) (a b : X) :
    deriv (deriv (fun r => coeff k d F a b (sheet r 0))) 0 = D₂ k d F 0 a b (e 0) (e 0) := by
  have he (r : ℝ) : deriv (fun s : ℝ => coeff k d F a b (r • e 0 + s • e 0)) 0 =
      deriv (fun y => coeff k d F a b (sheet y 0)) r := by
    simpa only [sheet,zero_smul,add_zero,add_smul] using
      (deriv_comp_const_add (fun y => coeff k d F a b (sheet y 0)) r (0 : ℝ))
  simpa only [he] using along_twice (d:=d) hk hf a b (e 0) (e 0)

theorem pull_xx (hk : Variation k) (hf : ContDiffAt ℝ 3 F 0) (a b : X) :
    deriv (deriv (fun s => coeff k d F a b (sheet 0 s))) 0 = D₂ k d F 0 a b (e 1) (e 1) := by
  have he (r : ℝ) : deriv (fun s : ℝ => coeff k d F a b (r • e 1 + s • e 1)) 0 =
      deriv (fun y => coeff k d F a b (sheet 0 y)) r := by
    simpa only [sheet,zero_smul,zero_add,add_zero,add_smul] using
      (deriv_comp_const_add (fun y => coeff k d F a b (sheet 0 y)) r (0 : ℝ))
  simpa only [he] using along_twice (d:=d) hk hf a b (e 1) (e 1)

structure LeafData (b : Cylinder) (t : ℝ) (q : Label) (d : Chart) (F : X → X) : Prop where
  smooth : ContDiffAt ℝ 3 F 0
  read : ∀ k, Variation k → ∀ᶠ z : ℝ × ℝ in 𝓝 0,
    coeff k d F (e 0) (e 0) (sheet z.1 z.2) = b.pull k b.T b.T (t+z.1) (b.φ z.2 q) ∧
    coeff k d F (e 0) (e 1) (sheet z.1 z.2) = b.pull k b.T b.X (t+z.1) (b.φ z.2 q) ∧
    coeff k d F (e 1) (e 1) (sheet z.1 z.2) = b.pull k b.X b.X (t+z.1) (b.φ z.2 q)

variable {b : Cylinder} {t : ℝ} {q : Label}

theorem LeafData.lin (L : LeafData b t q d F) (hk : Variation k) :
    intrinsic k d F 0 (e 0) (e 1) = b.lin k t q := by
  have h := L.read k hk
  have ht : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ : (fun r => coeff k d F (e 1) (e 1) (sheet r 0)) =ᶠ[𝓝 0]
      fun r => b.pull k b.X b.X (t+r) q := by
    filter_upwards [ht.eventually h] with r hr
    simpa only [b.start] using hr.2.2
  have h₂ : (fun s => coeff k d F (e 0) (e 0) (sheet 0 s)) =ᶠ[𝓝 0]
      fun s => b.pull k b.T b.T t (b.φ s q) := by
    filter_upwards [hs.eventually h] with s hp
    simpa only [add_zero] using hp.1
  have h₃ : (fun r => deriv (fun s => coeff k d F (e 0) (e 1) (sheet r s)) 0) =ᶠ[𝓝 0]
      fun r => along b.φ (b.pull k b.T b.X (t+r)) q := by
    filter_upwards [ht.eventually h.eventually_nhds] with r hr
    apply EventuallyEq.deriv_eq
    have H : Tendsto (fun s : ℝ => (r,s)) (𝓝 0) (𝓝 (r,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (H.eventually hr).mono fun _ hv => hv.2.1
  have hx := along_twice (d:=d) hk L.smooth (e 0) (e 1) (e 1) (e 0)
  unfold sheet at h₃
  rw [intrinsic_eq hk L.smooth,← pull_tt hk L.smooth, ← pull_xx hk L.smooth,← hx,
    h₃.deriv_eq, h₁.deriv.deriv_eq, h₂.deriv.deriv_eq, Cylinder.lin,along_twice_curve]
  have ht' (v : ℝ → ℝ) : deriv (fun r => v (t+r)) = fun r => deriv v (t+r) :=
    funext fun r => deriv_comp_const_add v t r
  rw [ht' (fun y => b.pull k b.X b.X y q)]
  rw [congrFun (ht' (deriv (fun y => b.pull k b.X b.X y q))) 0,
    congrFun (ht' (fun y => along b.φ (b.pull k b.T b.X y) q)) 0,add_zero]

end Twisted.Atlas.Leaf

set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

def Units (g : Tensor) (d : Chart) (F : X → X) :=
  ∀ᶠ y in 𝓝 (0:X), coeff g d F (e 0) (e 0) y = 1 ∧
    coeff g d F (e 0) (e 1) y = 0 ∧ coeff g d F (e 1) (e 1) y = 1

def Dual (g : Tensor) (d : Chart) (F : X → X) :=
  ∀ j : I4, 2 ≤ j.val → ∃ r s : ℝ, ∀ᶠ x : ℝ × ℝ in 𝓝 0,
    coeff g d F (e 0) (e j) (sheet x.1 x.2) = r ∧
    coeff g d F (e 1) (e j) (sheet x.1 x.2) = s

theorem axis_zero (hg : Variation g) (hf : ContDiffAt ℝ 3 F 0) (a b : X)
    {u : ℝ} (he : ∀ᶠ x : ℝ × ℝ in 𝓝 0, coeff g d F a b (sheet x.1 x.2) = u) :
    D₁ g d F 0 a b (e 0) = 0 ∧ D₁ g d F 0 a b (e 1) = 0 := by
  have h (v : X) (h : (fun s : ℝ => coeff g d F a b (s • v)) =ᶠ[𝓝 0] fun _ => u) :
      D₁ g d F 0 a b v = 0 := by
    have hh := along_line ((coeff_smooth (d:=d) hg hf a b).differentiableAt (by norm_num)) v
    simp only [zero_add] at hh
    exact hh.symm.trans (h.deriv_eq.trans (deriv_const _ _))
  have ht : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨h _ ((ht.eventually he).mono (fun x hx => by simpa [sheet] using hx)),
         h _ ((hs.eventually he).mono (fun x hx => by simpa [sheet] using hx))⟩

theorem constant_part {a b : X} {r : ℝ}
    (he : ∀ᶠ x in 𝓝 (0:X), coeff g d F a b x = r) (w z : X) :
    D₁ g d F 0 a b w = 0 ∧ D₂ g d F 0 a b w z = 0 := by
  have h : (fun x => D₁ g d F x a b w) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [he.eventually_nhds] with x hx
    have hc : coeff g d F a b =ᶠ[𝓝 x] fun _ => r := hx
    simp [D₁,hc.fderiv_eq]
  exact ⟨h.self_of_nhds, by simp [D₂,h.fderiv_eq]⟩

theorem Units.parallel (hg : IsMetric g (inverseField g)) (hf : ContDiffAt ℝ 3 F 0)
    (hf' : Function.Surjective (fderiv ℝ F 0))
    (hu : Units g d F) (hd : Dual g d F) : Parallel g d F 0 (e 0) (e 1) := by
  have h0 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 0) (r:=1) (hu.mono fun _ h => h.1)
  have h1 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 1) (r:=0) (hu.mono fun _ h => h.2.1)
  have h2 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 1) (b:=e 1) (r:=1) (hu.mono fun _ h => h.2.2)
  have h3 (v : X) : D₁ g d F 0 (e 1) (e 0) v = 0 := by
    unfold D₁
    rw [coeff_swap hg.variation F]
    exact (h1 v v).1
  have haux (j : I4) : (D₁ g d F 0 (e 0) (e j) (e 0) = 0 ∧
      D₁ g d F 0 (e 0) (e j) (e 1) = 0) ∧
      D₁ g d F 0 (e 1) (e j) (e 0) = 0 ∧ D₁ g d F 0 (e 1) (e j) (e 1) = 0 := by
    by_cases h : 2 ≤ j.val
    · obtain ⟨r,s,he⟩ := hd j h
      exact ⟨axis_zero hg.variation hf _ _ (u:=r) (he.mono fun _ h => h.1),
        axis_zero hg.variation hf _ _ (u:=s) (he.mono fun _ h => h.2)⟩
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> first | decide | exact absurd (by decide) h) with rfl | rfl
    · exact ⟨⟨(h0 _ 0).1,(h0 _ 0).1⟩,h3 _,h3 _⟩
    · exact ⟨⟨(h1 _ 0).1,(h1 _ 0).1⟩,(h2 _ 0).1,(h2 _ 0).1⟩
  have hz (a b : X) (he : ∀ j : I4, coordinateForm g d (F 0) (transD F 0 (e j))
      (accel g (inverseField g) d F 0 a b) = 0) : accel g (inverseField g) d F 0 a b = 0 := by
    apply hg.eq_of_pairings d (F 0)
    intro v
    obtain ⟨w,rfl⟩ := hf' v
    rw [← sum_basis w]
    unfold transD at he
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      he,smul_zero,Finset.sum_const_zero,map_zero]
  have H₀ (w : X) := (h0 w w).1
  have H₁ (w : X) := (h1 w w).1
  have H₂ (w : X) := (h2 w w).1
  constructor <;> apply hz <;> intro j <;> obtain ⟨⟨ha,hb⟩,hc,hd'⟩ := haux j <;>
    rw [accel_pair hg hf] <;> simp only [ha,hb,hc,hd',H₀,H₁,H₂,h3,add_zero,sub_zero,zero_div]

theorem Units.flat (hg : Variation g) (hf : ContDiffAt ℝ 3 F 0) (hu : Units g d F) :
    intrinsic g d F 0 (e 0) (e 1) = 0 ∧
      areaSquared g d (F 0) (transD F 0 (e 0)) (transD F 0 (e 1)) = 1 := by
  have h0 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 0) (r:=1) (hu.mono fun _ h => h.1)
  have h1 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 1) (r:=0) (hu.mono fun _ h => h.2.1)
  have h2 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 1) (b:=e 1) (r:=1) (hu.mono fun _ h => h.2.2)
  constructor
  · rw [intrinsic_eq hg hf,(h1 _ _).2,(h2 _ _).2,(h0 _ _).2]
    norm_num
  · obtain ⟨hh,hj,hl⟩ := hu.self_of_nhds
    simp only [coeff,coordinateForm_eval] at hh hj hl
    norm_num [areaSquared,hh,hj,hl]

end Twisted.Atlas.Leaf

/-! A full-rank local parametrization whose first two axes are the
radial and deformed geodesic fields. -/
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

def label (a p : ℝ) (q : Label) (x : X) : Label :=
  flow a p (x 1) (End8.spinI (x 2) (Gauge9.spinJ (x 3) q))

def coord (a p t : ℝ) (q : Label) (x : X) : Params := (t+x 0,(label a p q x).val)

def mapAt (A : ℝ → Label ≃ Label) (c : Chart) (a p t : ℝ) (q : Label) :=
  fixedMap A c ∘ coord a p t q

@[simp] theorem j0 (q : Label) : Gauge9.spinJ 0 q = q := by
  apply Subtype.ext
  simp [Gauge9.spinJ,Gauge9.rotateJ]

@[simp] theorem label_zero (a p : ℝ) (q : Label) : label a p q 0 = q := by
  simp [label,End8.spinI_zero,start]

@[simp] theorem coord_zero (a p t : ℝ) (q : Label) : coord a p t q 0 = (t,q.val) := by
  simp [coord]

@[simp] theorem label_sheet (a p r s : ℝ) (q : Label) :
    label a p q (sheet r s) = flow a p s q := by simp [label,sheet,e,End8.spinI_zero]

theorem smooth (ha : 0 < a) (p t : ℝ) (q : Label) :
    ContDiff ℝ ∞ (coord a p t q) := by
  have hj : ContDiff ℝ ∞ (fun x : X => (Gauge9.spinJ (x 3) q).val) := by
    change ContDiff ℝ ∞ (fun x : X => Gauge9.rotateJ (x 3) q.val)
    unfold Gauge9.rotateJ
    fun_prop
  have hi := End8.rotateI_smooth.comp (f:=fun x : X =>
    (x 2,(Gauge9.spinJ (x 3) q).val)) ((contDiff_apply ℝ ℝ 2).prodMk hj)
  have hu := (contDiff_infty.mpr (Schedule.Spin.F_smooth ha p)).comp (f:=fun x : X =>
    (x 1,(End8.spinI (x 2) (Gauge9.spinJ (x 3) q)).val)) ((contDiff_apply ℝ ℝ 1).prodMk hi)
  exact (show ContDiff ℝ ∞ (fun x : X => t+x 0) by fun_prop).prodMk hu

def Valid (A : ℝ → Label ≃ Label) (c : Chart) (a p t : ℝ) (q : Label) (x : X) :=
  regular (t+x 0) ∧ Hopf.primary c.1 (A (t+x 0) (label a p q x)).val ≠ 0

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "z" => (coord a p t q)

include ha hf in
theorem Valid.near {x : X} (hx : Valid A c a p t q x) : ∀ᶠ y in 𝓝 x, Valid A c a p t q y := by
  have h := (smooth ha p t q).continuous.continuousAt (x:=x)
  have he := (forwardExt_smooth hf hx.1 (label a p q x)).continuousAt.comp (f:=z) h
  have hn := (Hopf.primary_smooth c.1).continuous.continuousAt.comp he
  simp only [Function.comp_def,coord,forwardExt_eq] at hn
  exact (h.fst.eventually (Ioo_mem_nhds hx.1.1 hx.1.2)).and (hn.eventually_ne hx.2)

include ha hf hi in
theorem Valid.point {x : X} (hx : Valid A c a p t q x) :
    SamePoint ((Cyl).chart (t+x 0) (label a p q x)) ((Cyl).point (t+x 0) (label a p q x)) c (F x) := by
  rw [mapAt,Function.comp_apply,coord,fixedMap_eq]
  exact parameter_rep (q:=A (t+x 0) (label a p q x)) hx.1 hx.2

include ha hf hi in
theorem Valid.smooth {x : X} (hx : Valid A c a p t q x) : ContDiffAt ℝ ∞ F x := by
  have h : z x ∈ frameDomain Cyl c :=
    ⟨label a p q x,rfl,hx.1,(samePoint_iff_change.mp (hx.point ha hf hi)).1⟩
  exact ((angular ha p hf hi).fixedMap_smooth hf h).comp x (LeafChart.smooth ha p t q).contDiffAt

include ha hf hi in
theorem Valid.recover {x : X} (hx : Valid A c a p t q x) :
    inverseMap A c (F x) = z x :=
  (angular ha p hf hi).inverseMap_recover hx.1 (hx.point ha hf hi)

include ha hf hi in
theorem Valid.nonzero {x : X} (hx : Valid A c a p t q x) : Atlas.w (F x) ≠ 0 :=
  (angular ha p hf hi).nonzero hx.1 (hx.point ha hf hi)

include ha hf hi in
theorem Valid.velocity {x : X} (hx : Valid A c a p t q x) (v : X) :
    fderiv ℝ (inverseMap A c) (F x) (transD F x v) = fderiv ℝ z x v := by
  have he : inverseMap A c ∘ F =ᶠ[𝓝 x] z :=
    (hx.near ha hf).mono fun _ hy => hy.recover ha hf hi
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((inverseMap_smooth hi c (hx.nonzero ha hf hi)).differentiableAt (by simp))
    ((hx.smooth ha hf hi).differentiableAt (by simp))] at hd
  exact congrArg (fun L : X →L[ℝ] Params => L v) hd

end Twisted.LeafChart

set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)

include ha in
theorem axis {x v : X} {u : Params}
    (hd : HasDerivAt (fun s : ℝ => Z (x + s • v)) u 0) :
    fderiv ℝ Z x v = u := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact (((smooth ha p t q).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (by simp)).unique hd

include ha in
theorem dt (p t : ℝ) (q : Label) (x : X) :
    fderiv ℝ (coord a p t q) x (e 0) = (1,0) := by
  apply axis ha
  simpa [coord,label,e] using
    (((hasDerivAt_id' (0:ℝ)).const_add (x 0)).const_add t).prodMk
      (hasDerivAt_const (0:ℝ) (label a p q x).val)

include ha in
theorem dx (p t : ℝ) (q : Label) (x : X) :
    fderiv ℝ (coord a p t q) x (e 1) = (0,field a p (label a p q x).val) := by
  apply axis ha
  have hd := flow_deriv_at ha p (x 1) (End8.spinI (x 2) (Gauge9.spinJ (x 3) q))
  have hh := hd.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (x 1)) (by simp)
  simpa [coord,label,e,Function.comp_def] using
    (hasDerivAt_const (0:ℝ) (t+x 0)).prodMk hh

def vec (q : Label) (j : I4) := if j = 2 then End8.generatorI q.val else Gauge9.generatorJ q.val

def turn (q : Label) (j : I4) (r : ℝ) : Label :=
  if j = 2 then End8.spinI r q else Gauge9.spinJ r q

@[simp] theorem turn_zero (q : Label) (j : I4) : turn q j 0 = q := by
  simp [turn,End8.spinI_zero]

theorem turn_deriv (q : Label) (j : I4) :
    HasDerivAt (fun r => (turn q j r).val) (vec q j) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (vec q j))
  simp only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] at h
  by_cases he : j = 2 <;> simpa only [vec,turn,he,if_pos,if_neg] using h

theorem shifted (p t r s : ℝ) (q : Label) (j : I4) (hj : 2 ≤ j.val) (u : ℝ) :
    coord a p t q (sheet r s + u • e j) = (t+r,(flow a p s (turn q j u)).val) := by
  fin_cases j <;> first | exact absurd hj (by decide) |
    simp [coord,label,sheet,e,turn,End8.spinI_zero]

include ha in
theorem transverse (p t r s : ℝ) (q : Label) (j : I4) (hj : 2 ≤ j.val) :
    ∃ v : X, fderiv ℝ (coord a p t q) (sheet r s) (e j) = (0,v) ∧
      alpha a p (flow a p s q).val v = alpha a p q.val (vec q j) := by
  obtain ⟨v,hv,hα⟩ := Schedule.Spin.strict_flow ha p s (γ:=turn q j) (turn_deriv q j)
  refine ⟨v,?_,by simpa only [turn_zero] using hα⟩
  apply axis ha
  simp only [shifted _ _ _ _ _ _ hj]
  exact (hasDerivAt_const _ _).prodMk hv

include ha in
theorem trans_zero (p t : ℝ) (q : Label) (j : I4) (hj : 2 ≤ j.val) :
    fderiv ℝ (coord a p t q) 0 (e j) = (0,vec q j) := by
  rw [← show sheet 0 0 = 0 by simp [sheet]]
  apply axis ha
  simp only [shifted _ _ _ _ _ _ hj,start]
  exact (hasDerivAt_const _ _).prodMk (turn_deriv q j)

end Twisted.LeafChart

set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)

theorem independence (a p : ℝ) (q : Label) (r s u : ℝ)
    (h : r • field a p q.val + (s • End8.generatorI q.val + u • Gauge9.generatorJ q.val) = 0) :
    r = 0 ∧ s = 0 ∧ u = 0 := by
  let b := End8.generatorI q.val
  let d := Gauge9.generatorJ q.val
  let l := Hopf.generator q.val
  have hb : b ⬝ᵥ l = 0 := by simp [b,l,dotProduct,Fin.sum_univ_succ];poly_close
  have hd : d ⬝ᵥ l = 0 := by simp [d,l,Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ];poly_close
  have he : b ⬝ᵥ d = 0 := by simp [b,d,Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ];poly_close
  have h₁ : b ⬝ᵥ b = 1 := by
    refine Eq.trans ?_ q.property
    simp [b,dotProduct,Fin.sum_univ_succ]
    poly_close
  have h₂ : d ⬝ᵥ d = 1 := by
    refine Eq.trans ?_ q.property
    simp [d,Gauge9.generatorJ,dotProduct,Fin.sum_univ_succ]
    poly_close
  change r • field a p q.val + (s • b + u • d) = 0 at h
  have hh := congrArg (fun z => z ⬝ᵥ l) h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hb,hd,mul_zero,add_zero,
    zero_dotProduct] at hh
  have hr := (mul_eq_zero.mp hh).resolve_right (dot_K_pos a p q).ne'
  subst r
  simp only [zero_smul,zero_add] at h
  have hu := congrArg (fun z => z ⬝ᵥ d) h
  have hs := congrArg (fun z => z ⬝ᵥ b) h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,he,h₁,h₂,dotProduct_comm d b,
    mul_zero,add_zero,zero_add,mul_one,zero_dotProduct] at hs hu
  exact ⟨rfl,hs,hu⟩

include ha in
theorem injective (p t : ℝ) (q : Label) :
    Function.Injective (fderiv ℝ (coord a p t q) 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [← sum_basis x, map_sum] at hx
  have hh : (∑ i : I4, fderiv ℝ (coord a p t q) 0 (x i • e i)) =
      (x 0, x 1 • field a p q.val + (x 2 • End8.generatorI q.val + x 3 • Gauge9.generatorJ q.val)) := by
    simp only [I4,Fin.sum_univ_succ,map_smul,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    let B := fderiv ℝ (coord a p t q) 0
    change x 0 • B (e 0) + (x 1 • B (e 1) + (x 2 • B (e 2) + x 3 • B (e 3))) = _
    unfold B
    rw [dt ha,dx ha,label_zero,
      trans_zero ha p t q 2 (by decide), trans_zero ha p t q 3 (by decide)]
    simp [vec]
  rw [hh] at hx
  obtain ⟨ha₀,h'⟩ := Prod.mk.inj hx
  obtain ⟨hb,hc,hd⟩ := independence a p q _ _ _ h'
  funext i
  fin_cases i <;> first | exact ha₀ | exact hb | exact hc | exact hd

include ha hf hi in
theorem Valid.full (h : Valid A c a p t q 0) : Function.Surjective (fderiv ℝ F 0) := by
  change Function.Surjective (fderiv ℝ F 0).toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  intro x y e
  apply injective ha p t q
  rw [← h.velocity ha hf hi,← h.velocity ha hf hi]
  exact congrArg (fderiv ℝ (inverseMap A c) (F 0)) e

end Twisted.LeafChart

/-! The actual deformed metric in the flow box. Its two transverse
coefficients on the leaf are constant because the flow is strict contact. -/
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)

variable (G : Gluing a p) (ε b : ℝ)
local notation "mtr" => (Metric10.metric G A ε b)

include ha hf hi in
theorem Valid.coeff_eq {x : X} (hx : Valid A c a p t q x) (u v : X) :
    coeff mtr c F u v x = Metric10.forms G ε b (Z x)
      (fderiv ℝ Z x u) (fderiv ℝ Z x v) := by
  rw [coeff,coordinateForm_eval,Metric10.eval_regular G A ε b c (hx.nonzero ha hf hi),
    hx.recover ha hf hi,hx.velocity ha hf hi,hx.velocity ha hf hi]

include ha hf hi in
theorem Valid.units (h : Valid A c a p t q 0) : Units mtr c F := by
  filter_upwards [h.near ha hf] with x hx
  simp only [hx.coeff_eq ha hf hi G ε b,dt ha,dx ha]
  change Metric10.forms G ε b (t+x 0,(label a p q x).val) _ _ = _ ∧ _
  simp only [coord,Metric10.forms_T,Metric10.forms_X ha,alpha_field ha,and_self]

include ha hf hi in
theorem Valid.dual (h : Valid A c a p t q 0) : Dual mtr c F := by
  intro j hj
  refine ⟨0,alpha a p q.val (vec q j),?_⟩
  have hs : Tendsto (fun x : ℝ × ℝ => sheet x.1 x.2) (𝓝 0) (𝓝 0) := by
    simpa [sheet] using (show Continuous (fun x : ℝ × ℝ => sheet x.1 x.2)
      from by unfold sheet; fun_prop).tendsto 0
  filter_upwards [hs.eventually (h.near ha hf)] with x hx
  obtain ⟨v,he,hα⟩ := transverse ha p t x.1 x.2 q j hj
  rw [hx.coeff_eq ha hf hi G ε b,hx.coeff_eq ha hf hi G ε b,dt ha,dx ha,he]
  simp only [coord,label_sheet,Metric10.forms_T,Metric10.forms_X ha,hα,and_self]

include ha hf hi in
theorem Valid.tangent {x : X} (hx : Valid A c a p t q x) :
    let r := t+x 0
    let Q := label a p q x
    let L := fderiv ℝ (chartChange ((Cyl).chart r Q) c) ((Cyl).point r Q)
    transD F x (e 0) = L ((Cyl).T r Q) ∧ transD F x (e 1) = L ((Cyl).X r Q) := by
  let r := t+x 0
  let Q := label a p q x
  let L := fderiv ℝ (chartChange ((Cyl).chart r Q) c) ((Cyl).point r Q)
  have ho := (samePoint_iff_change.mp (hx.point ha hf hi))
  have hw := (angular ha p hf hi).nonzero (q:=Q) hx.1 (.refl _ _)
  have hv (v : X) : fderiv ℝ (inverseMap A c) (F x) (L v) = Glide.pull A r Q v := by
    rw [← ho.2]
    exact inverseMap_fderiv_change hi hw ho.1 v
  have hinj := (angular ha p hf hi).inverseMap_fderiv_injective hf hi c (hx.nonzero ha hf hi)
  dsimp only
  constructor <;> apply hinj <;> rw [hx.velocity ha hf hi,hv]
  · exact (dt ha p t q x).trans (readT ha p hf hi hx.1 Q).symm
  · exact (dx ha p t q x).trans (readX ha p hf hi hx.1 Q).symm

include ha hf hi in
theorem Valid.data (h : Valid A c a p t q 0) : LeafData Cyl t q c F := by
  refine ⟨contDiffAt_infty.mp (h.smooth ha hf hi) 3,?_⟩
  intro k hk
  have hs : Tendsto (fun x : ℝ × ℝ => sheet x.1 x.2) (𝓝 0) (𝓝 0) := by
    simpa [sheet] using (show Continuous (fun x : ℝ × ℝ => sheet x.1 x.2)
      from by unfold sheet; fun_prop).tendsto 0
  filter_upwards [hs.eventually (h.near ha hf)] with x hx
  have hpair := hx.tangent ha hf hi
  obtain ⟨ho,hc⟩ := samePoint_iff_change.mp (hx.point ha hf hi)
  have hh := hk.transition.on_overlap ho
  rw [hc] at hh
  have hr : sheet x.1 x.2 0 = x.1 := by simp [sheet,e]
  simp only [hr,label_sheet] at hh hpair
  simp only [coeff,coordinateForm_eval,hpair.1,hpair.2,Cylinder.pull]
  exact ⟨(hh _ _).symm,(hh _ _).symm,(hh _ _).symm⟩

end Twisted.LeafChart

/-! First variation in the actual four-chart metric. The agreement
holds for every smooth compatible variation and all changes of basis
in the distinguished plane, without a curvature comparison hypothesis. -/
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)

variable (G : Gluing a p) (ε b : ℝ)
local notation "mtr" => (Metric10.metric G A ε b)

include ha hf hi in
theorem chosen_valid (ht : regular t) (q : Label) :
    Valid A ((Cyl).chart t q) a p t q 0 := by
  simpa only [Valid,Pi.zero_apply,add_zero,label_zero] using
    And.intro ht ((angular ha p hf hi).fixedMap_rep (q:=q) ht (overlap_refl _ _)).2

include ha hf hi in
theorem leaves (ht : regular t) (q : Label) (hg : IsMetric mtr (inverseField mtr)) :
    let c := (Cyl).chart t q
    let f := mapAt A c a p t q
    Parallel mtr c f 0 (e 0) (e 1) ∧
    frameSection mtr 0 0 c ((Cyl).point t q,(Cyl).T t q,(Cyl).X t q) 0 = 0 ∧
    ∀ k, Variation k → HasDerivAt (frameSection mtr k 0 c ((Cyl).point t q,(Cyl).T t q,(Cyl).X t q)) ((Cyl).lin k t q) 0 := by
  let c := (Cyl).chart t q
  let f := mapAt A c a p t q
  have hv := chosen_valid (p:=p) ha hf hi ht q
  have hu := hv.units ha hf hi G ε b
  have H := hv.data ha hf hi
  have hp := hu.parallel hg H.smooth (hv.full ha hf hi) (hv.dual ha hf hi G ε b)
  have he := hu.flat hg.variation H.smooth
  have h₀ : f 0 = (Cyl).point t q := by
    have h := (angular ha p hf hi).fixedMap_rep (q:=q) ht (overlap_refl _ _)
    simpa only [f,mapAt,Function.comp_apply,coord_zero,c,chartChange_refl,id_eq] using h.1
  have h₁ : transD f 0 (e 0) = (Cyl).T t q ∧ transD f 0 (e 1) = (Cyl).X t q := by
    simpa only [label_zero,Pi.zero_apply,add_zero,chartChange_refl,fderiv_id,
      ContinuousLinearMap.id_apply] using hv.tangent ha hf hi
  unfold f c at h₀ h₁
  refine ⟨hp,?_,?_⟩
  · have hh := gauss (d:=(Cyl).chart t q) hg H.smooth (e 0) (e 1)
    dsimp only at hh
    rw [he.1,pair,pair,hp.ii,hp.ij] at hh
    simp only [map_zero,add_zero,sub_zero] at hh
    rw [frameSection,family_at_zero,← h₀,← h₁.1,← h₁.2,sectionalAt_directional hg,hh,zero_div]
  · intro k hk
    have hd := first_variation hg hk H.smooth hp he.1 he.2
    rw [H.lin hk,h₀,h₁.1,h₁.2] at hd
    exact hd

def InPlane (b : Cylinder) (c : Chart) (x : Triple) (t : ℝ) (q : Label) :=
  SamePoint (b.chart t q) (b.point t q) c x.1 ∧
  let D := fderiv ℝ (chartChange (b.chart t q) c) (b.point t q)
  ∃ r s u v : ℝ, r*v-s*u ≠ 0 ∧
    x.2.1 = frameMix (D (b.T t q)) (D (b.X t q)) r s ∧
    x.2.2 = frameMix (D (b.T t q)) (D (b.X t q)) u v

theorem InPlane.section {g h k : Tensor} {B : Cylinder} {x : Triple}
    (hx : InPlane B c x t q) (hg : IsMetric g h) (hk : Variation k) :
    frameSection g k 0 c x =ᶠ[𝓝 0]
      frameSection g k 0 (B.chart t q) (B.point t q,B.T t q,B.X t q) := by
  rcases hx with ⟨hp,r,s,u,v,hd,he,hf'⟩
  filter_upwards [nearby hg hk] with w hw
  simp only [frameSection,he,hf']
  rw [sectionalAt_inverse_frameMix (hw.symmetry _ _) _ _ hd]
  exact (hw.sectionalAt_samePoint hp _ _).symm

include ha hf hi in
theorem variation (ht : regular t) (hg : IsMetric mtr (inverseField mtr))
    {x : Triple} (hx : InPlane Cyl c x t q) (k : Tensor) (hk : Variation k) :
    deriv (frameSection mtr k 0 c x) 0 = (Cyl).lin k t q :=
  (hx.section hg hk).deriv_eq.trans ((leaves ha hf hi G ε b ht q hg).2.2 k hk).deriv

end Twisted.LeafChart

namespace Twisted.LeafChart
open Atlas PureTrace Weighted ScaledBlocks Glide Hopf.AngularCharts Filter Topology

/-- With positive transverse weights, the only zero plane has coordinates 03. -/
def Axial (r : V) : Prop := r 1 = 0 ∧ r 2 = 0

theorem identify {u v : V} (hu : normSq u = 1) (hv : normSq v = 1) (hd : dot u v = 0)
    (h : Weighted.size (Weighted.transverse (wedge u v)) ≤ 0) :
    Axial u ∧ Axial v ∧ u 0 * v 3 - u 3 * v 0 ≠ 0 := by
  let ξ := Weighted.transverse (wedge u v)
  have hz (i : Fin 5) : ξ i = 0 := by
    have hs : (ξ i)^2 ≤ 0 := (Finset.single_le_sum (f:=fun j => (ξ j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
    exact pow_eq_zero (le_antisymm hs (sq_nonneg _))
  have a : u 0*v 1-u 1*v 0 = 0 := hz 0
  have b : u 2*v 3-u 3*v 2 = 0 := hz 1
  have c : u 3*v 1-u 1*v 3 = 0 := hz 2
  have d : u 1*v 2-u 2*v 1 = 0 := hz 3
  have e : u 0*v 2-u 2*v 0 = 0 := hz 4
  have hd' : u 0*v 3-u 3*v 0 ≠ 0 := by
    intro hh
    have hm := minors_energy u v
    simp [hu,hv,hd,Six,Fin.sum_univ_succ,wedge,normalMinor,baseMinor,a,b,c,d,e,hh] at hm
  have elim (x : ℝ) (he : x * (u 0*v 3-u 3*v 0) = 0) : x = 0 := (mul_eq_zero.mp he).resolve_right hd'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hd'⟩ <;> apply elim
  · linear_combination u 3 * a - u 0 * c
  · linear_combination u 3 * e + u 0 * b
  · linear_combination v 3 * a - v 0 * c
  · linear_combination v 3 * e + v 0 * b

variable {g h inv : Tensor} {κ C η : ℝ} {c : Chart} {p u v : X}

theorem axial (A : Coframe g h κ C c p) (hk : 0 < κ) (hη : 0 < η)
    (hx : η ≤ A.x) (hw : η ≤ A.W₀) (hu : (p,u,v) ∈ unitFrames g c)
    (hz : frameSection g h 0 c (p,u,v) 0 ≤ 0) :
    Axial (A.basis u) ∧ Axial (A.basis v) ∧
       A.basis u 0 * A.basis v 3 - A.basis u 3 * A.basis v 0 ≠ 0 := by
  obtain ⟨ha,hb,hd⟩ := A.unit hu
  rw [A.curvature u v hu] at hz
  exact identify ha hb hd ((A.coercive hk hη hx hw _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz))

theorem span_axial (A : Coframe g h κ C c p) (hg : IsMetric g inv)
    (a : Axial (A.basis u)) (b : Axial (A.basis v))
    (hd : A.basis u 0 * A.basis v 3 - A.basis u 3 * A.basis v 0 ≠ 0)
    {z : X} (hz : Axial (A.basis z)) :
    ∃ r s : ℝ, z = frameMix u v r s := by
  have hi : Function.Injective A.basis := by
    intro x y h
    by_contra hn
    have hp := hg.definite c p (x-y) (sub_ne_zero.mpr hn)
    rw [← A.metric,map_sub,h,sub_self] at hp
    simp [dot] at hp
  let U := A.basis u
  let V := A.basis v
  let Z := A.basis z
  let D := U 0*V 3-U 3*V 0
  let r := (Z 0*V 3-Z 3*V 0)/D
  let s := (U 0*Z 3-U 3*Z 0)/D
  refine ⟨r,s,hi ?_⟩
  change A.basis z = A.basis (r • u + s • v)
  rw [map_add,map_smul,map_smul]
  change Z = r • U + s • V
  change Axial U at a
  change Axial V at b
  change Axial Z at hz
  change D ≠ 0 at hd
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change Z 0 = r * U 0 + s * V 0
    unfold r s
    field_simp
    unfold D
    poly_close
  · exact show Z 1 = r * U 1 + s * V 1 by rw [hz.1,a.1,b.1]; poly_close
  · exact show Z 2 = r * U 2 + s * V 2 by rw [hz.2,a.2,b.2]; poly_close
  · change Z 3 = r * U 3 + s * V 3
    unfold r s
    field_simp
    unfold D
    poly_close

end Twisted.LeafChart

set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Weighted Glide Hopf.AngularCharts Filter Topology

variable {a p t κ C η : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}
variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
variable (G : Gluing a p) (ε b : ℝ)
local notation "mtr" => (Metric10.metric G A ε b)
set_option quotPrecheck false
local notation "D" => (fderiv ℝ (chartChange ((Cyl).chart t q) c) ((Cyl).point t q))
local notation "U" => (D ((Cyl).T t q))
local notation "V" => (D ((Cyl).X t q))

theorem pushed_unit (ht : regular t) (hg : IsMetric mtr (inverseField mtr))
    {z : X} (hp : SamePoint ((Cyl).chart t q) ((Cyl).point t q) c z)
    (hz : z ∈ Metric.closedBall (0 : X) 1) :
    (z,U,V) ∈ unitFrames mtr c := by
  obtain ⟨ho,rfl⟩ := samePoint_iff_change.mp hp
  refine ⟨hz,?_,?_,?_⟩
  · dsimp only
    rw [← hg.transition.on_overlap ho,Metric10.T_dual ha G hf hi ε b ht,readT ha p hf hi ht]
  · dsimp only
    rw [← hg.transition.on_overlap ho,Metric10.X_dual ha G hf hi ε b ht,readX ha p hf hi ht]
    exact alpha_field ha p q
  · dsimp only
    rw [← hg.transition.on_overlap ho,Metric10.T_dual ha G hf hi ε b ht,readX ha p hf hi ht]

theorem unique (ht : regular t) (hg : IsMetric mtr (inverseField mtr))
    {z u v : X} {h : Tensor} (hp : SamePoint ((Cyl).chart t q) ((Cyl).point t q) c z)
    (B : Coframe mtr h κ C c z) (hk : 0 < κ) (hη : 0 < η)
    (hx : η ≤ B.x) (hw : η ≤ B.W₀) (hu : (z,u,v) ∈ unitFrames mtr c)
    (hz : frameSection mtr h 0 c (z,u,v) 0 ≤ 0) :
    InPlane Cyl c (z,u,v) t q := by
  have he := (leaves ha hf hi G ε b ht q hg).2.1
  have hu' := pushed_unit ha hf hi G ε b ht hg hp hu.1
  have hz' : frameSection mtr h 0 c (z,U,V) 0 ≤ 0 := by
    simp only [frameSection,family_at_zero] at he ⊢
    rw [← hg.sectionalAt_samePoint hp]
    exact he.le
  obtain ⟨hU,hV,hD⟩ := axial B hk hη hx hw hu' hz'
  obtain ⟨ha,hb,_⟩ := axial B hk hη hx hw hu hz
  obtain ⟨r,s,he₁⟩ := span_axial B hg hU hV hD ha
  obtain ⟨m,l,he₂⟩ := span_axial B hg hU hV hD hb
  refine ⟨hp,r,s,m,l,?_,he₁,he₂⟩
  intro hh
  have H : areaSquared mtr c z u v = 1 := by
    rw [areaSquared,show eval mtr c z u u = 1 from hu.2.1,
      show eval mtr c z v v = 1 from hu.2.2.1,show eval mtr c z u v = 0 from hu.2.2.2]
    norm_num
  rw [he₁,he₂,areaSquared_frameMix (hg.symmetry c z),hh] at H
  norm_num at H

theorem InPlane.quadratic {g h : Tensor} {B : Cylinder} {x : Triple}
    (hx : InPlane B c x t q) (hg : IsMetric g (inverseField g)) (hh : Variation h) :
    quadraticAt g h 0 c x = quadraticAt g h 0 (B.chart t q) (B.point t q,B.T t q,B.X t q) := by
  unfold quadraticAt
  rw [(hx.section hg hh).deriv.deriv_eq]

end Twisted.LeafChart

/-! Regular coframe computations can be carried out on the cylinder.
No input is needed about perturbed sectional curvature on unknown flat
planes or about the first derivative in arbitrary tensor directions. -/
namespace Twisted.LeafChart
open Atlas Weighted Glide Hopf Hopf.AngularCharts Filter Topology LabelExtension

def fixed (d : Data) (t : ℝ) (q : Label) :=
  quadraticAt d.g d.h₁ 0 (d.b.chart t q) (d.b.point t q,d.b.T t q,d.b.X t q)

namespace Coefficients

theorem continuous {Z : Probe.Domain → Probe} (h : Probe.Regular Z) :
    ContinuousOn Z regularLabels := by
  intro x hx
  exact Probe.tendsto (fun u v => (h.matrix u v 0).continuousOn x hx)
    (fun i j => (h.row i j 0).continuousOn x hx) ((h.fixed 0).continuousOn x hx)

end Coefficients
end Twisted.LeafChart

/-! The comparison quadratic form for the tilted collars in Draft IV. -/
namespace Twisted.TiltBound
open ScaledBlocks
variable {χ d e x K U V k l η C : ℝ}

def reference (x χ d e : ℝ) : Blocks :=
  ⟨4,3,37/16,a χ*x^2,b χ d*x^2,r χ d e*x^2,a₃ χ d*x^2⟩

theorem expansion (h : Cutoff χ d e) (hx : 0 < x) :
    Expansion χ d e 0 x (reference x χ d e) := by
  refine ⟨h,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> norm_num [reference,hx.ne']

theorem round_margin (h : Cutoff χ d e) (x : ℝ) (v : Vec) :
    1/52 * mass x (W χ d e) v ≤ (reference x χ d e).value v := by
  have hp : 1/52 * ((v 1)^2+1*(v 0)^2) ≤ form 4 3 (37/16) (v 1) (v 0) :=
    form_lower zero_le_one (by norm_num) (by norm_num [det]) _ _
  have ha : a χ ≤ 5/4 := by unfold a; linarith only [h.upper]
  have hr : r χ d e ≤ 12/32 * W χ d e := by
    unfold r W
    linarith only [h.increasing,le_abs_self e,abs_nonneg e]
  have hd : 1/52 * (a χ * W χ d e + r χ d e) ≤ det (a χ) (b χ d) (r χ d e) := by
    refine le_trans ?_ (h.lower_weight.trans h.leading_det)
    linarith only [hr,mul_le_mul_of_nonneg_right ha h.weight_nonneg]
  have hm := form_lower h.weight_nonneg (by unfold a; linarith only [h.nonneg] : 1/52 < a χ)
    hd (v 2) (v 4)
  have ht : 1/52 ≤ a₃ χ d := by unfold a₃; linarith only [h.upper,h.increasing]
  unfold reference Blocks.value mass
  simp only [form] at hp hm ⊢
  linarith only [hp,mul_le_mul_of_nonneg_left hm (sq_nonneg x),
    mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg x) (sq_nonneg (v 3)))]

end Twisted.TiltBound

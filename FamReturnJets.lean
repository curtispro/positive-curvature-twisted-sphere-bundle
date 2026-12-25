import FamReturnFamily

/-! Twice iterating the tangent map packages all spatial derivatives
    through order two. No differentiability in the sequence parameter
    is needed, even when both members of a composition vary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Twisted.Return7.Jets
open Filter Topology
open scoped ContDiff Uniformity

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → Y} {g : Y → Z} {h : X → Z}

abbrev T (V : Type) := V × V
abbrev J (V : Type) := T (T V)

def tan (f : X → Y) (x : T X) : T Y := (f x.1, fderiv ℝ f x.1 x.2)

def jet (f : X → Y) := tan (tan f)

theorem tan_C1 (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (tan f) :=
  ((hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp contDiff_fst).prodMk
    (((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).comp contDiff_fst).clm_apply
      contDiff_snd)

theorem jet_continuous (hf : ContDiff ℝ 2 f) : Continuous (jet f) := by
  have ht := tan_C1 hf
  exact (ht.continuous.comp continuous_fst).prodMk
    ((((ht.fderiv_right (by simp : (0:WithTop ℕ∞)+1 ≤ 1)).continuous).comp
      continuous_fst).clm_apply continuous_snd)

theorem tan_comp (hg : Differentiable ℝ g) (hf : Differentiable ℝ f) :
    tan (g ∘ f) = tan g ∘ tan f := by
  funext x
  simp only [tan,Function.comp_apply,fderiv_comp _ (hg _) (hf _),
    ContinuousLinearMap.comp_apply]

theorem jet_comp (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) :
    jet (g ∘ f) = jet g ∘ jet f := by
  unfold jet
  rw [tan_comp (hg.differentiable (by norm_num)) (hf.differentiable (by norm_num)),
    tan_comp ((tan_C1 hg).differentiable le_rfl) ((tan_C1 hf).differentiable le_rfl)]

def shuffle (x : T Y × T Z) : T (Y × Z) := ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem shuffle_smooth : ContDiff ℝ 1 (shuffle (Y := Y) (Z := Z)) := by
  unfold shuffle
  fun_prop

theorem tan_prod (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    tan (fun x => (f x,h x)) = shuffle ∘ (fun x => (tan f x,tan h x)) := by
  funext x
  rw [tan,(hf x.1).fderiv_prodMk (hh x.1)]
  rfl

def join (x : J Y × J Z) : J (Y × Z) := tan shuffle (shuffle x)

theorem join_continuous : Continuous (join (Y := Y) (Z := Z)) := by
  have ht : ContDiff ℝ 1 (shuffle (Y := Y) (Z := Z)) := shuffle_smooth
  have hc : Continuous (tan (shuffle (Y := Y) (Z := Z))) :=
    (ht.continuous.comp continuous_fst).prodMk
      (((ht.fderiv_right (by simp : (0:WithTop ℕ∞)+1 ≤ 1)).continuous.comp
        continuous_fst).clm_apply continuous_snd)
  exact hc.comp shuffle_smooth.continuous

theorem jet_prod (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) :
    jet (fun x => (f x,h x)) = fun x => join (jet f x,jet h x) := by
  have ht := (tan_C1 hf).differentiable le_rfl
  have hu := (tan_C1 hh).differentiable le_rfl
  unfold jet
  rw [tan_prod (hf.differentiable (by norm_num)) (hh.differentiable (by norm_num)),
    tan_comp (shuffle_smooth.differentiable le_rfl) (ht.prodMk hu),tan_prod ht hu]
  rfl

theorem jet_const (c : Y) : jet (fun _ : X => c) = fun _ => ((c,0),(0,0)) := by
  have hc : tan (fun _ : X => c) = fun _ => (c,0) := by
    funext
    simp [tan]
  unfold jet
  rw [hc]
  funext
  simp [tan]
  rfl

variable {I : Type*} {l : Filter I} {F : I → X → Y} {G : I → Y → Z} {H : I → X → Z}

structure Converges (l : Filter I) (F : I → X → Y) (f : X → Y) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (F i)
  limit : ContDiff ℝ 2 f
  tends : ∀ x : J X, Tendsto (fun p : I × J X => jet (F p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 (jet f x))

theorem fixed (l : Filter I) (hf : ContDiff ℝ 2 f) : Converges l (fun _ => f) f :=
  ⟨fun _ => hf,hf,fun x => ((jet_continuous hf).tendsto x).comp tendsto_snd⟩

theorem constant {c : I → Y} {y : Y} (h : Tendsto c l (𝓝 y)) :
    Converges l (fun i (_ : X) => c i) (fun _ => y) := by
  refine ⟨fun _ => contDiff_const,contDiff_const,fun x => ?_⟩
  simp only [jet_const]
  exact ((h.comp tendsto_fst).prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

theorem Converges.comp (hg : Converges l G g) (hf : Converges l F f) :
    Converges l (fun i => G i ∘ F i) (g ∘ f) := by
  refine ⟨fun i => (hg.smooth i).comp (hf.smooth i),hg.limit.comp hf.limit,fun x => ?_⟩
  simp only [jet_comp (hg.smooth _) (hf.smooth _),jet_comp hg.limit hf.limit,Function.comp_apply]
  exact (hg.tends (jet f x)).comp (tendsto_fst.prodMk (hf.tends x))

theorem Converges.prod (hf : Converges l F f) (hh : Converges l H h) :
    Converges l (fun i x => (F i x,H i x)) (fun x => (f x,h x)) := by
  refine ⟨fun i => (hf.smooth i).prodMk (hh.smooth i),hf.limit.prodMk hh.limit,fun x => ?_⟩
  simp only [jet_prod (hf.smooth _) (hh.smooth _),jet_prod hf.limit hh.limit]
  exact (join_continuous.tendsto _).comp ((hf.tends x).prodMk_nhds (hh.tends x))

theorem Converges.uniform (hf : Converges l F f) {K : Set (J X)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => jet (F i)) (jet f) l K := by
  rw [tendstoUniformlyOn_iff_tendsto]
  suffices Tendsto (fun p : I × J X => (jet f p.2, jet (F p.1) p.2)) (l ×ˢ 𝓝ˢ K)
      (𝓤 (J Y)) from this.mono_left (Filter.prod_mono_right l principal_le_nhdsSet)
  rw [hK.prod_nhdsSet_eq_biSup]
  refine tendsto_iSup.mpr (fun x => tendsto_iSup.mpr (fun _ => ?_))
  exact ((((jet_continuous hf.limit).tendsto x).comp tendsto_snd).prodMk_nhds
    (hf.tends x)).mono_right (nhds_le_uniformity _)

end Twisted.Return7.Jets

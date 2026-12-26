import FamFifteen

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1750000

/-! Shared extension argument for the round and nonround backgrounds.
Polarization gives the coefficients, and continuity extends the chart identities. -/
namespace Twisted.Metric10
open Atlas Hopf Filter Topology

section Compatibility
variable {g : Atlas.Tensor}
private theorem basis_eval (c : Chart) (p : X) (i j : I4) :
    eval g c p (Atlas.e i) (Atlas.e j) = g c p i j := by simp [eval,Atlas.e,mul_ite]

theorem polarize (hs : ∀ c x i j, g c x i j = g c x j i)
    (h : ∀ c u, ContDiff ℝ ∞ (fun x => eval g c x u u)) (c : Chart) (i j : I4) :
    ContDiff ℝ ∞ (fun p => g c p i j) := by
  let u := Atlas.e i
  let v := Atlas.e j
  let a := frameMix u v 1 1
  have he : (fun p => g c p i j) = (fun p =>
      (eval g c p a a - eval g c p u u - eval g c p v v) / 2) := by
    funext p
    unfold a u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,hs c p j i]
    poly_close
  rw [he]
  exact (((h c a).sub (h c u)).sub (h c v)).div_const _

private theorem continuous_eval (h : ∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j)) (c : Chart) :
    Continuous (fun t : X × X × X => eval g c t.1 t.2.1 t.2.2) := by
  unfold eval
  refine continuous_finset_sum _ ?_
  intro i _
  refine continuous_finset_sum _ ?_
  intro j _
  exact (((h c i j).continuous.comp continuous_fst).mul
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))

private theorem regular_dense (p : X) {f g : X → ℝ} (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) (he : ∀ᶠ q in 𝓝 p, w q ≠ 0 → f q = g q) : f p = g p := by
  by_cases hw : w p = 0
  · let γ : ℝ → X := fun s => p + s • Atlas.e 2
    have hγ : Continuous γ := by unfold γ; fun_prop
    have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 p) := by
      have ht' := (hγ.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [γ] using ht'
    apply tendsto_nhds_unique ((hf.tendsto.comp ht).congr' _) (hg.tendsto.comp ht)
    filter_upwards [ht.eventually he,self_mem_nhdsWithin] with s h hs
    apply h
    intro hh
    have h2 : p 2 = 0 := congrArg Complex.re hw
    have hx : (γ s) 2 = 0 := congrArg Complex.re hh
    exact hs (by simpa [γ,Atlas.e,h2] using hx)
  · exact he.self_of_nhds hw

private theorem eval_path (h₀ : ∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j))
    (c : Chart) (p : X) (f v h : X → X)
    (hf : ContinuousAt f p) (hv : ContinuousAt v p) (hh : ContinuousAt h p) :
    ContinuousAt (fun x => eval g c (f x) (v x) (h x)) p :=
  (continuous_eval h₀ c).continuousAt.comp (f := fun x => (f x,v x,h x))
    (hf.prodMk (hv.prodMk hh))

theorem compatible_of_regular {k : Atlas.Tensor}
    (hs : ∀ c i j, ContDiff ℝ ∞ (fun x => g c x i j))
    (hk : Compatible k) (he : ∀ c x, w x ≠ 0 → ∀ u v, eval g c x u v = eval k c x u v) :
    Compatible g := by
  constructor
  · intro a b p hz u v
    have hh := changeBase_smooth b hz
    have hd := (hh.fderiv_right (m := ∞) (by simp)).continuousAt
    refine regular_dense p (eval_path hs (a,b) p id (fun _ => u) (fun _ => v)
      continuousAt_id continuousAt_const continuousAt_const)
      (eval_path hs (!a,b) p (changeBase b) (fun x => fderiv ℝ (changeBase b) x u)
        (fun x => fderiv ℝ (changeBase b) x v) hh.continuousAt
        (hd.clm_apply continuousAt_const) (hd.clm_apply continuousAt_const)) ?_
    · filter_upwards [z_smooth.continuous.continuousAt.eventually_ne hz] with q h
      intro hw
      simp only [id_eq]
      have h' := (Hopf.regular_iff (SamePoint.base a b q h)).mp hw
      rw [he _ _ hw,he _ _ h']
      exact hk.1 a b q h u v
  · intro a b p hw u v
    have h' := (Hopf.regular_iff (SamePoint.fiber a b p hw)).mp hw
    rw [he _ _ hw,he _ _ h']
    exact hk.2 a b p hw u v
end Compatibility
end Twisted.Metric10

/-! The smooth round background on the complete twisted bundle.  The
definition changes the open-cylinder representative only on the two
exceptional orbits.  The smoothness proof uses the nonsingular expression
of FamMetricCartesian, including at the zero fiber coordinate itself. -/

namespace Twisted.RoundAtlas
open Atlas Hopf End8.Core Filter
open scoped Topology ComplexConjugate
section
local notation "E" => Atlas.X

open Geo (roundCylinder roundCylinder_compatible roundCylinder_symmetric roundCylinder_regular
  roundCylinder_definite)

def vertical (c : Chart) (p : E) : ℝ :=
  if c.2 then (End8.Core.D c p ^ 2)⁻¹ else End8.Core.D c p ^ 2

theorem vertical_pos (c : Chart) (p : E) : 0 < vertical c p := by
  have hh := D_pos c p
  unfold vertical
  split <;> positivity

def extended : Atlas.Tensor := fun c p i j =>
  if w p = 0 then
    if i = j then (if i < 2 then 1 / End8.Core.D c p ^ 4 else 4 * vertical c p)
    else 0
  else roundCylinder c p i j

theorem extended_regular (c : Chart) {p : E} (hw : w p ≠ 0) :
    extended c p = roundCylinder c p := by
  funext i j
  simp [extended,hw]

theorem eval_regular (c : Chart) {p : E} (hw : w p ≠ 0) (u v : E) :
    eval extended c p u v = eval roundCylinder c p u v := by
  unfold eval
  rw [extended_regular c hw]

theorem eval_core (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    eval extended c p u u = (u 0 ^ 2 + u 1 ^ 2) / End8.Core.D c p ^ 4 +
      4 * vertical c p * (u 2 ^ 2 + u 3 ^ 2) := by
  simp [eval,Fin.sum_univ_four,extended,hw,show (0 : I4) < 2 by decide,
    show (1 : I4) < 2 by decide,show ¬ (3 : I4) < 2 by decide]
  poly_close

theorem symmetric (c : Chart) (p : E) (i j : I4) : extended c p i j = extended c p j i := by
  by_cases hw : w p = 0
  · by_cases h : i = j
    · rw [h]
    · simp [extended,hw,h,Ne.symm h]
  · rw [extended_regular c hw,roundCylinder_symmetric]

theorem definite (c : Chart) (p u : E) (hu : u ≠ 0) : 0 < eval extended c p u u := by
  by_cases hw : w p = 0
  · rw [eval_core c hw]
    have hd := D_pos c p
    have hv := vertical_pos c p
    by_cases h : 0 < u 0 ^ 2 + u 1 ^ 2
    · positivity
    · have h' : 0 < u 2 ^ 2 + u 3 ^ 2 := by
        by_contra h'
        apply hu
        funext i
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),
          sq_nonneg (u 2),sq_nonneg (u 3)]
      positivity
  · rw [eval_regular c hw]
    exact roundCylinder_definite c hw hu

theorem cart_core (c : Chart) {p : E} (hw : w p = 0) (u : E) :
    eval extended c p u u = cart c p u := by
  have hy : fiberSquare c p = 0 := by simp [fiberSquare,hw]
  have hf : fiberSquare c (pack (z p) (w u)) = vertical c p * (u 2 ^ 2 + u 3 ^ 2) := by
    simp only [fiberSquare,pack_z,pack_w,vertical,D_sq]
    split <;> rw [Complex.normSq_apply (w u),w] <;> dsimp <;> poly_close
  rw [eval_core c hw,cart,B_zero c hw,hy,B_deriv_zero c hw,B_norm,hf]
  norm_num [denom,σ₀,σ₂,mul_assoc]

theorem length_smooth (c : Chart) (u : E) :
    ContDiff ℝ ∞ (fun p => eval extended c p u u) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hw : w p = 0
  · have hc : Continuous (chartDepth c) := continuous_const.mul
      (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
    apply (cart_smooth c u).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (a := chartDepth c p) (b := 1) (by rw [chartDepth_zero c hw]; norm_num))]
      with x h
    by_cases hx : w x = 0
    · exact cart_core c hx u
    · exact (eval_regular c hx u u).trans (cart_eq c hx h u)
  · have hh : ContDiffAt ℝ ∞ (fun x => eval roundCylinder c x u u) p := by
      unfold eval
      refine ContDiffAt.sum ?_
      intro i _
      refine ContDiffAt.sum ?_
      intro j _
      exact ((roundCylinder_regular c hw i j).mul contDiffAt_const).mul contDiffAt_const
    apply hh.congr_of_eventuallyEq
    filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with x hx
    exact eval_regular c hx u u

theorem smooth (c : Chart) (i j : I4) : ContDiff ℝ ∞ (fun p => extended c p i j) :=
  Metric10.polarize symmetric length_smooth c i j

theorem compatible : Compatible extended :=
  Metric10.compatible_of_regular smooth roundCylinder_compatible
    (fun c _ hw => eval_regular c hw)

theorem variation : Atlas.Variation extended :=
  ⟨fun c i j => contDiff_infty.mp (smooth c i j),symmetric,compatible⟩

theorem metric : Atlas.IsMetric extended (Atlas.inverseField extended) :=
  variation.toMetric definite
end

/-! The flattened reference metric. At either pole two powers of the squared
fiber coordinate absorb the angular forms. A squared argument regularizes
the cutoff itself. -/

local notation "E" => Atlas.X

open FamCollar (χ χ_smooth χ_one)
open RadialBlock (deficit)
open PolarCalculation (reflected)
open Kernel9 (pair form value)

variable {ε a t : ℝ}

theorem χ_square (ε a : ℝ) (ht : 0 ≤ t) : χ ε a t = χ (ε/2) (a^2) (t^2) := by
  rcases ht.eq_or_lt with he|ht
  · subst t; simp [χ,Profile.extend]
  rw [χ,χ,Profile.extend_pos _ _ _ ht,Profile.extend_pos _ _ _ (sq_pos_of_pos ht),
    Background.flatten,Background.flatten,← div_pow,Real.log_pow]
  rw [show ε / 2 * ((↑(2 : ℕ) : ℝ) * Real.log (a / t)) = ε * Real.log (a / t) by
    push_cast
    ring]

theorem χ_depth_smooth (hε : 0 < ε) (ha : 0 < a) (c : Chart) :
    ContDiff ℝ ∞ (fun p => χ ε a (chartDepth c p)) := by
  have hh : ContDiff ℝ ∞ (fun p => chartDepth c p ^ 2) := by
    apply contDiff_infty.mpr
    intro n
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    exact contDiffAt_atanSquare ((contDiff_infty.mp (fiberSquare_smooth c) n).contDiffAt)
      (Eventually.of_forall (fiberSquare_nonneg c))
  have he : (fun p => χ ε a (chartDepth c p)) = χ (ε / 2) (a^2) ∘
      (fun p => chartDepth c p ^ 2) := by
    funext p
    apply χ_square
    exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
  rw [he]
  exact (χ_smooth (by positivity) (by positivity)).comp hh
end Twisted.RoundAtlas

/-! Recover the limiting probe from the actual round graph jet. Every
component except the four entries paired with the flat wedge drops out
of this minimization. We retain the four entries in a symmetric matrix. -/
namespace Twisted.FamCollar
open Geo PolarCalculation ScaledBlocks Weighted LabelExtension

variable {t : ℝ} (δ : ℝ) (ht : regular t) (q : Label)

def roundProbe := Probe.actualReference δ (interiorBlocks t).A₃ ht q

theorem roundProbe_jet (v : Vec) (hv : v 3 = 0) :
    let P := roundProbe δ ht q
    P.fixed+P.B v v+2*mixedRow P.H v = physicalJet δ ht q (-v 2) (v 1) (v 0) (v 4) :=
  Probe.eval_reference t (interiorBlocks t).A₃ _ _ _ _ _ v hv

/-- A concrete reference for the probe sequence on regular labels. -/
def referenceProbe (z : Probe.Domain) : Probe := by
  classical
  exact if h : z ∈ regularLabels then roundProbe First9.width h.1 ⟨z.2,h.2⟩
    else ⟨0,0,0⟩

end Twisted.FamCollar

/-! The full five-direction reference form and the four graph slopes
are continuous in the label. This identifies the genuine reference
probe and its value, including the A₃ entry. -/
namespace Twisted.FamCollar
open Geo PolarCalculation Weighted Filter Topology
variable {t : ℝ} (ht : regular t)

theorem eval_cont (u : R) : Continuous (fun q => atR ht q u) := by
  obtain ⟨f,hf,rfl⟩ := exists_liftR u
  obtain ⟨F,hF,he⟩ := hf
  have hc : Continuous (fun q : Label => (t,q.val)) := continuous_const.prodMk continuous_subtype_val
  have hd : Continuous (fun q : Label => F (t,q.val)) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro q
    exact (hF (t,q.val) ht).continuousAt.comp (f:=fun p : Label => (t,p.val)) hc.continuousAt
  simpa only [fun q => he t q ht,atR_lift] using hd

theorem rowA_cont (a b c : R) : Continuous (fun q => rowA ht q a b c) := by
  have hh := eval_cont ht
  exact (((hh (D b) |>.sub (continuous_const.mul (hh b))).sub (hh (U a))).div_const _).add
    ((continuous_const.mul (hh c)).div_const _)

theorem rowB_cont (a b c : R) : Continuous (fun q => rowB ht q a b c) := by
  have hh := eval_cont ht
  exact (((hh (D b) |>.sub (continuous_const.mul (hh b))).sub (hh (U a))).div_const _).sub
    ((continuous_const.mul (hh c)).div_const _)

theorem fixed_cont (z : Slice) : Continuous (fun q => areaTerm ht q z) := by
  have hh := eval_cont ht
  exact (((hh (intrinsic z)).add ((((hh (ba z)).pow 2).sub
    ((hh (aa z)).mul (hh (ca z)))).div_const _)).add ((((hh (bb z)).pow 2).sub
    ((hh (ab z)).mul (hh (cb z)))).div_const _)).div_const _

theorem entries_cont (a b c d : Label → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (i j : Weighted.Six) :
    Continuous (fun q => Probe.entries (a q) (b q) (c q) (d q) i j) := by
  have hu (k : Weighted.Six) : Continuous (fun q => ![-a q,d q,-c q,0,-b q,0] k) := by
    fin_cases k <;> simp <;> fun_prop
  by_cases hi : i = 5
  · simpa only [Probe.entries,hi,if_true] using hu j
  by_cases hj : j = 5
  · simpa only [Probe.entries,hi,hj,if_false,if_true] using hu i
  simp [Probe.entries,hi,hj,continuous_const]

include ht
theorem reference_cont : Continuous (fun q : Label => referenceProbe (t,q.val)) := by
  have he : (fun q : Label => referenceProbe (t,q.val)) = roundProbe First9.width ht := by
    funext p
    rw [referenceProbe,dif_pos (show (t,p.val) ∈ LabelExtension.regularLabels from ⟨ht,p.property⟩)]
  rw [he]
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  apply Probe.tendsto
  · intro u v
    exact tendsto_const_nhds
  · intro i j
    let z := physical First9.width
    exact (entries_cont (fun q => E1 ht q z) (fun q => E2 ht q z)
      (fun q => G1 ht q z) (fun q => G2 ht q z) (rowA_cont ht _ _ _) (rowB_cont ht _ _ _)
      (rowA_cont ht _ _ _) (rowB_cont ht _ _ _) i j).tendsto p
  · exact (fixed_cont ht (physical First9.width)).tendsto p

end Twisted.FamCollar

/-! The full graph jet on the interior band, directly from the family
of sectional curvatures, with moving labels and shrinking cutoff. -/
namespace Twisted.FamCollar
open Geo Geo.Koszul Weighted Filter Topology PolarCalculation
variable {t ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : regular t) (q : Label)

def graphPolynomial (p : Probe) (v : schurSpace) :=
  p.fixed + p.B v.val v.val + 2 * mixedRow p.H v.val

theorem polynomial_cont (v : schurSpace) : Continuous (fun p => graphPolynomial p v) := by
  have hc : Continuous Probe.evals := continuous_induced_dom
  have hB : Continuous (fun p : Probe => p.B v.val v.val) :=
    (continuous_apply v.val).comp ((continuous_apply v.val).comp hc.fst)
  have hH (i j : Weighted.Six) : Continuous (fun p : Probe => p.H i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc.snd.fst)
  have hL : Continuous (fun p : Probe => mixedRow p.H v.val) := by
    simp only [mixedRow_apply]
    exact continuous_finset_sum _ fun i _ =>
      (((hH 5 i.castSucc).add (hH i.castSucc 5)).div_const 2).mul continuous_const
  exact (hc.snd.snd.add hB).add (continuous_const.mul hL)

def movingGraph (v : schurSpace) (s : ℝ) :=
  sec ht q (line hε hr First9.width s) (planeX t s (-v.val 2) (v.val 1))
    (planeY t s (v.val 0) (v.val 4)) / s^2

theorem moving_limit (hx : r < t) (hy : r < reflected t) (v : schurSpace) :
    Tendsto (movingGraph hε hr ht q v) (𝓝[≠] (0:ℝ))
      (𝓝 (graphPolynomial (referenceProbe (t,q.val)) v)) := by
  have hz : (t,q.val) ∈ LabelExtension.regularLabels := ⟨ht,q.property⟩
  have hpoly : graphPolynomial (referenceProbe (t,q.val)) v =
      physicalJet First9.width ht q (-v.val 2) (v.val 1) (v.val 0) (v.val 4) := by
    rw [referenceProbe,dif_pos hz]
    exact roundProbe_jet _ _ _ _ v.property
  rw [hpoly]
  refine (graph_limit ht q First9.width normalBlock (-v.val 2) (v.val 1) (v.val 0)
    (v.val 4)).congr' ?_
  filter_upwards [(roundLine_pos First9.width ht q).filter_mono nhdsWithin_le_nhds] with s hs
  have hg := line_agree hε hr hx hy First9.width s
  have hsym : ∀ i j, roundLine First9.width s i j = roundLine First9.width s j i := by
    rw [roundLine_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [movingGraph,sec,hg.riemann_eq ht q,Geo.riemann_eq ht q _ hsym hs]
  simp only [area,graphPair,hg.self_of_nhds ht q,roundLine_eq]
  rfl

theorem moving_slopes {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hs : Tendsto b l (𝓝 0))
    (v : schurSpace) :
    Tendsto (fun z : I × Label =>
      limUnder (𝓝[≠] (0:ℝ)) (movingGraph (ha z.1) (hb z.1) ht z.2 v))
      (l ×ˢ 𝓝 q) (𝓝 (graphPolynomial (referenceProbe (t,q.val)) v)) := by
  have hc : Continuous (fun p : Label => graphPolynomial (referenceProbe (t,p.val)) v) :=
    (polynomial_cont v).comp (reference_cont ht)
  refine ((hc.tendsto q).comp tendsto_snd).congr' ?_
  have h₁ := hs.eventually (gt_mem_nhds ht.1)
  have h₂ := hs.eventually (gt_mem_nhds (reflected_regular ht).1)
  filter_upwards [tendsto_fst.eventually h₁,tendsto_fst.eventually h₂] with z hx hy
  exact (moving_limit (ha z.1) (hb z.1) ht z.2 hx hy v).limUnder_eq.symm

end Twisted.FamCollar

/-! Compare exactly fifteen graph values with the actual sectional
calculation on the flattened reference, allowing the width to vary. -/
namespace Twisted.Weighted.Graph
open Geo FamCollar First9 Filter Topology

def sectionSample {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : regular t)
    (q : Label) (v : schurSpace) : ℝ :=
  limUnder (𝓝[≠] (0:ℝ)) (movingGraph hε hr ht q v)

theorem reference_samples {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hs : Tendsto b l (𝓝 0))
    {t : ℝ} (ht : regular t) (q : Label) (v : schurSpace) :
    Tendsto (fun z : I × Label => sectionSample (ha z.1) (hb z.1) ht z.2 v)
      (l ×ˢ 𝓝 q) (𝓝 ((ref width ht q).poly v)) := by
  have hz : (t,q.val) ∈ LabelExtension.regularLabels := ⟨ht,q.property⟩
  have he : graphPolynomial (referenceProbe (t,q.val)) v = (ref width ht q).poly v := by
    rw [referenceProbe,dif_pos hz,at_reference]
    exact roundProbe_jet _ _ _ _ v.property
  rw [← he]
  exact moving_slopes ht q ha hb hs v

def Selected (v : schurSpace) : Prop :=
  v = 0 ∨ (∃ i, v = axis i) ∨ (∃ i, v = -axis i) ∨
    ∃ i j, i < j ∧ v = axis i + axis j

theorem compare {I : Type*} {l : Filter I} {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hs : Tendsto b l (𝓝 0))
    {t : ℝ} (ht : regular t) (q : Label) {f : I × Label → Graph}
    (h : ∀ v, Selected v → Tendsto
      (fun z : I × Label => (f z).poly v - sectionSample (ha z.1) (hb z.1) ht z.2 v)
      (l ×ˢ 𝓝 q) (𝓝 0)) :
    Tendsto (fun z => (f z).p.value) (l ×ˢ 𝓝 q) (𝓝 (Geo.base.Q t q)) := by
  have hl (v : schurSpace) (hv : Selected v) : Test f (l ×ˢ 𝓝 q) (ref width ht q) v := by
    simpa only [zero_add,sub_add_cancel] using
      (h v hv).add (reference_samples ha hb hs ht q v)
  have he : (ref width ht q).p.value = Geo.base.Q t q :=
    (Probe.actual_minimum width zero_lt_one ht q).trans (by rw [geometricQ_eq]; rfl)
  rw [← he]
  exact fifteen ⟨hl _ (.inl rfl),fun i => hl _ (.inr (.inl ⟨i,rfl⟩)),
    fun i => hl _ (.inr (.inr (.inl ⟨i,rfl⟩))),
    fun i j hij => hl _ (.inr (.inr (.inr ⟨i,j,hij,rfl⟩)))⟩

end Twisted.Weighted.Graph

/-! Simultaneous choice including smooth inverse angular maps. -/
namespace Twisted.Schedule.Spin
open Filter Topology Glide Weighted
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop}

namespace Normal
theorem physical {ρ ε : ℝ} (n k : ℕ) (B R : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (hd : u < ρ/2) (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    ∃ t, ∃ ht : 0 < t, t < min 1 ε ∧ Small (initialSetup n hu hρ hs hd) k ε t ∧
    Both (initialSetup n hu hρ hs hd) t ∧
    ∃ X : Plan n u ρ B (smallChoice t ht), R < X.L ∧ Q (1/X.L) ∧
      Close X.G k ε (1/X.L) ∧ Close X.G k ε (-(1/X.L)) := by
  let h := initialSetup n hu hρ hs hd
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), Small h k ε t :=
    (eventually_small h he k).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < min 1 ε :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (lt_min zero_lt_one he))] with t ht hu
      exact ⟨ht,hu⟩
  obtain ⟨t,⟨ht,ht'⟩,hs',hb⟩ := (hl.and (hsmall.and ((changes h).filter_mono nhdsWithin_le_nhds))).exists
  let p := smallChoice t ht
  let f := (h.isotopy p).G
  have hc := close_gluing h p k he
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hz : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → Q s ∧ Close f k ε s ∧ Close f k ε (-s) := by
    filter_upwards [hQ,hc,hn.eventually hc] with s h₁ h₂ h₃
    exact fun hp => ⟨h₁ hp,h₂,h₃⟩
  obtain ⟨X,hL,hT,_⟩ := Plan.exists_plan n p B R hu hρ hs hd he hz
  exact ⟨t,ht,ht',hs',hb,X,hL,hT⟩

end Normal

def Adaptive.Active (Y : Adaptive u ρ B Q) : Prop :=
  ∀ n, Normal.Both (initialSetup n Y.hu Y.hρ Y.hs Y.hd) (Y.τ n)

theorem activated (B : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (hd : u < ρ/2)
    (hQ : ∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) :
    ∃ Y : Adaptive u ρ B Q, Y.Active := by
  have H := fun n : ℕ => Normal.physical n (n+4) B (n:ℝ) hu hρ hs hd (tol_pos n) (hQ n)
  have K := fun n => (H n).choose_spec.choose_spec
  have J := fun n => (K n).2.2.2.choose_spec
  exact ⟨⟨hu,hρ,hs,hd,fun n => (H n).choose, fun n => (H n).choose_spec.choose,
    fun n => ⟨(K n).1,(K n).2.1⟩,fun n => (K n).2.2.2.choose,
    fun n => (J n).1,fun n => (J n).2.1,fun n => (J n).2.2⟩,fun n => (K n).2.2.1⟩

theorem physical_selection :
    ∃ ρ u : ℝ, EndMargin Geo.base ρ ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < u ∧ u < ρ/2 ∧
      ∀ B : ℝ, ∀ P : ℕ → ℝ → Prop,
        (∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → P n t) → ∃ Y : Adaptive u ρ B P, Y.Active := by
  obtain ⟨ρ,hρ,hs,hm⟩ := Geo.radius
  have hu : 0 < ρ/4 := by positivity
  have hd : ρ/4 < ρ/2 := by linarith
  exact ⟨ρ,ρ/4,hm.mono (by linarith),hρ,hs,hu,hd,
    fun B _ hP => activated B hu hρ hs hd hP⟩

end Twisted.Schedule.Spin

/-! Smooth interpolation of the two physical normal relabelings, after
    the contact deformation and geodesic translation. -/
namespace Twisted.Glide
open Hopf.AngularCharts LabelExtension Filter Topology

theorem compose_on_sphere {f g : ℝ → Label → Label}
    (hf : ∀ k : ℕ, ContDiffOn ℝ k (onSphere fun t q => (f t q).val) regularLabels)
    (hg : ∀ k : ℕ, ContDiffOn ℝ k (onSphere fun t q => (g t q).val) regularLabels)
    (k : ℕ) : ContDiffOn ℝ k (onSphere fun t q => (g t (f t q)).val) regularLabels := by
  let F := fun z : ℝ × Atlas.X => (z.1,onSphere (fun t q => (f t q).val) z)
  have hF : ContDiffOn ℝ k F regularLabels := contDiffOn_fst.prodMk (hf k)
  have hv (t : ℝ) (q : Label) : F (t,q.val) = (t,(f t q).val) :=
    Prod.ext rfl (onSphere_eq (fun s y => (f s y).val) t q)
  have hm : Set.MapsTo F regularLabels regularLabels := by
    rintro ⟨t,x⟩ hx
    let q : Label := ⟨x,hx.2⟩
    change F (t,q.val) ∈ regularLabels
    rw [hv]
    exact ⟨hx.1,(f t q).property⟩
  apply ((hg k).comp hF hm).congr
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  change onSphere _ (t,q.val) = onSphere _ (F (t,q.val))
  rw [hv,onSphere_eq,onSphere_eq]

theorem smooth_trans {A B : ℝ → Label ≃ Label}
    (hA : SmoothForward A ∧ SmoothInverse A) (hB : SmoothForward B ∧ SmoothInverse B) :
    SmoothForward (fun t => (A t).trans (B t)) ∧ SmoothInverse (fun t => (A t).trans (B t)) :=
  ⟨compose_on_sphere (f:=fun t q => A t q) (g:=fun t q => B t q) hA.1 hB.1,
   compose_on_sphere (f:=fun t q => (B t).symm q) (g:=fun t q => (A t).symm q) hB.2 hA.2⟩

def ramp (t : ℝ) := Real.smoothTransition (t-1)

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem ramp_left {t : ℝ} (h : t ≤ 1) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem ramp_right {t : ℝ} (h : 2 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

variable {l r : Atlas.X → ℝ} (L : TiltFamily l) (R : TiltFamily r)

def tiltedAtlas (A : ℝ → Label ≃ Label) (t : ℝ) :=
  ((A t).trans (L.map (1-ramp t))).trans (R.map (ramp t))

theorem tiltedAtlas_smooth {A : ℝ → Label ≃ Label} (hA : SmoothForward A ∧ SmoothInverse A) :
    SmoothForward (tiltedAtlas L R A) ∧ SmoothInverse (tiltedAtlas L R A) := by
  have h : ContDiff ℝ ∞ (fun t => 1-ramp t) := contDiff_const.sub ramp_smooth
  exact smooth_trans (smooth_trans hA
    ⟨L.forward _ h,L.inverse _ h⟩) ⟨R.forward _ ramp_smooth,R.inverse _ ramp_smooth⟩

theorem tilted_left (A : ℝ → Label ≃ Label) {t : ℝ} (ht : t ≤ 1) (q : Label) :
    tiltedAtlas L R A t q = End8.spinI (-l (A t q).val) (A t q) := by
  simp only [tiltedAtlas,Equiv.trans_apply,ramp_left ht,sub_zero,
    L.eq 1 (by norm_num),R.eq 0 (by norm_num),one_mul,zero_mul,neg_zero,End8.spinI_zero]

theorem tilted_right (A : ℝ → Label ≃ Label) {t : ℝ} (ht : 2 ≤ t) (q : Label) :
    tiltedAtlas L R A t q = End8.spinI (-r (A t q).val) (A t q) := by
  simp only [tiltedAtlas,Equiv.trans_apply,ramp_right ht,sub_self,
    L.eq 0 (by norm_num),R.eq 1 (by norm_num),one_mul,zero_mul,neg_zero,End8.spinI_zero]

end Twisted.Glide

/-! The selected normal shifts and the selected contact deformation in
    the same smooth cylinder. The end identifications follow directly
    from the cutoff formulas. -/
namespace Twisted.Schedule.Spin.Plan
open Glide Resonant Hopf.AngularCharts Filter Topology

variable {n : ℕ} {u ρ C : ℝ} {p : Choice}
variable (x : Plan n u ρ C p) {s : ℝ} (hs : |s| < 1)

def normShift (i : Side) (s : ℝ) : Atlas.X → ℝ :=
  Normal.ambient (initialSetup n x.hu x.hρ x.hs x.h) i s

theorem normShift_eq (i : Side) (s : ℝ) (q : Label) :
    x.normShift i s q.val = Normal.shift (initialSetup n x.hu x.hρ x.hs x.h) i s q :=
  Normal.ambient_eq _ _ _ _

def tiltData : Gluing (u^2) (amplitude n) where
  l := x.normShift .minus s
  r := x.normShift .plus s
  Q := x.preTilt.Q
  R := x.preTilt.R
  restrict := x.preTilt.restrict
  mapSmooth := x.preTilt.mapSmooth
  commutes := x.preTilt.commutes
  leftSmooth := Normal.ambient_smooth (initialSetup n x.hu x.hρ x.hs x.h) .minus hs
  rightSmooth := Normal.ambient_smooth (initialSetup n x.hu x.hρ x.hs x.h) .plus hs
  leftInv := Normal.ambient_inv (initialSetup n x.hu x.hρ x.hs x.h) .minus s
  rightInv := Normal.ambient_inv (initialSetup n x.hu x.hρ x.hs x.h) .plus s

variable (l : TiltFamily (x.normShift .minus s)) (r : TiltFamily (x.normShift .plus s))

def tiltAtlas := tiltedAtlas l r x.glue

theorem tiltAtlas_smooth : SmoothForward (x.tiltAtlas l r) ∧ SmoothInverse (x.tiltAtlas l r) :=
  tiltedAtlas_smooth l r x.glue_smooth

theorem tiltEnds : Ends (x.tiltAtlas l r) (x.tiltData hs) := by
  constructor
  · intro t _ ht q
    rw [tiltAtlas,tilted_left _ _ _ (by linarith),x.glue_left (by linarith)]
    rfl
  · intro t _ ht q
    have hh : 2 ≤ t := by linarith [Real.pi_gt_three]
    rw [tiltAtlas,tilted_right _ _ _ hh,x.glue_right hh]
    change _ = End8.spinI (-x.normShift .plus s (x.glue 2 q).val) (x.glue 2 q)
    rw [x.glue_right le_rfl]

def tiltCylinder : Cylinder :=
  cylinder (sq_pos_of_pos x.hu) (amplitude n) (x.tiltAtlas_smooth l r).1 (x.tiltAtlas_smooth l r).2

def tiltFirst : Atlas.Tensor :=
  (x.tiltData hs).first (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n))

theorem tilt_variation : Atlas.Variation (x.tiltFirst hs l r) :=
  (x.tiltData hs).first_variation (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n))

theorem tilt_core (c : Atlas.Chart) (w : Atlas.X) (hw : Atlas.w w = 0) :
    ∀ᶠ y in 𝓝 w, ∀ i j, x.tiltFirst hs l r c y i j =
      Glide.Lift.tangential (u^2) (amplitude n) c y i j :=
  (x.tiltData hs).first_germ (sq_pos_of_pos x.hu) (x.tiltAtlas_smooth l r).1
    (x.tiltAtlas_smooth l r).2 (returns (sq_pos_of_pos x.hu) (large n)) c w hw

end Twisted.Schedule.Spin.Plan

/-! Products of smooth one-forms and coefficients in the inverse spin chart. -/
namespace Twisted.Glide.Mix
open LabelExtension Kernel9

abbrev Input := ℝ × Atlas.X
abbrev Args := Input × Input × Input
def valid : Set Args := {z | z.1 ∈ regularLabels}

theorem coefficient {f : FieldOnCylinder} (hf : RegularField f) (n : ℕ) :
    ContDiffOn ℝ n (fun z : Args => onLabel f z.1) valid := by
  obtain ⟨g,hg,he⟩ := hf
  have ha : ContDiffOn ℝ n g regularLabels := fun x hx =>
    (contDiffAt_infty.mp (hg x hx.1) n).contDiffWithinAt
  have hb : ContDiffOn ℝ n (fun z : Args => g z.1) valid :=
    ha.comp contDiffOn_fst (fun _ hx => hx)
  apply hb.congr
  intro z hz
  have ht : z.1 ∈ regularLabels := hz
  let q : Label := ⟨z.1.2,ht.2⟩
  exact (onLabel_eq f z.1.1 q).trans (he z.1.1 q ht.1).symm

variable {F H : Input → Input →ₗ[ℝ] ℝ}

theorem symPair (n : ℕ)
    (hf : ContDiff ℝ n (fun z : Input × Input => F z.1 z.2))
    (hh : ContDiff ℝ n (fun z : Input × Input => H z.1 z.2)) :
    ContDiffOn ℝ n (fun z : Args =>
      F z.1 z.2.1 * H z.1 z.2.2 + H z.1 z.2.1 * F z.1 z.2.2) valid := by
  have h₁ : ContDiff ℝ n (fun z : Args => (z.1,z.2.1)) := contDiff_fst.prodMk contDiff_snd.fst
  have h₂ : ContDiff ℝ n (fun z : Args => (z.1,z.2.2)) := contDiff_fst.prodMk contDiff_snd.snd
  exact (((hf.comp h₁).mul (hh.comp h₂)).add ((hh.comp h₁).mul (hf.comp h₂))).contDiffOn

end Twisted.Glide.Mix

/-! Pull back a bilinear form on the regular cylinder to the four
charts of the ruled surface, extending it by zero at each core. -/
namespace Twisted.Glide.Mix
open Atlas Hopf Hopf.AngularCharts

def pullback (A : ℝ → Label ≃ Label)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ) : Atlas.Tensor :=
  fun c x i j => if Atlas.w x = 0 then 0 else
    F (inverseMap A c x) (fderiv ℝ (inverseMap A c) x (Atlas.e i))
      (fderiv ℝ (inverseMap A c) x (Atlas.e j))

variable {A : ℝ → Label ≃ Label}

theorem eval_pullback (A : ℝ → Label ≃ Label)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ)
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (u v : Atlas.X) :
    Atlas.eval (pullback A F) c x u v = F (inverseMap A c x)
      (fderiv ℝ (inverseMap A c) x u) (fderiv ℝ (inverseMap A c) x v) := by
  have hb (a : Atlas.X) : (∑ i : I4, a i • Atlas.e i) = a := by
    funext j; simp [Finset.sum_apply,Atlas.e]
  conv_rhs => rw [← hb u,← hb v]
  simp only [Atlas.eval,pullback,if_neg hw,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  poly_close

theorem pullback_change (hi : SmoothInverse A)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ)
    {c d : Chart} {x : Atlas.X} (h : overlap c d x) (u v : Atlas.X) :
    Atlas.eval (pullback A F) c x u v =
      Atlas.eval (pullback A F) d (chartChange c d x)
        (fderiv ℝ (chartChange c d) x u) (fderiv ℝ (chartChange c d) x v) := by
  have hw := Hopf.regular_iff h.samePoint
  by_cases hx : Atlas.w x ≠ 0
  · rw [eval_pullback A F c hx,eval_pullback A F d (hw.mp hx),
      inverseMap_fderiv_change hi hx h,inverseMap_fderiv_change hi hx h,
      inverseMap_change h.samePoint A]
  · simp [Atlas.eval,pullback,not_not.mp hx,not_not.mp (mt hw.mpr hx)]

theorem pullback_compatible (hi : SmoothInverse A)
    (F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ) :
    Atlas.Compatible (pullback A F) := by
  constructor
  · intro i j x hz u v
    have he : chartChange (i,j) (!i,j) = changeBase j := by
      funext y; cases i <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using pullback_change hi F
      (samePoint_iff_change.mp (SamePoint.base i j x hz)).1 u v
  · intro i j x hw u v
    have he : chartChange (i,j) (i,!j) = changeFiber := by
      funext y; cases j <;> simp [chartChange,acrossBase,acrossFiber]
    simpa only [he] using pullback_change hi F
      (samePoint_iff_change.mp (SamePoint.fiber i j x hw)).1 u v

theorem pullback_symmetric (A : ℝ → Label ≃ Label)
    {F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ}
    (hs : ∀ t (q : Label), regular t → ∀ u v, F (t,q.val) u v = F (t,q.val) v u)
    (c : Chart) (x : Atlas.X) (i j : I4) :
    pullback A F c x i j = pullback A F c x j i := by
  by_cases hw : Atlas.w x = 0
  · simp [pullback,hw]
  · simp only [pullback,if_neg hw,inverseMap_eq A c hw]
    exact hs _ _ (time_regular c hw) _ _

end Twisted.Glide.Mix

/-! Smooth extension of a bilinear regular-cylinder correction. Joint
    differentiability is required only after applying the bilinear form
    to two vector arguments. No values off the spin sphere matter. -/
namespace Twisted.Glide.Mix
open Atlas Hopf Hopf.AngularCharts Filter Topology

variable {A : ℝ → Label ≃ Label}
  {F : (ℝ × Atlas.X) → (ℝ × Atlas.X) →ₗ[ℝ] (ℝ × Atlas.X) →ₗ[ℝ] ℝ}

theorem core_zero (A : ℝ → Label ≃ Label)
    (h0 : ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → F (t,q.val) = 0)
    (c : Chart) (x : Atlas.X) (hx : Atlas.w x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ i j, pullback A F c y i j = 0 := by
  obtain ⟨δ,hδ,h⟩ := h0
  have hc : Continuous (chartDepth c) := continuous_const.mul
    (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))
  have he : ∀ᶠ y in 𝓝 x, chartDepth c y < δ :=
    hc.continuousAt.eventually (gt_mem_nhds (by rw [chartDepth_zero c hx]; exact hδ))
  filter_upwards [he] with y hy
  intro i j
  by_cases hw : Atlas.w y = 0
  · simp only [pullback,if_pos hw]
  have h₁ : time c y < δ ∨ Real.pi - δ < time c y := by
    rw [chartDepth_eq c hw] at hy
    split at hy
    · exact Or.inr (by linarith)
    · exact Or.inl hy
  simp only [pullback,if_neg hw,inverseMap_eq A c hw,
    h (time c y) (inverseLabel A c y hw) (time_regular c hw) h₁,LinearMap.zero_apply]

theorem regular_pullback (hi : SmoothInverse A)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n
      (fun z : (ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X) => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ LabelExtension.regularLabels})
    (c : Chart) {x : Atlas.X} (hw : Atlas.w x ≠ 0) (i j : I4) (n : ℕ) :
    ContDiffAt ℝ n (fun y => pullback A F c y i j) x := by
  let f := fun y => (inverseMap A c y,
    fderiv ℝ (inverseMap A c) y (Atlas.e i),
    fderiv ℝ (inverseMap A c) y (Atlas.e j))
  let s : Set ((ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X)) :=
    {z | z.1 ∈ LabelExtension.regularLabels}
  have h₁ := inverseMap_smooth hi c hw
  have hd := h₁.fderiv_right (m := ∞) (by simp)
  have hf : ContDiffAt ℝ n f x :=
    contDiffAt_infty.mp (h₁.prodMk ((hd.clm_apply (contDiffAt_const (c:=Atlas.e i))).prodMk
      (hd.clm_apply (contDiffAt_const (c:=Atlas.e j))))) n
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ s := by
    filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
    change inverseMap A c y ∈ LabelExtension.regularLabels
    rw [inverseMap_eq A c hy]
    exact ⟨time_regular c hy,(inverseLabel A c y hy).property⟩
  have h := ((hF n _ hs.self_of_nhds).comp x hf.contDiffWithinAt
    (Set.mapsTo_preimage f s)).contDiffAt hs
  apply h.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  simp only [pullback,if_neg hy,Function.comp_apply,f]

theorem pullback_smooth (hi : SmoothInverse A)
    (hF : ∀ n : ℕ, ContDiffOn ℝ n
      (fun z : (ℝ × Atlas.X) × (ℝ × Atlas.X) × (ℝ × Atlas.X) => F z.1 z.2.1 z.2.2)
      {z | z.1 ∈ LabelExtension.regularLabels})
    (h0 : ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → F (t,q.val) = 0)
    (c : Chart) (i j : I4) (n : ℕ) :
    ContDiff ℝ n (fun y => pullback A F c y i j) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hw : Atlas.w x = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [core_zero A h0 c x hw] with y hy
    exact hy i j
  exact regular_pullback hi hF c hw i j n

end Twisted.Glide.Mix

/-! The four cylinder covectors before the normal-angle perturbations. -/
namespace Twisted.Glide.Mix
open Hopf

def T (_a _p : ℝ) (_z : Params) : Params →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ Atlas.X

def K (a p : ℝ) (z : Params) : Params →ₗ[ℝ] ℝ where
  toFun u := alpha a p z.2 u.2
  map_add' u v := by simp [alpha,dotProduct_add,radialZ]; poly_close
  map_smul' c u := by simp [alpha,dotProduct_smul,radialZ]; poly_close

def I (a p : ℝ) (z : Params) : Params →ₗ[ℝ] ℝ where
  toFun u := -omega a p z.2 u.2 / 2
  map_add' u v := by simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_add]; poly_close
  map_smul' c u := by simp [omega,Coframe.i,Coframe.j,Coframe.k,dotProduct_smul]; poly_close

def J (a p : ℝ) (z : Params) : Params →ₗ[ℝ] ℝ where
  toFun u := beta a p z.2 u.2
  map_add' u v := by simp [beta,dotProduct_add,radialZ]; poly_close
  map_smul' c u := by simp [beta,dotProduct_smul,radialZ]; poly_close

theorem T_apply (a p : ℝ) (z v : Params) : T a p z v = v.1 := rfl
theorem K_apply (a p : ℝ) (z v : Params) : K a p z v = alpha a p z.2 v.2 := rfl
theorem I_apply (a p : ℝ) (z v : Params) : I a p z v = -omega a p z.2 v.2 / 2 := rfl
theorem J_apply (a p : ℝ) (z v : Params) : J a p z v = beta a p z.2 v.2 := rfl

theorem K_time (a p : ℝ) (z : Params) : K a p z (1,0) = 0 := by simp [K_apply,alpha,radialZ]
theorem I_time (a p : ℝ) (z : Params) : I a p z (1,0) = 0 := by
  simp [I_apply,omega,Coframe.i,Coframe.j,Coframe.k]
theorem J_time (a p : ℝ) (z : Params) : J a p z (1,0) = 0 := by simp [J_apply,beta,radialZ]

theorem K_field {a : ℝ} (ha : 0 < a) (p t : ℝ) (q : Label) :
    K a p (t,q.val) (0,field a p q.val) = 1 := alpha_field ha p q
theorem I_field (a p t : ℝ) (q : Label) : I a p (t,q.val) (0,field a p q.val) = 0 := by
  simp [I_apply,omega_field]
theorem J_field (a p t : ℝ) (q : Label) : J a p (t,q.val) (0,field a p q.val) = 0 :=
  beta_field a p q

theorem T_smooth {a : ℝ} (_ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => T a p z.1 z.2) := by
  simp only [T_apply]
  fun_prop

theorem K_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => K a p z.1 z.2) :=
  (smooth_alpha ha n).comp (f := fun z : Params × Params => (p,z.1.2,z.2.2)) (by fun_prop)

theorem I_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => I a p z.1 z.2) :=
  ((smooth_omega ha n).comp (f := fun z : Params × Params => (p,z.1.2,z.2.2))
    (by fun_prop)).neg.div_const 2

theorem J_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun z : Params × Params => J a p z.1 z.2) :=
  (smooth_beta ha n).comp (f := fun z : Params × Params => (p,z.1.2,z.2.2)) (by fun_prop)

theorem I_round (a : ℝ) (z v : Params) : I a 0 z v = σ₁ z.2 v.2 := by
  simp [I_apply,omega,Coframe.i,dotProduct,Fin.sum_univ_succ,End8.generatorI,σ₁]
  poly_close

theorem J_round (a : ℝ) (z v : Params) : J a 0 z v = σ₂ z.2 v.2 := by
  simp [J_apply,beta,dotProduct,Fin.sum_univ_succ,Gauge9.generatorJ,σ₂]
  poly_close

theorem K_round (a : ℝ) (z v : Params) : K a 0 z v = σ₃ z.2 v.2 := by
  simp [K_apply,alpha,dotProduct,Fin.sum_univ_succ,σ₃]
  poly_close

/-! The four mixed first-order fields after subtracting the two pole profiles.
The same collar width works for all labels and all four components. -/
open Kernel9 End8

def ki (δ : ℝ) : FieldOnCylinder :=
  fun t q => First9.ki δ t q + bPlus t * First9.Hp' q

def kj (δ : ℝ) : FieldOnCylinder :=
  fun t q => First9.kj δ t q - bMinus t * Hm q

theorem ki_regular (δ : ℝ) : RegularField (ki δ) :=
  (First9.ki_regular δ).add
    ((RegularField.radial_of_smooth bPlus_smooth).mul (RegularField.label First9.hp_smooth))

theorem kj_regular (δ : ℝ) : RegularField (kj δ) :=
  (First9.kj_regular δ).sub
    ((RegularField.radial_of_smooth bMinus_smooth).mul (RegularField.label First9.hm_smooth))

theorem vanish {δ t : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) (ht : regular t)
    (he : t ≤ δ ∨ Real.pi - t ≤ δ) (q : Label) :
    First9.ti t q = 0 ∧ First9.tj t q = 0 ∧ ki δ t q = 0 ∧ kj δ t q = 0 := by
  have hc : First9.cutoff δ t = 0 :=
    he.elim (First9.cut_left hδ) (First9.cut_right hδ)
  have hj : First9.ti t q = 0 ∧ First9.tj t q = 0 := by
    rcases he with hl | hr
    · have h := First9.left_jet hδ hd ht hl q
      exact ⟨h.2.2.1,h.2.2.2.1⟩
    · have h := First9.right_jet hδ hd ht hr q
      exact ⟨h.2.2.1,h.2.2.2.1⟩
  exact ⟨hj.1,hj.2,by simp [ki,First9.ki,hc],by simp [kj,First9.kj,hc]⟩

/-! The mixed part of the first variation in the moving cylinder frame.
The four coefficients are evaluated on unit labels and set to zero
off the unit sphere. -/
open LabelExtension
local notation "E" => ℝ × Atlas.X

private def symmetricPair (f g : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := f u • g + g u • f
  map_add' := by intro u v; simp only [map_add,add_smul]; abel
  map_smul' := by intro c u; simp [mul_smul,smul_add]

def value (a p δ : ℝ) (z : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  onLabel First9.ti z • symmetricPair (T a p z) (I a p z) +
  onLabel First9.tj z • symmetricPair (T a p z) (J a p z) +
  onLabel (ki δ) z • symmetricPair (K a p z) (I a p z) +
  onLabel (kj δ) z • symmetricPair (K a p z) (J a p z)

theorem value_apply (a p δ : ℝ) (z u v : E) :
    value a p δ z u v =
      onLabel First9.ti z * (T a p z u * I a p z v + I a p z u * T a p z v) +
      onLabel First9.tj z * (T a p z u * J a p z v + J a p z u * T a p z v) +
      onLabel (ki δ) z * (K a p z u * I a p z v + I a p z u * K a p z v) +
      onLabel (kj δ) z * (K a p z u * J a p z v + J a p z u * K a p z v) := rfl

theorem value_symm (a p δ : ℝ) (z u v : E) : value a p δ z u v = value a p δ z v u := by
  rw [value_apply,value_apply]
  poly_close

theorem value_zero (a p : ℝ) {δ t : ℝ} (hδ : 0 < δ) (hd : δ < 1/4)
    (ht : regular t) (he : t ≤ δ ∨ Real.pi - t ≤ δ) (q : Label) :
    value a p δ (t,q.val) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := vanish hδ hd ht he q
  simp [value,onLabel_eq,h₁,h₂,h₃,h₄]

theorem value_germs (a p : ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/4) :
    ∃ b : ℝ, 0 < b ∧ ∀ t (q : Label), regular t →
      t < b ∨ Real.pi - b < t → value a p δ (t,q.val) = 0 := by
  refine ⟨δ,hδ,?_⟩
  intro t q ht he
  apply value_zero a p hδ hd ht _ q
  exact he.imp (fun h => h.le) (fun h => by linarith)

theorem value_TT (a p δ : ℝ) (z : E) : value a p δ z (1,0) (1,0) = 0 := by
  simp [value_apply,I_time,J_time]

theorem value_TX (a p δ t : ℝ) (q : Label) :
    value a p δ (t,q.val) (1,0) (0,field a p q.val) = 0 := by
  simp [value_apply,I_time,J_time,I_field,J_field]

theorem value_XX (a p δ t : ℝ) (q : Label) :
    value a p δ (t,q.val) (0,field a p q.val) (0,field a p q.val) = 0 := by
  simp [value_apply,I_field,J_field]

end Twisted.Glide.Mix

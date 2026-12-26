import FamEndIntervals

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-! The entries of the cylinder metric and their derivatives in one
    fixed chart. The correction term in the lower symbol differentiates
    the moving frame. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

structure Link (A : ℝ → Label ≃ Label) (c : Chart) (g : Atlas.Tensor) (m : Form) : Prop where
  forward : SmoothForward A
  metric : IsMetric g (inverseField g)
  eq : ∀ t, ∀ ht : regular t, ∀ q, Patch A c t q → ∀ i j,
    coordinateForm g c (fixedMap A c (t,q.val))
      (d i (fixedMap A c) (t,q.val)) (d j (fixedMap A c) (t,q.val)) =
        atR ht q (m i j)

variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label}
  {g : Atlas.Tensor} {m : Form}

theorem link (hf : SmoothForward A) (hg : IsMetric g (inverseField g))
    (he : ∀ r, ∀ hr : regular r, ∀ y : Label, ∀ i j,
      eval g (chart (A r y)) (point (Real.tan (r/2)) (A r y))
        (Glide.push A r y (frameVelocity y i)) (Glide.push A r y (frameVelocity y j)) =
        atR hr y (m i j)) : Link A c g m := by
  refine ⟨hf,hg,?_⟩
  intro r hr y hy i j
  obtain ⟨ho,hw⟩ := samePoint_iff_change.mp (represents hr hy)
  rw [coordinateForm_eval,transition hf hr hy,transition hf hr hy,← hw,
    ← hg.transition.on_overlap ho]
  exact he r hr y i j

def lowerField (g : Atlas.Tensor) (c : Chart) (F : Domain → X) (i j k : Idx) (z : Domain) :=
  mixedGamma g c (F z) (d i F z) (d j F z) (d k F z) +
    coordinateForm g c (F z) (d i (d j F) z) (d k F z)

namespace Link
variable (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
local notation "F" => (fixedMap A c)
local notation "z" => (t,q.val)
include L ht hx

theorem entry (i j k : Idx) :
    atR ht q (dir i (m j k)) =
      firstD g c (F z) (d j F z) (d k F z) (d i F z) +
        coordinateForm g c (F z) (d i (d j F) z) (d k F z) +
        coordinateForm g c (F z) (d j F z) (d i (d k F) z) := by
  have hs := smooth L.forward ht hx
  have hd := Dmetric L.metric c i hs (d_smooth hs j) (d_smooth hs k)
  exact (jet L.forward ht hx hd.diff (fun r hr y hy => L.eq r hr y hy j k) i).trans hd.eq

theorem br (i j k : Idx) :
    atR ht q (Geo.Koszul.bracket (m i) j k) =
      coordinateForm g c (F z) (d i F z) (d j (d k F) z) -
      coordinateForm g c (F z) (d i F z) (d k (d j F) z) := by
  rw [bracket_eval,← map_sub,bracket (smooth L.forward ht hx),map_sum]
  simp only [map_smul,smul_eq_mul,L.eq _ ht _ hx,mul_comm]

theorem lower (i j k : Idx) :
    atR ht q (first m i j k) = lowerField g c F i j k z := by
  simp only [first_at,gamma,map_add,map_sub,L.entry ht hx,L.br ht hx,lowerField,mixedGamma,
    form_symm L.metric c (F z)]
  poly_close

theorem derivative (i j l k : Idx) :
    atR ht q (dir i (first m j l k)) =
      dChrist g c (F z) (d j F z) (d l F z) (d k F z) (d i F z) +
      mixedGamma g c (F z) (d i (d j F) z) (d l F z) (d k F z) +
      mixedGamma g c (F z) (d j F z) (d i (d l F) z) (d k F z) +
      mixedGamma g c (F z) (d j F z) (d l F z) (d i (d k F) z) +
      (firstD g c (F z) (d j (d l F) z) (d k F z) (d i F z) +
        coordinateForm g c (F z) (d i (d j (d l F)) z) (d k F z) +
        coordinateForm g c (F z) (d j (d l F) z) (d i (d k F) z)) := by
  have hs := smooth L.forward ht hx
  have hf := d_smooth hs
  have hd := (Dgamma L.metric c i hs (hf j) (hf l) (hf k)).add
    (Dmetric L.metric c i hs (d_smooth (hf l) j) (hf k))
  exact (jet L.forward ht hx hd.diff (fun _ hr _ hy => (L.lower hr hy j l k).symm) i).trans hd.eq

end Link
end Twisted.PacketChart

/-! Identification of each contraction of first-kind symbols via the
    actual inverse metric. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

def assemble (F : Domain → X) (z : Domain) (v : PointVec) :=
  ∑ i, v i • d i F z

def cov (g : Atlas.Tensor) (c : Chart) (F : Domain → X) (i j : Idx) (z : Domain) :=
  gammaVec g (inverseField g) c (F z) (d i F z) (d j F z) + d i (d j F) z

variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label}
  {g : Atlas.Tensor} {m : Form}

namespace Link
variable (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
local notation "F" => (fixedMap A c)
local notation "z" => (t,q.val)
variable (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
include L ht hx

theorem lower_eq (v : PointVec) (k : Idx) :
    Geo.Koszul.lower ht q m v k = coordinateForm g c (F z) (d k F z) (assemble F z v) := by
  simp only [Geo.Koszul.lower,atMat,Matrix.mulVec,dotProduct,Matrix.of_apply,assemble,
    map_sum,map_smul,smul_eq_mul,L.eq _ ht _ hx,mul_comm]

theorem metricPair_eq (u v : PointVec) :
    metricPair ht q m u v = coordinateForm g c (F z) (assemble F z u) (assemble F z v) := by
  rw [form_symm L.metric]
  conv_rhs => lhs; rw [assemble]
  simp only [metricPair,dotProduct, L.lower_eq ht hx,map_sum,map_smul,smul_eq_mul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,mul_comm]

include hs hd in
theorem raised_eq (i j : Idx) :
    assemble F z (raised ht q m i j) = cov g c F i j z := by
  apply L.metric.eq_of_pairings c (F z)
  intro u
  obtain ⟨v,rfl⟩ := hs u
  conv_lhs => lhs; rw [assemble]
  conv_rhs => lhs; rw [assemble]
  simp only [map_sum,ContinuousLinearMap.sum_apply,map_smul,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← L.lower_eq ht hx,lower_raised ht q hd,L.lower ht hx,cov,map_add,
    gammaVec_pair L.metric,lowerField,form_symm L.metric _ _ (d k F z)]

include hs hd in
theorem pair_eq (i j k l : Idx) :
    metricPair ht q m (raised ht q m i j) (raised ht q m k l) =
      gammaPair g (inverseField g) c (F z) (d i F z) (d j F z) (d k F z) (d l F z) +
      mixedGamma g c (F z) (d i F z) (d j F z) (d k (d l F) z) +
      mixedGamma g c (F z) (d k F z) (d l F z) (d i (d j F) z) +
      coordinateForm g c (F z) (d i (d j F) z) (d k (d l F) z) := by
  rw [L.metricPair_eq ht hx,L.raised_eq ht hx hs hd,L.raised_eq ht hx hs hd]
  simp only [cov,map_add,ContinuousLinearMap.add_apply,gammaVec_pair L.metric,
    form_symm L.metric c (F z),gammaPair]
  have hflip := gammaPair_flip L.metric c (F z) (d i F z) (d j F z) (d k F z) (d l F z)
  unfold gammaPair at hflip
  rw [hflip]
  poly_close

end Link
end Twisted.PacketChart

/-! Equality of the Koszul curvature packet and the atlas curvature
    in the pushed, noncommuting spin frame. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

variable {g h : Atlas.Tensor}

theorem second_swap (hg : IsMetric g h) (c : Chart) (x a b i j : X) :
    secondD g c x a b i j = secondD g c x a b j i :=
  congrArg (fun f : X →L[ℝ] X →L[ℝ] ℝ => f a b)
    (((contDiff_infty.mp (hg.coordinateForm_smooth c) 2).contDiffAt (x:=x)).isSymmSndFDerivAt
      (by norm_num) j i)

theorem dChrist_diff (hg : IsMetric g h) (c : Chart) (x i j k l : X) :
    dChrist g c x j l k i - dChrist g c x i l k j = curvLin g c x i j k l := by
  simp only [dChrist,curvLin,second_swap hg]
  poly_close

theorem gamma_metric (hg : IsMetric g h) (c : Chart) (x i a b : X) :
    mixedGamma g c x i a b + mixedGamma g c x i b a = firstD g c x a b i := by
  simp only [mixedGamma,firstD_swap hg]
  ring

namespace Link
variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label} {m : Form}
    (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
    (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
local notation "F" => (fixedMap A c)
local notation "z" => (t,q.val)
include L ht hx

include hd in
theorem lower_bracket (i j k l : Idx) :
    (∑ r, structureCoeff i j r * Geo.Koszul.lower ht q m (raised ht q m r l) k) =
      mixedGamma g c (F z) (d i (d j F) z) (d l F z) (d k F z) -
      mixedGamma g c (F z) (d j (d i F) z) (d l F z) (d k F z) +
      (coordinateForm g c (F z) (d i (d j (d l F)) z) (d k F z) -
        coordinateForm g c (F z) (d j (d i (d l F)) z) (d k F z)) := by
  have hf := smooth L.forward ht hx
  have hu (a b : X) : mixedGamma g c (F z) a (d l F z) (d k F z) -
      mixedGamma g c (F z) b (d l F z) (d k F z) =
      mixedGamma g c (F z) (a-b) (d l F z) (d k F z) := by
    simp only [mixedGamma,firstD,map_sub,ContinuousLinearMap.sub_apply]
    poly_close
  rw [hu,bracket hf]
  have hm (a b : X) : coordinateForm g c (F z) a (d k F z) -
      coordinateForm g c (F z) b (d k F z) = coordinateForm g c (F z) (a-b) (d k F z) := by
    rw [map_sub];rfl
  rw [hm,bracket (d_smooth hf l)]
  simp only [lower_raised ht q hd,L.lower ht hx,lowerField,mixedGamma,firstD,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  poly_close

include hs hd in
theorem curvature (i j k l : Idx) :
    Geo.Koszul.curvature ht q m i j k l =
      curvLin g c (F z) (d i F z) (d j F z) (d k F z) (d l F z) +
      curvQuad g (inverseField g) c (F z) (d i F z) (d j F z) (d k F z) (d l F z) := by
  rw [← firstCurvature_eq ht q hd,firstCurvature,L.derivative ht hx,L.derivative ht hx,
    L.lower_bracket ht hx hd,L.pair_eq ht hx hs hd,L.pair_eq ht hx hs hd,
    curvQuad,← dChrist_diff L.metric]
  have h₁ := gamma_metric L.metric c (F z) (d i F z) (d j (d l F) z) (d k F z)
  have h₂ := gamma_metric L.metric c (F z) (d j F z) (d i (d l F) z) (d k F z)
  have h₃ := gammaPair_flip L.metric c (F z) (d j F z) (d l F z) (d i F z) (d k F z)
  linear_combination h₂ - h₁ - h₃

end Link
end Twisted.PacketChart

/-! From ordered frame coefficients to arbitrary planes in the chart. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

def R4 (g h : Atlas.Tensor) (c : Chart) (x i j k l : X) :=
  curvLin g c x i j k l + curvQuad g h c x i j k l

variable {g h : Atlas.Tensor} (hg : IsMetric g h) (c : Chart) (x : X)
    (F : Domain → X) (z : Domain)

include hg in
theorem swap₁ (i j k l : X) :
    R4 g h c x i j k l = -R4 g h c x j i k l := by
  simp only [R4,curvLin,curvQuad,gammaPair_flip hg]
  poly_close

theorem swap₂ (i j k l : X) :
    R4 g h c x i j k l = -R4 g h c x i j l k := by
  simp only [R4,curvLin,curvQuad]
  poly_close

theorem linear₁ (v : PointVec) (j k l : X) :
    R4 g h c x (assemble F z v) j k l =
      ∑ a, v a * R4 g h c x (d a F z) j k l := by
  simp only [R4,curvLin,curvQuad,gammaPair,mixedGamma,firstD,secondD,assemble,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  poly_close

include hg in
theorem linear₂ (v : PointVec) (i j l : X) :
    R4 g h c x i j (assemble F z v) l =
      ∑ a, v a * R4 g h c x i j (d a F z) l := by
  have he (k : X) : R4 g h c x i j k l =
      curvLin g c x i j k l + (gammaPair g h c x j k i l - gammaPair g h c x i k j l) := by
    rw [R4,curvQuad,gammaPair_flip hg c x i l]
  simp only [he,curvLin,gammaPair,mixedGamma,firstD,secondD,assemble,map_sum,
    ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  poly_close

private theorem wedge_sum (A : Idx → Idx → ℝ) (hs : ∀ i j, A i j = -A j i) (v w : PointVec) :
    wedgeEval v w A = ∑ i, v i * ∑ j, w j * A i j := by
  have hz (i : Idx) : A i i = 0 := by linarith only [hs i i]
  simp only [wedgeEval,minor,Idx,Fin.sum_univ_four,hz,hs 1 0,hs 2 0,hs 3 0,hs 1 2,hs 1 3,hs 3 2]
  poly_close

theorem wedge_eval (P : X → X → ℝ) (hs : ∀ u v, P u v = -P v u)
    (hl : ∀ v w, P (assemble F z v) w = ∑ i, v i * P (d i F z) w)
    (v w : PointVec) :
    wedgeEval v w (fun i j => P (d i F z) (d j F z)) = P (assemble F z v) (assemble F z w) := by
  rw [wedge_sum _ (fun i j => hs (d i F z) (d j F z)),hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs (d i F z) (assemble F z w),hl]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs (d i F z),mul_neg]

namespace Link
variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label} {m : Form}
    (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
    (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
local notation "φ" => (fixedMap A c)
local notation "y" => (t,q.val)
include L ht hx hs hd

theorem plane_pair (a b v w : PointVec) :
    Pass.pairing (read ht q m) a b v w =
      R4 g (inverseField g) c (φ y) (assemble φ y a) (assemble φ y b)
        (assemble φ y v) (assemble φ y w) := by
  let f := R4 g (inverseField g) c (φ y)
  have hh (i j : Idx) :
      wedgeEval v w (curv (read ht q m) i j) =
        f (d i φ y) (d j φ y) (assemble φ y v) (assemble φ y w) := by
    have he : curv (read ht q m) i j = fun k l => f (d i φ y) (d j φ y) (d k φ y) (d l φ y) :=
      funext fun k => funext fun l => L.curvature ht hx hs hd i j k l
    rw [he]
    exact wedge_eval φ y (f (d i φ y) (d j φ y)) (swap₂ _ _ _ _) (fun p l =>
      linear₂ L.metric c _ φ y p _ _ l) v w
  simp only [Pass.pairing,hh]
  exact wedge_eval φ y (fun x u => f x u (assemble φ y v) (assemble φ y w))
    (fun _ _ => swap₁ L.metric _ _ _ _ _ _) (fun _ _ => linear₁ _ _ _ _ _ _ _ _) a b

theorem square (v w : PointVec) :
    wedgeSquare v w (curv (read ht q m)) =
      R4 g (inverseField g) c (φ y) (assemble φ y v) (assemble φ y w)
        (assemble φ y v) (assemble φ y w) :=
  L.plane_pair ht hx hs hd v w v w

end Link
end Twisted.PacketChart

set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

theorem along_sheet (hg : Variation g) (hf : ContDiffAt ℝ 3 F 0)
    {u v : X} {a : ℝ} (hh : ∀ᶠ z : ℝ × ℝ in 𝓝 0, coeff g d F u v (sheet z.1 z.2) = a) :
    D₂ g d F 0 u v (e 0) (e 0) = 0 ∧ D₂ g d F 0 u v (e 0) (e 1) = 0 ∧
    D₂ g d F 0 u v (e 1) (e 0) = 0 ∧ D₂ g d F 0 u v (e 1) (e 1) = 0 := by
  have h₀ : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h₁ : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : (fun r => deriv (fun s => coeff g d F u v (sheet r s)) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h₀.eventually (eventually_eventually_nhds.mpr hh)] with r hr
    have h' : Tendsto (fun s : ℝ => (r,s)) (𝓝 (0:ℝ)) (𝓝 (r,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hz : (fun s => coeff g d F u v (sheet r s)) =ᶠ[𝓝 0] fun _ => a := h'.eventually hr
    exact hz.deriv_eq.trans (deriv_const _ _)
  have hx : (fun s => coeff g d F u v (sheet s 0)) =ᶠ[𝓝 0] fun _ => a := h₀.eventually hh
  have hy : (fun s => coeff g d F u v (sheet 0 s)) =ᶠ[𝓝 0] fun _ => a := h₁.eventually hh
  have hc : D₂ g d F 0 u v (e 1) (e 0) = 0 := by
    rw [← along_twice hg hf]
    exact he.deriv_eq.trans (deriv_const _ _)
  rw [← pull_tt hg hf,← pull_xx hg hf,hx.deriv.deriv_eq,hy.deriv.deriv_eq,
    D₂_swap hg hf _ _ (e 0) (e 1),hc]
  simp

theorem Units.codazzi (hg : IsMetric g (inverseField g)) (hf : ContDiffAt ℝ 3 F 0)
    (hu : Units g d F) (hd : Dual g d F) (hp : Parallel g d F 0 (e 0) (e 1))
    (w : X) :
    let L := transD F 0
    let R := PacketChart.R4 g (inverseField g) d (F 0)
    R (L (e 0)) (L (e 1)) (L (e 0)) (L w) = 0 ∧
    R (L (e 0)) (L (e 1)) (L (e 1)) (L w) = 0 := by
  obtain ⟨a,b,h⟩ := hu.all_dual hd hg.variation w
  obtain ⟨a₀,_,a₁,a₂⟩ := along_sheet (d:=d) hg.variation hf
    (u:=e 0) (v:=w) (a:=a) (h.mono fun _ t => t.1)
  obtain ⟨b₀,b₁,_,_⟩ := along_sheet (d:=d) hg.variation hf
    (u:=e 1) (v:=w) (a:=b) (h.mono fun _ t => t.2)
  have h0 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 0) (r:=1) (hu.mono fun _ t => t.1)
  have h1 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 1) (r:=0) (hu.mono fun _ t => t.2.1)
  have h2 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 1) (b:=e 1) (r:=1) (hu.mono fun _ t => t.2.2)
  have h3 : D₂ g d F 0 (e 1) (e 0) (e 0) w = 0 := by
    unfold D₂ D₁
    rw [coeff_swap hg.variation F (e 1) (e 0)]
    exact (h1 _ _).2
  dsimp only [PacketChart.R4]
  rw [gauss_four hg hf,gauss_four hg hf,h3,a₁,b₀,(h0 _ _).2,(h2 _ _).2,a₂,b₁,(h1 _ _).2]
  simp [pair,hp.ii,hp.ij,hp.ji,hp.jj]

end Twisted.Atlas.Leaf

/-! The full affine pencil of actual tensors realizes the computed
    curvature packet in every regular chart for all sufficiently small s. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology Schedule Spin

def raw (g : Atlas.Tensor) (c : Chart) (x u v : X) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Atlas.curvature g (inverseField g) c x i j k l * u i * v j * u k * v l

theorem raw_eq {g : Atlas.Tensor} (hg : IsMetric g (inverseField g)) (c : Chart) (x u v : X) :
    R4 g (inverseField g) c x u v u v = raw g c x u v := by
  rw [R4,curvLin_sum hg,curvQuad_sum hg]
  simp only [raw,← Finset.sum_add_distrib, ← add_mul, Atlas.curvature, add_sub_assoc]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
local notation "Cyl" => (e.chart n)
local notation "φ" => (fixedMap (e.A n) c)
local notation "m₀" => (metricField Y he hr n)
local notation "m₁" => (firstField e n)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "D" => (fderiv ℝ (chartChange (Cylinder.chart (e.chart n) t q) c) (Cylinder.point (e.chart n) t q))

include hp ht in
theorem patch_at : Patch (e.A n) c t q :=
  ((Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1
    (e.diffeo n).2).fixedMap_rep (q:=q) ht (samePoint_iff_change.mp hp).1).2

include hp ht in
theorem fixed_point : φ (t,q.val) = x :=
  ((Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1
    (e.diffeo n).2).fixedMap_rep (q:=q) ht (samePoint_iff_change.mp hp).1).1.trans
      (samePoint_iff_change.mp hp).2

include hp ht in
theorem assemble_eq (v : PointVec) : assemble φ (t,q.val) v = D (axisSum e n t q v) := by
  simp only [assemble,axisSum,map_sum,map_smul,transition (e.diffeo n).1 ht
    (patch_at e n ht q hp)]
  rfl

include hp ht in
theorem assemble_span : Function.Surjective (assemble φ (t,q.val)) := by
  intro v
  obtain ⟨w,rfl⟩ := (chartChange_derivative_bijective (samePoint_iff_change.mp hp).1).2 v
  obtain ⟨u,hu⟩ := (axis_bijective e n ht q).2 w
  exact ⟨u,(assemble_eq e n ht q hp u).trans (congrArg (fun y => D y) hu)⟩

theorem pencil_read (s : ℝ) :
    InFrame Cyl (axisVector e n) (Atlas.family g₀ g₁ 0 s) (pencil m₀ m₁ s) := by
  intro t ht q i j
  have hz (c : Chart) (p u v : X) : eval 0 c p u v = 0 := by simp [eval]
  rw [Atlas.eval_family,background_read e he hr n t ht q,first_read e n t ht q,hz,
    pencil,map_add,map_mul,scalar_at,mul_zero,add_zero]

theorem link_near (c : Chart) : ∀ᶠ s in 𝓝 (0:ℝ),
    Link (e.A n) c (Atlas.family g₀ g₁ 0 s) (pencil m₀ m₁ s) := by
  filter_upwards [Atlas.Leaf.nearby (e.background_metric n (he n) (hr n))
    (e.variation n)] with s hs
  exact link (e.diffeo n).1 hs (pencil_read e he hr n s)

theorem det_near : ∀ᶠ s in 𝓝 (0:ℝ), (atMat ht q (pencil m₀ m₁ s)).det ≠ 0 := by
  have h : Continuous (fun s => (atMat ht q (pencil m₀ m₁ s)).det) := by
    simp only [Matrix.det_apply',atMat,Matrix.of_apply,pencil,map_add,map_mul,scalar_at]
    fun_prop
  apply h.continuousAt.eventually_ne
  have heq : pencil m₀ m₁ 0 = m₀ := by funext i j; simp [pencil]
  rw [heq]
  exact packet_invertible e he hr n ht q

include hp in
theorem pencil_square (v w : PointVec) :
    (fun s : ℝ => wedgeSquare v w (curv (read ht q m₀ + s • read ht q m₁))) =ᶠ[𝓝 0]
      (fun s => raw (Atlas.family g₀ g₁ 0 s) c x (D (axisSum e n t q v))
        (D (axisSum e n t q w))) := by
  filter_upwards [link_near e he hr n c,det_near e he hr n ht q] with s hl hd
  rw [← read_pencil,hl.square ht (patch_at e n ht q hp) (assemble_span e n ht q hp) hd,
    fixed_point e n ht q hp,assemble_eq e n ht q hp,assemble_eq e n ht q hp,raw_eq hl.metric]

end Twisted.PacketChart

set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
variable {g h : Tensor} {d : Chart} {p : X} {F : X → X}

theorem second_metric (hg : IsMetric g h) (c : Chart) (p a b w z : X) :
    secondD g c p a b w z = secondD g c p b a w z := by
  have H : DifferentiableAt ℝ (fderiv ℝ (coordinateForm g c)) p :=
    ((contDiff_infty.mp (hg.coordinateForm_smooth c) 2).fderiv_right
      (m:=1) (by norm_num)).differentiable le_rfl p
  have hdir (a b : X) : fderiv ℝ (fun y => firstD g c y a b w) p z =
      secondD g c p a b w z := by
    unfold firstD
    rw [(((H.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).clm_apply
      (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)).fderiv]
    simp [secondD]
  rw [← hdir,← hdir,show (fun y => firstD g c y a b w) = (fun y => firstD g c y b a w)
    from funext fun _ => firstD_swap hg _ _ _ _ _]

theorem curvature_symm (hg : IsMetric g h) (c : Chart) (x i j k l : X) :
    PacketChart.R4 g h c x i j k l = PacketChart.R4 g h c x k l i j := by
  have hm (a b : X) : mixedGamma g c x a b = mixedGamma g c x b a := by
    funext w
    simp only [mixedGamma,firstD_swap hg]
    poly_close
  have hg' (a b r s : X) : gammaPair g h c x a b r s = gammaPair g h c x b a r s := by
    rw [gammaPair,gammaPair,hm a b]
  have hg'' (a b r s : X) : gammaPair g h c x a b r s = gammaPair g h c x a b s r := by
    rw [gammaPair_flip hg,hg' r s,gammaPair_flip hg]
  simp only [PacketChart.R4,curvLin,curvQuad,second_metric hg,PacketChart.second_swap hg,
    hg',hg'',gammaPair_flip hg]
  poly_close

end Twisted.Atlas.Leaf

namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
section
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
open Atlas PacketChart Hopf.AngularCharts
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "A₀" => (six e he hr n (t,q.val) 0)

def vector (e : Y.Active) (ε r : ℕ → ℝ) (n : ℕ) (t : ℝ) (q : Label) (i : I4) :=
  axisSum e n t q (liftAxis Y ε r n (Atlas.e i) (t,q.val))

include ht in
theorem entries (i j : Weighted.Six) :
    A₀ i j = R4 g₀ (inverseField g₀) c₀ x₀
      (vector e ε r n t q (lead i)) (vector e ε r n t q (tail i))
      (vector e ε r n t q (lead j)) (vector e ε r n t q (tail j)) := by
  have hp : SamePoint c₀ x₀ c₀ x₀ := .refl _ _
  have hg := e.background_metric n (he n) (hr n)
  have hl : Link (e.A n) c₀ g₀ (metricField Y he hr n) :=
    link (e.diffeo n).1 hg (background_read e he hr n)
  have hm := hl.plane_pair ht (patch_at e n ht q hp) (assemble_span e n ht q hp)
    (packet_invertible e he hr n ht q)
  rw [six,mixedPair,deformation_read e he hr n ht q,zero_smul,add_zero,hm,
    fixed_point e n ht q hp]
  simp only [assemble_eq e n ht q hp,chartChange_refl,fderiv_id,ContinuousLinearMap.id_apply]
  rfl

include ht he hr ho in
theorem vector_axes : vector e ε r n t q 0 = (e.chart n).T t q ∧
    vector e ε r n t q 3 = (e.chart n).X t q := by
  have hh := Metric10.regBasis_axes (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (e.diffeo n).1 (e.diffeo n).2
    (ε n) (r n) ht q
  let L := Metric10.regBasis ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (ε n) (r n) (e.A n) c₀ x₀
  have h (i : I4) : L (vector e ε r n t q i) = Atlas.e i := by
    have h₁ := liftAxis_eq e he hr n ht q ho (Atlas.e i)
    rw [coLinear_chart e n ht q] at h₁
    exact h₁
  have hi : Function.Injective L := by
    intro x y hxy
    obtain ⟨u,rfl⟩ := (axis_bijective e n ht q).2 x
    obtain ⟨v,rfl⟩ := (axis_bijective e n ht q).2 y
    have heq : coLinear (chosenAxes Y ε r t (n,q)) u = coLinear (chosenAxes Y ε r t (n,q)) v := by
      rw [coLinear_chart e n ht q,coLinear_chart e n ht q]
      exact hxy
    rw [(chosen_bijective e he hr n ht q ho).1 heq]
  exact ⟨hi ((h 0).trans hh.1.symm),hi ((h 3).trans hh.2.symm)⟩
end

section
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
open Atlas PacketChart Hopf.AngularCharts
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "A₀" => (six e he hr n (t,q.val) 0)

open Leaf LeafChart

include he hr ht in
theorem tangent_curvature (w : X) :
    let R := R4 g₀ (inverseField g₀) c₀ x₀
    let T := (e.chart n).T t q
    let V := (e.chart n).X t q
    R T V T w = 0 ∧ R T V V w = 0 := by
  let ha := sq_pos_of_pos Y.hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  let p := Glide.amplitude n
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hv := LeafChart.chosen_valid (p:=p) ha hf hi ht q
  have hu := hv.units ha hf hi G (ε n) (r n)
  have hd := hv.dual ha hf hi G (ε n) (r n)
  have H := hv.data ha hf hi
  have hg := e.background_metric n (he n) (hr n)
  have hF := hv.full ha hf hi
  have hp := hu.parallel hg H.smooth hF hd
  obtain ⟨z,hz⟩ := hF w
  have hh := hu.codazzi hg H.smooth hd hp z
  let Cy := Glide.cylinder ha p hf hi
  let f := mapAt (e.A n) (Cy.chart t q) (u^2) p t q
  have h₀ : f 0 = Cy.point t q := by
    have h := (Glide.angular ha p hf hi).fixedMap_rep (q:=q) ht (overlap_refl _ _)
    simpa only [f,mapAt,Function.comp_apply,coord_zero,Cy,chartChange_refl,id_eq] using h.1
  have h₁ : transD f 0 (Atlas.e 0) = Cy.T t q ∧ transD f 0 (Atlas.e 1) = Cy.X t q := by
    simpa only [label_zero,Pi.zero_apply,add_zero,chartChange_refl,fderiv_id,
      ContinuousLinearMap.id_apply] using hv.tangent ha hf hi
  have h₂ : transD f 0 z = w := hz
  unfold f Cy at h₀ h₁ h₂
  dsimp only at hh
  rw [h₀,h₁.1,h₁.2,h₂] at hh
  exact hh
end

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
open Atlas PacketChart Hopf.AngularCharts
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "A₀" => (six e he hr n (t,q.val) 0)

include ho ht in
theorem kills : Kills A₀ := by
  have hsym (i j : Weighted.Six) : A₀ i j = A₀ j i := by
    rw [entries e he hr n ht q,entries e he hr n ht q]
    exact Leaf.curvature_symm (e.background_metric n (he n) (hr n)) _ _ _ _ _ _
  obtain ⟨ha,hb⟩ := vector_axes e he hr n ht q ho
  have hz (i : Weighted.Six) (hi : i ≠ 3) : A₀ 5 i = 0 := by
    rw [entries e he hr n ht q,show lead 5 = 0 from rfl,show tail 5 = 3 from rfl,ha,hb]
    have he' : lead i = 0 ∨ lead i = 3 ∨ tail i = 3 := by
      fin_cases i <;> first | decide | exact absurd rfl hi
    rcases he' with h | h | h
    · rw [h,ha]
      exact (tangent_curvature e he hr n ht q _).1
    · rw [h,hb]
      exact (tangent_curvature e he hr n ht q _).2
    · rw [h,hb,swap₂,(tangent_curvature e he hr n ht q _).2,neg_zero]
  refine ⟨hz 5 (by decide),fun i hi => ?_⟩
  have h : i.castSucc ≠ 3 := by
    intro hh
    exact hi (Fin.ext (congrArg (@Fin.val 6) hh))
  rw [hsym i.castSucc,hz _ h,zero_add]

theorem kills_eventual :
    ∀ᶠ j in atTop, ∀ s, regular s → ∀ z : Label,
      Kills (six e he hr j (s,z.val) 0) := by
  filter_upwards [oriented_eventual Y] with j hj s hs z
  exact kills e he hr j hs z (hj _ _)
end Twisted.Actual

/-! Exact background and first-variation coframe identities of the
    chosen adjusted probe in every representative chart. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo.Koszul Pass Filter Topology Schedule Spin Weighted
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "D" => (fderiv ℝ (chartChange (Cylinder.chart (e.chart n) t q) c)
    (Cylinder.point (e.chart n) t q))
local notation "L₀" => (coLinear (chosenAxes Y ε r t (n,q)))
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "m₀" => (read ht q (metricField Y he hr n))
local notation "m₁" => (read ht q (firstField e n))

include hp ht in
theorem coframe_vector (ε r : ℕ → ℝ) (v : X) :
    ∃ a : PointVec, D (axisSum e n t q a) = v ∧
      coLinear (chosenAxes Y ε r t (n,q)) a = e.basis n (ε n) (r n) c x v := by
  obtain ⟨ho,rfl⟩ := samePoint_iff_change.mp hp
  obtain ⟨a,ha⟩ := (chartChange_derivative_bijective ho).2 v
  obtain ⟨b,hb⟩ := (axis_bijective e n ht q).2 a
  subst a v
  refine ⟨b,rfl,?_⟩
  have h := Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw : Atlas.w ((e.chart n).point t q) ≠ 0 := h.nonzero (q:=q) ht (.refl _ _)
  have hw' := (regular_iff ho.samePoint).mp hw
  rw [coLinear_chart e n ht q,Adaptive.Active.basis,Metric10.axes,if_neg hw',
    Metric10.regBasis_change _ (e.diffeo n).2 _ _ hw ho]
  rfl

include hp ht he hr in
theorem actual_metric (ho : OrientedAt Y n t q) (v w : X) :
    PureTrace.dot (C v) (C w) = eval g₀ c x v w := by
  obtain ⟨a,rfl,ha⟩ := coframe_vector e n ht q hp ε r v
  obtain ⟨b,rfl,hb⟩ := coframe_vector e n ht q hp ε r w
  rw [← ha,← hb,← packet_metric Y he hr n ht q ho,packet_atlas e he hr n ht q]
  obtain ⟨h,rfl⟩ := samePoint_iff_change.mp hp
  exact (e.background_metric n (he n) (hr n)).transition.on_overlap h _ _

include hp in
theorem actual_packet (v w : X) : ∃ a b : PointVec, L₀ a = C v ∧ L₀ b = C w ∧
    (fun s : ℝ => wedgeSquare a b (curv (m₀ + s • m₁))) =ᶠ[𝓝 0]
      (fun s => raw (Atlas.family g₀ g₁ 0 s) c x v w) := by
  obtain ⟨a,rfl,ha⟩ := coframe_vector e n ht q hp ε r v
  obtain ⟨b,rfl,hb⟩ := coframe_vector e n ht q hp ε r w
  exact ⟨a,b,ha,hb,pencil_square e he hr n ht q hp a b⟩

include hp ht in
theorem actual_back (ho : OrientedAt Y n t q)
    (hK : Actual.Kills (Actual.six e he hr n (t,q.val) 0))
    (v w : X) (h : (x,v,w) ∈ unitFrames g₀ c) :
    let a := Weighted.transverse (wedge (C v) (C w))
    frameSection g₀ g₁ 0 c (x,v,w) 0 = (Actual.probe e he hr n (t,q.val)).B a a := by
  obtain ⟨a,b,ha,hb,hg⟩ := actual_packet e he hr n ht q hp v w
  have h₁ := hg.eq_of_nhds
  rw [Actual.raw_matrix e he hr n ht q ho a b 0,ha,hb,Actual.adjusted_wedge hK,
    Atlas.family_at_zero] at h₁
  have hm : areaSquared g₀ c x v w = 1 := gram_unitFrame _ _ _ h
  simp only [frameSection,Atlas.family_at_zero,sectionalAt,hm,div_one]
  exact h₁.symm

include hp ht in
theorem actual_first (ho : OrientedAt Y n t q) (v w : X)
    (h : (x,v,w) ∈ unitFrames g₀ c) :
    deriv (N g₀ g₁ (Atlas.unitFrame g₀ c (x,v,w) h)) 0 =
      form (Actual.probe e he hr n (t,q.val)).H (wedge (C v) (C w)) := by
  obtain ⟨a,b,ha,hb,hg⟩ := actual_packet e he hr n ht q hp v w
  rw [← ha,← hb,← Actual.first_six e he hr n ht q ho]
  exact hg.deriv_eq.symm

end Twisted.PacketChart

/-! A flat and stationary unit plane has the same second Taylor
coefficient for the numerator and for sectional curvature. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo.Koszul Pass Filter Topology Schedule Spin Weighted

theorem flat_raw_jet {g h : Atlas.Tensor} (hg : IsMetric g (inverseField g)) (hh : Variation h)
    (c : Chart) (x u v : X) (hu : areaSquared g c x u v = 1)
    (hi : ∃ i j : I4, u i * v j ≠ u j * v i)
    (h₀ : frameSection g h 0 c (x,u,v) 0 = 0)
    (h₁ : deriv (frameSection g h 0 c (x,u,v)) 0 = 0) :
    deriv (deriv (fun s => raw (Atlas.family g h 0 s) c x u v)) 0 / 2 =
      quadraticAt g h 0 c (x,u,v) := by
  let J := fun s => areaSquared (Atlas.family g h 0 s) c x u v
  let K := frameSection g h 0 c (x,u,v)
  have hJ : ContDiffAt ℝ 2 J 0 := by
    simp only [J,areaSquared,eval_family]
    fun_prop
  have hm : IsMetric (Atlas.family g h 0 0) (inverseField g) := by
    rw [Atlas.family_at_zero]; exact hg
  have hK : ContDiffAt ℝ 2 K 0 :=
    sectionalAt_contDiffAt hg.variation hh zero_variation contDiffAt_id
      contDiffAt_const contDiffAt_const contDiffAt_const c hm hi
  have h0 : J 0 = 1 := by simp only [J, Atlas.family_at_zero,hu]
  have he : (fun s => raw (Atlas.family g h 0 s) c x u v) =ᶠ[𝓝 0] fun s => K s * J s := by
    filter_upwards [hJ.continuousAt.eventually_ne (h0.trans_ne one_ne_zero)] with s hs
    exact (div_mul_cancel₀ _ hs).symm
  have ht := (second_limit hK h₀ h₁).mul
    (hJ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  rw [h0,mul_one] at ht
  refine second_eq ((hK.mul hJ).congr_of_eventuallyEq he) (ht.congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs]
  poly_close

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "T₀" => (Cylinder.T (e.chart n) t q)
local notation "X₀" => (Cylinder.X (e.chart n) t q)
local notation "m₀" => (read ht q (metricField Y he hr n))
local notation "m₁" => (read ht q (firstField e n))

include ht in
theorem basis_axes (ε r : ℕ → ℝ) :
    e.basis n (ε n) (r n) c₀ x₀ T₀ = ![1,0,0,0] ∧
    e.basis n (ε n) (r n) c₀ x₀ X₀ = ![0,0,0,1] := by
  have ha := sq_pos_of_pos Y.hu
  have h := Glide.angular ha (Glide.amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw : Atlas.w x₀ ≠ 0 := h.nonzero (q:=q) ht (.refl _ _)
  simp only [Adaptive.Active.basis,Metric10.axes,if_neg hw]
  obtain ⟨h₁,h₂⟩ := Metric10.regBasis_axes ha ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (e.diffeo n).1 (e.diffeo n).2 (ε n) (r n) ht q
  exact ⟨h₁.trans (by funext i;fin_cases i <;> rfl),
    h₂.trans (by funext i;fin_cases i <;> rfl)⟩

include ht he hr in
theorem fixed_raw :
    deriv (deriv (fun s => raw (Atlas.family g₀ g₁ 0 s) c₀ x₀ T₀ X₀)) 0 / 2 =
      quadraticAt g₀ g₁ 0 c₀ (x₀,T₀,X₀) := by
  have ha := sq_pos_of_pos Y.hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hg := e.background_metric n (he n) (hr n)
  have H := LeafChart.leaves ha hf hi G (ε n) (r n) ht q hg
  have hu : areaSquared g₀ c₀ x₀ T₀ X₀ = 1 := by
    change areaSquared (Metric10.metric G (e.A n) (ε n) (r n))
      (Cylinder.chart (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.point (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.T (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.X (Glide.cylinder ha (Glide.amplitude n) hf hi) t q) = _
    rw [areaSquared,Metric10.T_dual ha G hf hi _ _ ht,Metric10.X_dual ha G hf hi _ _ ht,
      Metric10.T_dual ha G hf hi _ _ ht,Glide.readT ha _ hf hi ht,Glide.readX ha _ hf hi ht]
    simp [Glide.alpha_field ha]
  refine flat_raw_jet hg (e.variation n) _ _ _ _ hu ((e.chart n).independent t q ht) ?_
    (((H.2.2 g₁ (e.variation n)).deriv).trans (e.kernel n _ _ ht))
  have hz := H.2.1
  simp only [frameSection,Atlas.family_at_zero] at hz ⊢
  exact hz

include ht in
theorem actual_fixed (ho : OrientedAt Y n t q) :
    (Actual.probe e he hr n (t,q.val)).fixed =
      quadraticAt g₀ g₁ 0 c₀ (x₀,T₀,X₀) := by
  obtain ⟨a,b,h₁,h₂,hg⟩ := actual_packet e he hr n ht q (SamePoint.refl _ _) T₀ X₀
  obtain ⟨hu,hv⟩ := basis_axes e n ht q ε r
  rw [hu] at h₁
  rw [hv] at h₂
  rw [← Actual.fixed_six e he hr n ht q ho a b h₁ h₂, hg.deriv.deriv_eq]
  exact fixed_raw e he hr n ht q

end Twisted.PacketChart

/-! The regular coframe identities and the equality of the fixed
coefficient come from the chart calculation. The remaining estimates
concern only the cores and bounds on the explicit probes. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Actual Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
local notation "P" => (Actual.probe e he hr)
local notation "D" => (datum e (e.tensors ε r (Actual.probe e he hr)))

def actual_raw (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
    (hK : Kills (Actual.six e he hr n (t,q.val) 0))
    {c : Chart} {x : X} (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x) :
    Raw (D n) c x (P n (t,q.val)) where
  L := e.basis n (ε n) (r n) c x
  metric := PacketChart.actual_metric e he hr n ht q hp ho
  back := PacketChart.actual_back e he hr n ht q hp ho hK
  first := PacketChart.actual_first e he hr n ht q hp ho

theorem actual_fixed_eq (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (ho : OrientedAt Y n t q) :
    (P n (t,q.val)).fixed = fixed (D n) t q :=
  PacketChart.actual_fixed e he hr n ht q ho

structure Estimates (n : ℕ) : Prop where
  core : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p = 0 →
    Nonempty (Coframe (D n).g (D n).h₁ κ C c p)
  kills : ∀ t, regular t → ∀ q : Label, Kills (Actual.six e he hr n (t,q.val) 0)
  bound : ∀ t, regular t → ∀ q : Label, |(P n (t,q.val)).fixed| ≤ R
  patches : ∀ t, regular t → ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
    Nonempty (Weights κ C η (Probe.side i (P n (s,q.val))))

theorem estimates_tests {n : ℕ} (ho : Oriented Y n) (h : e.Estimates he hr n) :
    e.Tests he hr n := by
  refine ⟨⟨h.core,?_,?_,h.bound,?_,h.patches⟩,h.kills⟩
  · intro t ht q c p hp _
    exact ⟨e.actual_raw he hr n ht q (ho t q) (h.kills t ht q) hp⟩
  · exact fun t ht q => e.actual_fixed_eq he hr n ht q (ho t q)
  · exact fun _ _ _ v w => adjusted_symm _ v w

theorem estimated (hρ : EndMargin Geo.base ρ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hk : 0 < κ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, e.Estimates he hr n) : Atlas.StandardTarget :=
  e.tested he hr hρ hr₀ hk hc ((h.and (oriented_eventual Y)).mono
    (fun _ h => e.estimates_tests he hr h.2 h.1))

end Twisted.Schedule.Spin.Adaptive.Active

set_option synthInstance.maxSize 2048
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
variable {ε r t x D κ C a R u ρ B : ℝ}

theorem raise_rows {x w : ℝ} {H : Six → Six → ℝ} (h : Rows C x w H)
    (hx : 0 ≤ x) (hw : 0 ≤ w) {C' : ℝ} (hc : C ≤ C') : Rows C' x w H :=
  ⟨fun i j => (h.all i j).trans hc,
    fun i j hi hj => (h.mixed i j hi hj).trans (by gcongr),
    fun i j hi hj => (h.radial i j hi hj).trans (by gcongr),h.flat⟩

theorem Middle.mono {p : Probe} (h : Middle κ C R p)
    {κ' C' R' : ℝ} (hk : κ' ≤ κ) (hc : C ≤ C') (hR : R ≤ R') : Middle κ' C' R' p :=
  ⟨fun v => (mul_le_mul_of_nonneg_right hk (show 0 ≤ mass 1 1 v by unfold mass; positivity)).trans
    (h.1 v),raise_rows h.2.1 zero_le_one zero_le_one hc,h.2.2.trans hR⟩

def width (he : Valid ε) (_ : ℕ) : 0 < ε := he.1

def sample {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (he : Valid ε) (e : Y.Active) :=
  Actual.probe e (ε:=fun _ => ε) (width he) tol_pos

def MidControl (u ρ κ C R a : ℝ) (he : Valid ε) : Prop :=
  ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ t, regular t → a/2 ≤ t → a/2 ≤ Real.pi - t → ∀ q : Label,
      Middle κ C R (sample he e n (t,q.val))

end Twisted.TiltBound

set_option synthInstance.maxSize 2048
namespace Twisted.TiltBound
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open ScaledBlocks (W Cutoff Mat perturbation mass)
open Twisted.Profile (dot)
variable {ε r t x D κ C a R u ρ B : ℝ}

/-- The constants outside a shrinking neighborhood of the poles
are allowed to depend on the neighborhood. -/
def OnBands (u ρ : ℝ) (he : Valid ε) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ κ C R, 0 < κ ∧ MidControl u ρ κ C R a he

end Twisted.TiltBound

/-! Normalized inward operator. The unnormalized brackets are [A,V] = k U,
[A,U] = -k V, [V,U] = H A + m V. All angular factors are continuous
even along sequences on which the cutoff weight tends to zero. -/
namespace Twisted.Inward
open ScaledBlocks ScaledBlocks.Profile Filter Topology
open Twisted.Profile (dot)
variable {x w χ d e : ℝ}

abbrev Angular := Fin 7 → ℝ
def origin : Angular := ![2,0,0,2,0,0,0]

def grid (r s t a b c g h j l v : ℝ) : Mat :=
  !![r,s,0,0,0;
     s,t,a,b,c;
     0,a,g,h,j;
     0,b,h,l,0;
     0,c,j,0,v]

def mat (z : K) (p : P) (o : Angular) : Mat :=
  let t := p 0
  let U := p 1
  let L := p 2
  let J := p 6
  let w := z 0
  let α := z 1 * p 3
  let η := ((4*z 1+z 2)*p 3 + z 1*p 4) * p 7 / 2
  let γ := ((12*z 1+7*z 2+z 3)*p 3 + (7*z 1+2*z 2)*p 4 + z 1*p 5) * p 7 / 2
  let b := 1 - t^2*w*α
  let H := o 0
  let k := o 3
  grid (p 8)
    (J*(3*U*L*H/2 + t^2*w*U*η*H + (-t*w*η + t*w*α*L/2)*k))
    (J^2*(-3*t*U^2*H^2+2*t^2*U*w*α*H*k+8*U*b*H+t^3*(w*α)^2*k^2)/4)
    (J*(U*o 2 + t*w*α*k*o 6)/2)
    (J*Real.sqrt (p 7)*(-U*o 1+t*w*α*o 5)/2)
    (-t*Real.sqrt w*η*o 6)
    (J^2*(U^2*H^2-2*t*U*w*α*H*k+w*α*(3*b+1)*k^2)/4)
    (-J^2*Real.sqrt b*α*w*o 4/2)
    (J*Real.sqrt w*((t*U*H-(3*b+1)*k)*η/2+L*α*k))
    (J^2*(U^2*H^2+2*t*U*w*α*H*k-w*α*(b+3)*k^2)/4+L*w*η)
    (γ+t^2*w*η^2)

theorem at_origin (z : K) :
    mat z base origin =
    grid (37/16) 3 4 0 0 0 (a (z 0*z 1)) 0 (Real.sqrt (z 0)*b (z 1) (z 2))
      (a₃ (z 0*z 1) (z 0*z 2)) (r (z 1) (z 2) (z 3)) := by
  simp [mat,base,origin,a,b,a₃,r]
  congr 1 <;> poly_close

theorem grid_apply (r s t a b c g h j l v : ℝ) (ξ : Vec) :
    perturbation (grid r s t a b c g h j l v) ξ =
      r * ξ 0 ^ 2 + 2*s*ξ 0*ξ 1 + t * ξ 1 ^ 2 +
      2*a*ξ 1*ξ 2 + 2*b*ξ 1*ξ 3 + 2*c*ξ 1*ξ 4 +
      g * ξ 2 ^ 2 + 2*h*ξ 2*ξ 3 + 2*j*ξ 2*ξ 4 + l*ξ 3^2 + v*ξ 4^2 := by
  simp [grid,perturbation,Fin.sum_univ_succ]
  poly_close

theorem at_round (hw : 0 < W χ d e) (x : ℝ) (ξ : Vec) :
    perturbation (mat (params χ d e) base origin) (scale x (W χ d e) ξ) =
      (TiltBound.reference x χ d e).value ξ := by
  rw [at_origin,grid_apply]
  simp [params,scale,TiltBound.reference,Blocks.value,form,a,b,a₃,r]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hw.le]
  poly_close

end Twisted.Inward

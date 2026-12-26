import FamRightRaw

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! Reduction for the actual nonround metric and the two chosen
variations. Only eventual coframe calculations enter. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)
local notation "D" => (datum e (e.tensors ε r P))

theorem cover_limit (hr₀ : Tendsto r atTop (𝓝 0)) (hk : 0 < κ) (hc : 0 ≤ C)
    (hm : e.ReadsChosen he hr P)
    (h : ∀ᶠ n in atTop, Probe.Regular (P n) ∧ Cover (D n) κ C R (P n)) :
    RoundLimit atTop D Geo.base (R + ceilingLoss κ C) := by
  apply Glide.moving (sq_pos_of_pos Y.hu) (fun _ => rfl) (fun _ => rfl)
  · exact h.mono fun n hn => hn.2.radial hn.1 hk hc
  intro t ht q
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let Z := fun n => P (max N n)
  have hp : P =ᶠ[atTop] Z := (eventually_ge_atTop N).mono fun n hn => by
    simp only [Z,max_eq_right hn]
  have hf (n : ℕ) := (hN (max N n) (le_max_left _ _))
  have hs (n : ℕ) : Probe.Regular (Z n) := (hf n).1
  have hz (n : ℕ) (z : Probe.Domain) (hz : z ∈ regularLabels) :
      ∀ v w, (Z n z).B v w = (Z n z).B w v :=
    (hf n).2.symm z.1 hz.1 ⟨z.2,hz.2⟩
  have hm' := (e.matches_of_reads he hr P hr₀ hm).congr hp
  obtain ⟨f,hf',hl⟩ := e.moving_samples he hr Z hr₀ hm' hz hs t ht q
  have hh := Graph.compare (a:=fun _ => 1) (fun _ => zero_lt_one) tol_pos tol_limit ht q hl
  refine hh.congr' ?_
  have ht' : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
  filter_upwards [ht'.eventually hp] with z heq
  rw [hf',← show P z.1 = Z z.1 from heq]
  rfl

theorem standard_cover (hρ : EndMargin Geo.base ρ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hk : 0 < κ) (hc : 0 ≤ C) (hm : e.ReadsChosen he hr P)
    (h : ∀ᶠ n in atTop, Probe.Regular (P n) ∧ Cover (D n) κ C R (P n)) :
    Atlas.StandardTarget := by
  have hL := e.cover_limit he hr P hr₀ hk hc hm h
  have hf : FamilyAt Geo.base ρ := by
    apply Schedule.family (u:=poleChoice Y) hL
    apply (even_frequently.and_eventually h).mono
    rintro n ⟨hn,hp,hc'⟩
    exact ⟨⟨e.geometry_from_cover P he hr n hk hc hc' hp⟩,
      certified_poles (e:=e) (T:=e.tensors ε r P) rfl hn,le_rfl⟩
  obtain ⟨_,_,hl,hf⟩ := hf
  obtain ⟨n,⟨p⟩,h₁,h₂⟩ := (hf.and_eventually (hl.radial.and (hl.transfer hρ))).exists
  obtain ⟨_,hk'⟩ := p.estimate_from_bounds Geo.base_matched h₁ h₂
  exact standard_of_quadratic hk'

end Twisted.Schedule.Spin.Adaptive.Active

/-! Remove the complementary entry by the Plücker relation. The
six-by-six array need not be symmetric, even in the intermediate steps. -/
namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
abbrev Mat6 := Six → Six → ℝ

def pair (R : Mat6) (x y : Vec) :=
  (∑ i : Fin 5, ∑ j : Fin 5, R i.castSucc j.castSucc * x i * y j) -
  (R 5 3 + R 3 5) * (x 0*y 1 + x 4*y 2)

theorem pair_smul (R : Mat6) (x y : Vec) (s : ℝ) :
    pair R (s • x) y = s * pair R x y ∧ pair R x (s • y) = s * pair R x y := by
  have h (a b c : ℝ) : a*(s*b)*c = s*(a*b*c) := by poly_close
  have k (a b c : ℝ) : a*b*(s*c) = s*(a*b*c) := by poly_close
  simp only [pair,Pi.smul_apply,smul_eq_mul,h,k,← Finset.mul_sum]
  constructor <;> poly_close

private theorem pair_add (R : Mat6) (x y z : Vec) :
    pair R (x+y) z = pair R x z + pair R y z ∧
    pair R z (x+y) = pair R z x + pair R z y := by
  have aux (a b c d e f : ℝ) :
      a+b-(c+d+(e+f)) = (a-(c+e))+(b-(d+f)) := by
    rw [add_add_add_comm c d e f,add_sub_add_comm]
  unfold pair
  generalize (R 5 3 + R 3 5) = k
  simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  exact ⟨aux ..,aux ..⟩

def adjusted (R : Mat6) : Quadratic :=
  LinearMap.mk₂ ℝ (fun x y => (pair R x y + pair R y x)/2)
    (fun x y z => by
      dsimp only
      rw [(pair_add R x y z).1,(pair_add R x y z).2,add_add_add_comm,add_div])
    (fun r x y => by
      dsimp only
      rw [(pair_smul R x y r).1,(pair_smul R y x r).2,← mul_add,mul_div_assoc,smul_eq_mul])
    (fun x y z => by
      dsimp only
      rw [(pair_add R y z x).2,(pair_add R y z x).1,add_add_add_comm,add_div])
    (fun r x y => by
      dsimp only
      rw [(pair_smul R x y r).2,(pair_smul R y x r).1,← mul_add,mul_div_assoc,smul_eq_mul])

theorem adjusted_apply (R : Mat6) (x y : Vec) :
    adjusted R x y = (pair R x y + pair R y x)/2 := rfl

theorem adjusted_symm (R : Mat6) (x y : Vec) : adjusted R x y = adjusted R y x := by
  rw [adjusted_apply,adjusted_apply,add_comm]

def Kills (R : Mat6) : Prop :=
  R 5 5 = 0 ∧ ∀ i : Fin 5, i ≠ 3 → R 5 i.castSucc + R i.castSucc 5 = 0

theorem adjusted_wedge {R : Mat6} (h : Kills R) (u v : PureTrace.V) :
    form R (wedge u v) = adjusted R (transverse (wedge u v)) (transverse (wedge u v)) := by
  let z := wedge u v
  have hL : mixedRow R (transverse z) = (R 5 3 + R 3 5)/2 * z 3 := by
    rw [mixedRow_apply,Finset.sum_eq_single (3:Fin 5)]
    · rfl
    · intro i _ hi
      rw [h.2 _ hi,zero_div,zero_mul]
    · simp
  change form R z = adjusted R (transverse z) (transverse z)
  rw [split_identity,h.1,hL,adjusted_apply,pair]
  have hz : z 0*z 1 + z 4*z 2 + z 5*z 3 = 0 := plucker u v
  change _ = ((_ - _ * (z 0*z 1 + z 4*z 2)) + (_ - _ * (z 0*z 1 + z 4*z 2))) / 2
  linear_combination (R 5 3 + R 3 5)*hz

end Twisted.Actual

/-! The nonround positive definite packet. Pushing the four spin velocities
into the selected chart gives linear independence by the inverse chart map. -/
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology
section
def tangentSum (q : Label) (v : PointVec) : Params := ∑ i, v i • frameVelocity q i

theorem tangentSum_frame (q : Label) (v : PointVec) :
    Relabel.frame q (tangentSum q v) = ⟨v 0,v 1,v 2,v 3⟩ := by
  have h := Hopf.σ₀_unit q
  unfold Hopf.σ₀ at h
  simp [tangentSum,Fin.sum_univ_four,frameVelocity,Relabel.frame,Relabel.Frame.mk.injEq,
    Hopf.σ₃,Hopf.σ₁,Hopf.σ₂,Hopf.generator,End8.generatorI,Gauge9.generatorJ]
  refine ⟨?_,?_,?_⟩
  · linear_combination v 1 * h
  · linear_combination v 2 * h
  · linear_combination v 3 * h

theorem tangentSum_nonzero (q : Label) {v : PointVec} (hv : v ≠ 0) :
    tangentSum q v ≠ 0 := by
  intro h
  have he := tangentSum_frame q v
  rw [h] at he
  simp [Relabel.frame,Relabel.Frame.mk.injEq,Hopf.σ₃,Hopf.σ₁,Hopf.σ₂] at he
  apply hv
  funext i
  fin_cases i
  · exact he.1.symm
  · exact he.2.1.symm
  · exact he.2.2.1.symm
  · exact he.2.2.2.symm

theorem tangentSum_orthogonal (q : Label) (v : PointVec) :
    q.val ⬝ᵥ (tangentSum q v).2 = 0 := by
  simp [tangentSum,Fin.sum_univ_four,frameVelocity,dotProduct,Hopf.generator,End8.generatorI,Gauge9.generatorJ]
  poly_close

theorem coLinear_sum (q : Label) (C : Params →ₗ[ℝ] PureTrace.V) (u : PointVec) :
    coLinear (fun i => C (frameVelocity q i)) u = C (tangentSum q u) := by
  have he : (∑ i, u i • (Pi.single i 1 : PointVec)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← he]
  simp only [map_sum,map_smul,coLinear_unit,tangentSum]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

theorem packet_inner (x y : PointVec) :
    inner (read ht q (metricField Y he hr n)) x y =
      Metric10.forms ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n)
        (t,q.val) (tangentSum q x) (tangentSum q y) := by
  simp only [inner,read,metricField_eq,tangentSum,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  poly_close

theorem packet_metric (ho : 0 < Metric10.orient
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val)) (x y : PointVec) :
    inner (read ht q (metricField Y he hr n)) x y =
      PureTrace.dot (coLinear (chosenAxes Y ε r t (n,q)) x)
        (coLinear (chosenAxes Y ε r t (n,q)) y) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  let F := Metric10.forms G (ε n) (r n) (t,q.val)
  let L := Metric10.coform G (ε n) (r n) (t,q.val)
  have h (v : Params) := Metric10.coform_norm G (ε n) (r n)
    (sq_pos_of_pos Y.hu) ht q ho v
  have hu := h _ (tangentSum_orthogonal q x)
  have hv := h _ (tangentSum_orthogonal q y)
  have hw := h (tangentSum q x + tangentSum q y) (by
    rw [Prod.snd_add,dotProduct_add,tangentSum_orthogonal,tangentSum_orthogonal,add_zero])
  rw [packet_inner]
  change F (tangentSum q x) (tangentSum q y) =
    PureTrace.dot (coLinear (fun i => L (frameVelocity q i)) x)
      (coLinear (fun i => L (frameVelocity q i)) y)
  rw [coLinear_sum,coLinear_sum]
  change PureTrace.dot (L (tangentSum q x)) (L (tangentSum q x)) = F _ _ at hu
  change PureTrace.dot (L (tangentSum q y)) (L (tangentSum q y)) = F _ _ at hv
  have hs : F (tangentSum q y) (tangentSum q x) = F (tangentSum q x) (tangentSum q y) :=
    Metric10.forms_symm _ _ _ _ _ _
  change PureTrace.dot (L (tangentSum q x + tangentSum q y))
    (L (tangentSum q x + tangentSum q y)) = F (tangentSum q x + tangentSum q y)
      (tangentSum q x + tangentSum q y) at hw
  simp only [map_add,LinearMap.add_apply,hs,← hu,← hv] at hw
  unfold PureTrace.dot at hw ⊢
  simp only [Pi.add_apply] at hw
  linear_combination -hw / 2
end

/-! Positivity is pointwise for every active parameter. The coframe
identification is uniform in the regular time and label for large indices. -/
section
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

def axisSum (e : Y.Active) (n : ℕ) (t : ℝ) (q : Label) (v : PointVec) :=
  ∑ i, v i • axisVector e n t q i

include ht in
theorem pull_axisSum (v : PointVec) :
    Glide.pull (e.A n) t q (axisSum e n t q v) = tangentSum q v := by
  simp only [axisSum,map_sum,map_smul,axis_read ht q e n,tangentSum]

include ht in
theorem axisSum_nonzero {v : PointVec} (hv : v ≠ 0) : axisSum e n t q v ≠ 0 := by
  intro h
  apply tangentSum_nonzero q hv
  rw [← pull_axisSum e n ht q,h,map_zero]

theorem packet_atlas (x y : PointVec) :
    inner (read ht q (metricField Y he hr n)) x y =
      Atlas.eval (e.background n (ε n) (r n)) ((e.chart n).chart t q) ((e.chart n).point t q)
        (axisSum e n t q x) (axisSum e n t q y) := by
  rw [packet_inner]
  have h := Metric10.read (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (e.diffeo n).1 (e.diffeo n).2
    (ε n) (r n) ht q (axisSum e n t q x) (axisSum e n t q y)
  rw [pull_axisSum e n ht q,pull_axisSum e n ht q] at h
  exact h.symm

include e in
theorem packet_positive : (Matrix.of (read ht q (metricField Y he hr n)).1).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    simp only [read,Matrix.of_apply,metricField_eq]
    exact Metric10.forms_symm _ _ _ _ _ _
  · intro v hv
    rw [star_trivial]
    have hp := (e.background_metric n (he n) (hr n)).definite
      ((e.chart n).chart t q) ((e.chart n).point t q) _ (axisSum_nonzero e n ht q hv)
    rw [← packet_atlas e he hr n ht q] at hp
    convert hp using 1
    simp only [Matrix.mulVec,dotProduct,inner,Finset.mul_sum,Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    poly_close

include e in
theorem packet_invertible : (Matrix.of (read ht q (metricField Y he hr n)).1).det ≠ 0 :=
  (packet_positive e he hr n ht q).det_pos.ne'
end

/-! The component map is a basis change in the actual chart, including
the two regular collars. Its inverse gives the four graph columns. -/

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

def axisMap (e : Y.Active) (n : ℕ) (t : ℝ) (q : Label) : PointVec →ₗ[ℝ] Atlas.X where
  toFun := axisSum e n t q
  map_add' x y := by simp only [axisSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [axisSum,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,RingHom.id_apply]

include ht in
theorem axis_bijective : Function.Bijective (axisMap e n t q) := by
  have hi : Function.Injective (axisMap e n t q) := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hne
    apply axisSum_nonzero e n ht q hne
    change axisMap e n t q (x-y) = 0
    rw [map_sub,h,sub_self]
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

include ht in
theorem coLinear_chart (ε r : ℕ → ℝ) (x : PointVec) :
    coLinear (chosenAxes Y ε r t (n,q)) x =
      Metric10.regBasis ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n)
        (e.A n) ((e.chart n).chart t q) ((e.chart n).point t q) (axisSum e n t q x) := by
  have hc := Glide.angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hh : Hopf.AngularCharts.inverseMap (e.A n) ((e.chart n).chart t q)
      ((e.chart n).point t q) = (t,q.val) := hc.inverseMap_recover (q:=q) ht (.refl _ _)
  let L := Metric10.coform ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (ε n) (r n) (t,q.val)
  simp only [Metric10.regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,hh]
  change coLinear (fun i => L (frameVelocity q i)) x =
    L (Glide.pull (e.A n) t q (axisSum e n t q x))
  rw [coLinear_sum,pull_axisSum e n ht q]

include e ht he hr in
theorem chosen_bijective (ho : 0 < Metric10.orient
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val)) :
    Function.Bijective (coLinear (chosenAxes Y ε r t (n,q))) := by
  have hi : Function.Injective (coLinear (chosenAxes Y ε r t (n,q))) := by
    intro x y h
    apply sub_eq_zero.mp
    by_contra hne
    have hp := (e.background_metric n (he n) (hr n)).definite ((e.chart n).chart t q)
      ((e.chart n).point t q) _ (axisSum_nonzero e n ht q hne)
    rw [← packet_atlas e he hr n ht q,packet_metric Y he hr n ht q ho,map_sub,h,sub_self] at hp
    simp [PureTrace.dot] at hp
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩
end Twisted.Pass

/-! Smoothness of the regular coframe on the positive determinant locus. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
section
variable {a p ε b : ℝ} (ha : 0 < a) (G : Gluing a p) (hε : 0 < ε) (hb : 0 < b)

include ha hε hb in
theorem plane_B_smooth :
    ContDiff ℝ ∞ (fun z : Mix.Args => (plane G ε b z.1).B z.2.1 z.2.2) := by
  have hk := contDiff_infty.mpr (Mix.K_smooth ha p)
  have hf := forms_smooth ha G hε hb
  simp only [plane_B]
  exact (hf.sub (contDiff_snd.fst.fst.mul contDiff_snd.snd.fst)).sub
    ((hk.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
      (hk.comp (contDiff_fst.prodMk contDiff_snd.snd)))

include ha in
theorem plane_DE_smooth (ε b : ℝ) :
    ContDiff ℝ ∞ (fun z : Params × Params => (plane G ε b z.1).D z.2) ∧
      ContDiff ℝ ∞ (fun z : Params × Params => (plane G ε b z.1).E z.2) := by
  have ho : ContDiff ℝ ∞ (fun z : X × X => omega a p z.1 z.2) :=
    (contDiff_infty.mpr (smooth_omega ha)).comp
      (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  have hL := (contDiff_infty.mpr G.leftSmooth).fderiv_right (m:=∞) (by simp)
  have hR := (contDiff_infty.mpr G.rightSmooth).fderiv_right (m:=∞) (by simp)
  have hP := contDiff_infty.mpr G.mapSmooth
  have hD := hP.fderiv_right (m:=∞) (by simp)
  have h := ramp_smooth
  have hj : ContDiff ℝ ∞ (fun z : X × X => beta a p z.1 z.2) :=
    (contDiff_infty.mpr (smooth_beta ha)).comp
      (f:=fun z : X × X => (p,z.1,z.2)) (by fun_prop)
  simp only [plane_D,plane_E,tran,vertical,gamma,forward,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,vert,Mix.J_apply]
  constructor <;> fun_prop

include ha in
theorem plane_UV_smooth (ε b : ℝ) :
    ContDiff ℝ ∞ (fun z => (plane G ε b z).U) ∧
      ContDiff ℝ ∞ (fun z => (plane G ε b z).V) := by
  have hi : ContDiff ℝ ∞ (fun z => (plane G ε b z).I) := by
    change ContDiff ℝ ∞ (fun z : Params => ((0:ℝ),generatorI z.2))
    apply contDiff_const.prodMk
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [generatorI] <;> fun_prop
  have hj : ContDiff ℝ ∞ (fun z => (plane G ε b z).J) := by
    change ContDiff ℝ ∞ (fun z : Params => ((0:ℝ),Gauge9.generatorJ z.2))
    apply contDiff_const.prodMk
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [Gauge9.generatorJ] <;> fun_prop
  obtain ⟨hd,he⟩ := plane_DE_smooth ha G ε b
  simp only [Plane.U,Plane.V]
  exact ⟨((he.comp (contDiff_id.prodMk hj)).smul hi).sub ((he.comp (contDiff_id.prodMk hi)).smul hj),
    ((hd.comp (contDiff_id.prodMk hi)).smul hj).sub ((hd.comp (contDiff_id.prodMk hj)).smul hi)⟩

include ha hε hb in
theorem plane_Z_smooth {x : Params} (ht : regular x.1) (ho : 0 < orient G x) :
    ContDiffAt ℝ ∞ (fun z => (plane G ε b z).Z) x := by
  have hh := plane_B_smooth ha G hε hb
  obtain ⟨hu,hv⟩ := plane_UV_smooth ha G ε b
  have hd := (hh.comp (contDiff_id.prodMk (hu.prodMk hu))).contDiffAt (x:=x)
  have hn := (hh.comp (contDiff_id.prodMk (hu.prodMk hv))).contDiffAt (x:=x)
  have hp := (plane_good G ε b ht ho).U_pos
  simp only [Plane.Z,Plane.along]
  exact hv.contDiffAt.sub ((hn.div hd hp.ne').smul hu.contDiffAt)

include ha hε hb in
theorem coform_smooth {z : Params × Params} (ht : regular z.1.1) (ho : 0 < orient G z.1) :
    ContDiffAt ℝ ∞ (fun w : Params × Params => coform G ε b w.1 w.2) z := by
  have h := plane_good G ε b ht ho
  have hh := plane_B_smooth ha G hε hb
  have aux (f : Params → Params) (hf : ContDiffAt ℝ ∞ f z.1)
      (hp : 0 < (plane G ε b z.1).B (f z.1) (f z.1)) :
      ContDiffAt ℝ ∞ (fun w : Params × Params =>
        (Real.sqrt ((plane G ε b w.1).B (f w.1) (f w.1)))⁻¹ * (plane G ε b w.1).B (f w.1) w.2) z := by
    have hu := hf.comp z (contDiffAt_fst (n:=∞))
    have hd := hh.contDiffAt.comp z (contDiffAt_fst.prodMk (hu.prodMk hu))
    have hn := hh.contDiffAt.comp z (contDiffAt_fst.prodMk (hu.prodMk contDiffAt_snd))
    exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').mul hn
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiffAt_snd.fst
  · exact aux (fun z => (plane G ε b z).U) (plane_UV_smooth ha G ε b).1.contDiffAt h.U_pos
  · exact aux (fun z => (plane G ε b z).Z) (plane_Z_smooth ha G hε hb ht ho) h.Z_pos
  · exact (contDiff_infty.mpr (Mix.K_smooth ha p)).contDiffAt
end

/-! The actual axes in each chart and their normalization at the two
    endpoints, on the cylinder, and across regular chart transitions. -/

open PureTrace (V dot)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} (ha : 0 < a) (G : Gluing a p)
    (hf : SmoothForward A) (hi : SmoothInverse A)

theorem coform_T (ε b t : ℝ) (q : Label) :
    coform G ε b (t,q.val) (1,0) = Atlas.e 0 := by
  have h (u : Params) : (plane G ε b (t,q.val)).B u (1,0) = 0 := by
    rw [plane_B,forms_symm,forms_T]
    simp [alpha,radialZ]
  funext i
  fin_cases i <;> simp [coform,Plane.first,Plane.second,h,Mix.K_time,Atlas.e]

include ha in
theorem coform_X (ε b t : ℝ) (q : Label) :
    coform G ε b (t,q.val) (0,field a p q.val) = Atlas.e 3 := by
  have h (u : Params) : (plane G ε b (t,q.val)).B u (0,field a p q.val) = 0 := by
    rw [plane_B,forms_symm,forms_X ha,alpha_field ha]
    simp
  funext i
  fin_cases i <;> simp [coform,Plane.first,Plane.second,h,Mix.K_field ha,Atlas.e]

include hi in
theorem regBasis_change (ε b : ℝ) {c d : Chart} {x : X} (hw : Atlas.w x ≠ 0)
    (ho : overlap c d x) (v : X) :
    regBasis G ε b A d (chartChange c d x) (fderiv ℝ (chartChange c d) x v) =
      regBasis G ε b A c x v := by
  simp only [regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    inverseMap_fderiv_change hi hw ho,← inverseMap_change ho.samePoint A]

include ha hi in
theorem regBasis_smooth (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hw : Atlas.w x ≠ 0) (ho : 0 < orient G (inverseMap A c x)) (v : X) :
    ContDiffAt ℝ ∞ (fun z => regBasis G ε b A c z v) x := by
  have hf := inverseMap_smooth hi c hw
  have hd := (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=v))
  have ht : regular (inverseMap A c x).1 := time_regular c hw
  exact (coform_smooth ha G hε hb (z:=(inverseMap A c x,fderiv ℝ (inverseMap A c) x v))
    ht ho).comp x (hf.prodMk hd)

local notation "Cyl" => (Glide.cylinder ha p hf hi)

theorem regBasis_read (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) (v : X) :
    regBasis G ε b A ((Cyl).chart t q) ((Cyl).point t q) v =
      coform G ε b (t,q.val) (Glide.pull A t q v) := by
  simp only [regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    (Glide.angular ha p hf hi).inverseMap_recover (q:=q) ht (.refl _ _)]
  rfl

theorem regBasis_axes (ε b : ℝ) {t : ℝ} (ht : regular t) (q : Label) :
    regBasis G ε b A ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).T t q) = Atlas.e 0 ∧
    regBasis G ε b A ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).X t q) = Atlas.e 3 := by
  rw [regBasis_read ha G hf hi ε b ht q,regBasis_read ha G hf hi ε b ht q,
    readT ha p hf hi ht q,readX ha p hf hi ht q,coform_T,coform_X ha]
  exact ⟨rfl,rfl⟩

def axes (A : ℝ → Label ≃ Label) (ε b : ℝ) (c : Chart) (x : X) : X →ₗ[ℝ] V :=
  if Atlas.w x = 0 then coreBasis a p c x else regBasis G ε b A c x

structure Normalized (g : Atlas.Tensor) (L : Chart → X → X →ₗ[ℝ] V) : Prop where
  metric : ∀ c x u v, dot (L c x u) (L c x v) = eval g c x u v
  normal : ∀ c x, Atlas.w x = 0 → ∀ u,
    normalForm c x u u = (L c x u 0)^2 + (L c x u 1)^2
  smooth : ∀ c x, Atlas.w x ≠ 0 → ∀ u, ContDiffAt ℝ ∞ (fun z => L c z u) x
  transition : ∀ c d x, Atlas.w x ≠ 0 → overlap c d x → ∀ u,
    L d (chartChange c d x) (fderiv ℝ (chartChange c d) x u) = L c x u

include ha hi in
theorem normalized (hε : 0 < ε) (hb : 0 < b)
    (ho : ∀ t : ℝ, ∀ q : Label, 0 < orient G (t,q.val)) :
    Normalized (metric G A ε b) (axes G A ε b) := by
  have hp (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) : 0 < orient G (inverseMap A c x) := by
    rw [inverseMap_eq A c hw]
    apply ho
  constructor
  · intro c x u v
    by_cases hw : Atlas.w x = 0
    · simp only [axes,if_pos hw]
      exact coreBasis_metric _ _ _ _ _ hw u v
    · simp only [axes,if_neg hw]
      exact regBasis_metric G ε b ha hi c hw (hp c hw) u v
  · intro c x hw u
    simp only [axes,if_pos hw]
    exact coreBasis_normal _ _ _ _ _
  · intro c x hw u
    apply (regBasis_smooth ha G hi hε hb c hw (hp c hw) u).congr_of_eventuallyEq
    filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
    simp only [axes,if_neg hy]
  · intro c d x hw hv u
    have h := (regular_iff hv.samePoint).mp hw
    simp only [axes,if_neg hw,if_neg h]
    exact regBasis_change G hi ε b hw hv u
end Twisted.Metric10

namespace Twisted.Schedule.Spin.Adaptive.Active
open Metric10 Filter
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}

def basis (e : Y.Active) (n : ℕ) (ε b : ℝ) :=
  axes ((Y.x n).tiltData (bound Y n)) (e.A n) ε b

end Twisted.Schedule.Spin.Adaptive.Active

/-! Smooth ambient representatives of both metric packets. The representatives
need agree with the fields only on the open cylinder of unit labels. -/
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

theorem smooth_representative (f : R) :
    ∃ F : Domain → ℝ, (∀ x, regular x.1 → ContDiffAt ℝ ∞ F x) ∧ Represents F f := by
  obtain ⟨u,hu,rfl⟩ := exists_liftR f
  obtain ⟨F,hF,he⟩ := hu
  exact ⟨F,hF,fun t ht q => he t q ht⟩

def extendR (f : R) := Classical.choose (smooth_representative f)

theorem extendR_smooth (f : R) {x : Domain} (hx : regular x.1) :
    ContDiffAt ℝ ∞ (extendR f) x := (Classical.choose_spec (smooth_representative f)).1 x hx

theorem extendR_eq (f : R) {t : ℝ} (ht : regular t) (q : Label) :
    extendR f (t,q.val) = atR ht q f :=
  (Classical.choose_spec (smooth_representative f)).2 t ht q

def extendPacket (g : Form) (x : Domain) : Packet :=
  (fun i j => extendR (g i j) x,fun i j k => extendR (gamma g i j k) x,
    fun i j k l => extendR (linear g i j k l) x)

theorem extendPacket_smooth (g : Form) {x : Domain} (hx : regular x.1) :
    ContDiffAt ℝ ∞ (extendPacket g) x := by
  unfold extendPacket
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => extendR_smooth _ hx
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mpr fun k => extendR_smooth _ hx
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => extendR_smooth _ hx

theorem extendPacket_eq (g : Form) {t : ℝ} (ht : regular t) (q : Label) :
    extendPacket g (t,q.val) = read ht q g := by simp only [extendPacket,read,extendR_eq _ ht]

def pairing (m : Packet) (x y u v : PointVec) :=
  wedgeEval x y (fun i j => wedgeEval u v (curv m i j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {m : E → Packet} {x y u v : E → PointVec} {k : ℕ}

theorem pairing_smooth (hm : ContDiffAt ℝ k m z) (hx : ContDiffAt ℝ k x z)
    (hy : ContDiffAt ℝ k y z) (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z)
    (hd : (Matrix.of (m z).1).det ≠ 0) :
    ContDiffAt ℝ k (fun w => pairing (m w) (x w) (y w) (u w) (v w)) z := by
  have hc := curv_smooth hm hd
  refine wedge_smooth hx hy (A:=fun w i j => wedgeEval (u w) (v w) (curv (m w) i j))
    (fun i j => wedge_smooth hu hv (A:=fun w => curv (m w) i j) ?_)
  intro i j
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp hc _) _) i) j

theorem first_smooth {F : E × ℝ → ℝ} (h : ContDiffAt ℝ (↑(k+1 : ℕ)) F (z,0)) :
    ContDiffAt ℝ k (fun x => deriv (fun s => F (x,s)) 0) z :=
  (Atlas.final_deriv_contDiffAt (m:=k) (n:=k+1) h le_rfl).comp z
    (f:=fun x => (x,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)

theorem second_smooth {F : E × ℝ → ℝ} (h : ContDiffAt ℝ (↑(k+2 : ℕ)) F (z,0)) :
    ContDiffAt ℝ k (fun x => deriv (deriv (fun s => F (x,s))) 0 / 2) z := by
  have h₁ := Atlas.final_deriv_contDiffAt (m:=k+1) (n:=k+2) h le_rfl
  have h₂ := Atlas.final_deriv_contDiffAt (m:=k) (n:=k+1) h₁ le_rfl
  exact (h₂.comp z (f:=fun x => (x,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)).div_const _

end Twisted.Pass

/-! Ambient inverse columns for an arbitrary constant vector of the moving
orthonormal frame. Their restrictions give the exact plane lifts. -/
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Filter Topology
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

theorem invColumn_smooth {F : Domain → Idx → PointVec} {x : Domain}
    (h : ContDiffAt ℝ ∞ F x) (hd : (coMatrix (F x)).det ≠ 0) (v : PointVec) :
    ContDiffAt ℝ ∞ (fun y => invColumn (F y) v) x := by
  apply contDiffAt_infty.mpr
  intro k
  have he : ∀ i j, ContDiffAt ℝ k (fun y => coMatrix (F y) i j) x := by
    intro i j
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_infty.mp h k) j) i
  have hm := Atlas.inverse_contDiffAt (M:=fun y => coMatrix (F y)) he hd
  refine contDiffAt_pi.mpr fun i => ?_
  unfold invColumn Matrix.mulVec dotProduct
  exact ContDiffAt.sum fun j _ => (hm i j).mul contDiffAt_const

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)

def OrientedAt (Y : Adaptive u ρ B Q) (n : ℕ) (t : ℝ) (q : Label) :=
  0 < Metric10.orient ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val)

def Oriented (Y : Adaptive u ρ B Q) (n : ℕ) :=
  ∀ t, ∀ q : Label, OrientedAt Y n t q

theorem oriented_eventual (Y : Adaptive u ρ B Q) : ∀ᶠ n in atTop, Oriented Y n :=
  Metric10.orient_eventual Y

variable (ho : OrientedAt Y n t q)

def ambientAxes (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (x : Domain) (i : Idx) :=
  Metric10.coform ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (ε n) (r n) x (velocity i x)

theorem ambientAxes_eq (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (t : ℝ) (q : Label) :
    ambientAxes Y ε r n (t,q.val) = chosenAxes Y ε r t (n,q) := rfl

include ht ho he hr in
theorem ambientAxes_smooth : ContDiffAt ℝ ∞ (ambientAxes Y ε r n) (t,q.val) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have h := Metric10.coform_smooth (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (he n) (hr n)
    (z:=((t,q.val),velocity i (t,q.val))) ht ho
  exact h.comp (f:=fun x : Domain => (x,velocity i x)) (t,q.val) (contDiffAt_id.prodMk (contDiff_infty.mpr (velocity_all i)).contDiffAt)

include e ht ho he hr in
theorem chosen_det : (coMatrix (chosenAxes Y ε r t (n,q))).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact (chosen_bijective e he hr n ht q ho).1

def liftAxis (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (v : PointVec) (x : Domain) : PointVec :=
  invColumn (ambientAxes Y ε r n x) v

include e ht ho he hr in
theorem liftAxis_smooth (v : PointVec) :
    ContDiffAt ℝ ∞ (liftAxis Y ε r n v) (t,q.val) :=
  by
    apply invColumn_smooth (ambientAxes_smooth he hr n ht q ho)
    rw [ambientAxes_eq]
    exact chosen_det e he hr n ht q ho

include e ht ho he hr in
theorem liftAxis_eq (v : PointVec) :
    coLinear (chosenAxes Y ε r t (n,q)) (liftAxis Y ε r n v (t,q.val)) = v :=
  by
    rw [liftAxis,ambientAxes_eq]
    exact column_spec (chosen_det e he hr n ht q ho) v

end Twisted.Pass

/-! Mixed curvature pairings and parameter derivatives of the chosen
packets in the actual, globally normalized orthonormal frame. -/
set_option maxRecDepth 2200
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Weighted LabelExtension Filter Topology
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)

def deformation (w : Domain × ℝ) : Packet :=
  extendPacket (metricField Y he hr n) w.1 + w.2 • extendPacket (firstField e n) w.1

theorem deformation_read (s : ℝ) :
    deformation e he hr n ((t,q.val),s) =
      read ht q (metricField Y he hr n) + s • read ht q (firstField e n) := by
  simp only [deformation,extendPacket_eq _ ht]

include ht in
theorem deformation_smooth : ContDiffAt ℝ ∞ (deformation e he hr n) ((t,q.val),0) := by
  have h (g : Form) : ContDiffAt ℝ ∞ (fun x : Domain × ℝ => extendPacket g x.1)
      ((t,q.val),0) := (extendPacket_smooth g (x:=(t,q.val)) ht).comp
        (f:=Prod.fst) ((t,q.val),0) contDiffAt_fst
  exact (h _).add (contDiffAt_snd.smul (h _))

include ht in
theorem deformation_invertible :
    (Matrix.of (deformation e he hr n ((t,q.val),0)).1).det ≠ 0 := by
  rw [deformation_read e he hr n ht q,zero_smul,add_zero]
  exact packet_invertible e he hr n ht q

def mixedPair (a b c d : PointVec) (w : Domain × ℝ) :=
  pairing (deformation e he hr n w)
    (liftAxis Y ε r n a w.1) (liftAxis Y ε r n b w.1)
    (liftAxis Y ε r n c w.1) (liftAxis Y ε r n d w.1)

include ht ho in
theorem mixedPair_smooth (a b c d : PointVec) (k : ℕ) :
    ContDiffAt ℝ k (mixedPair e he hr n a b c d) ((t,q.val),0) := by
  have h (v : PointVec) : ContDiffAt ℝ k (fun x : Domain × ℝ => liftAxis Y ε r n v x.1)
      ((t,q.val),0) := (contDiffAt_infty.mp (liftAxis_smooth e he hr n ht q ho v) k).comp
        (f:=Prod.fst) ((t,q.val),0) contDiffAt_fst
  exact pairing_smooth (contDiffAt_infty.mp (deformation_smooth e he hr n ht q) k)
    (h a) (h b) (h c) (h d) (deformation_invertible e he hr n ht q)

def zeroPair (a b c d : PointVec) (z : Domain) := mixedPair e he hr n a b c d (z,0)

def firstPair (a b c d : PointVec) (z : Domain) :=
  deriv (fun s => mixedPair e he hr n a b c d (z,s)) 0

def fixedProbe (z : Domain) :=
  deriv (deriv (fun s => mixedPair e he hr n ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] (z,s))) 0 / 2

variable (hO : Oriented Y n)

include hO in
theorem zeroPair_smooth (a b c d : PointVec) (k : ℕ) :
    ContDiffOn ℝ k (zeroPair e he hr n a b c d) regularLabels := by
  intro z hz
  let q : Label := ⟨z.2,hz.2⟩
  have h := mixedPair_smooth e he hr n hz.1 q (hO _ q) a b c d k
  exact (h.comp (f:=fun x => (x,(0:ℝ))) z (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

include hO in
theorem firstPair_smooth (a b c d : PointVec) (k : ℕ) :
    ContDiffOn ℝ k (firstPair e he hr n a b c d) regularLabels := by
  intro z hz
  let q : Label := ⟨z.2,hz.2⟩
  have h := mixedPair_smooth e he hr n hz.1 q (hO _ q) a b c d (k+1)
  exact (first_smooth (k:=k) h).contDiffWithinAt

include hO in
theorem fixedProbe_smooth (k : ℕ) :
    ContDiffOn ℝ k (fixedProbe e he hr n) regularLabels := by
  intro z hz
  let q : Label := ⟨z.2,hz.2⟩
  have h := mixedPair_smooth e he hr n hz.1 q (hO _ q)
    ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] (k+2)
  exact (second_smooth (k:=k) h).contDiffWithinAt

end Twisted.Pass

namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
section
def left (A : PointVec →ₗ[ℝ] PointVec) (i : Six) := A (Atlas.e (lead i))
def right (A : PointVec →ₗ[ℝ] PointVec) (i : Six) := A (Atlas.e (tail i))

theorem minor_axis (A : PointVec →ₗ[ℝ] PointVec) (x y : PointVec) (i j : Idx) :
    minor (A x) (A y) i j = ∑ a : Six, minor (left A a) (right A a) i j * wedge x y a := by
  let T := fun a b : Idx => Atlas.e i a * Atlas.e j b - Atlas.e j a * Atlas.e i b
  have h (a b : Idx) : T b a = -T a b := by unfold T; poly_close
  have eq (x y : PointVec) : Metric10.CoreRow.pair T x y = minor x y i j := by
    simp [Metric10.CoreRow.pair,T,Atlas.e,minor,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_ite]
  simp only [← eq]
  exact Metric10.CoreRow.pair_basis A h x y

theorem eval_axis (A : PointVec →ₗ[ℝ] PointVec) (x y : PointVec)
    (T : Idx → Idx → ℝ) :
    wedgeEval (A x) (A y) T =
      ∑ a : Six, wedgeEval (left A a) (right A a) T * wedge x y a := by
  unfold wedgeEval
  simp only [minor_axis A x y,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  poly_close

theorem eval_sum (x y : PointVec) (T : Six → Idx → Idx → ℝ) (d : Six → ℝ) :
    wedgeEval x y (fun i j => ∑ a : Six, T a i j * d a) =
      ∑ a : Six, wedgeEval x y (T a) * d a := by
  simp only [wedgeEval,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  poly_close

theorem six_formula (A : PointVec →ₗ[ℝ] PointVec) (x y : PointVec) (m : Pass.Packet) :
    wedgeSquare (A x) (A y) (Pass.curv m) =
      form (fun i j => Pass.pairing m (left A i) (right A i) (left A j) (right A j))
        (wedge x y) := by
  rw [wedgeSquare,eval_axis]
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [eval_axis A x y]
  rw [eval_sum _ _ (fun a k l => wedgeEval (left A a) (right A a) (Pass.curv m k l))
    (wedge x y),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_right_comm _ _ _

/-! Explicit transverse matrix, derivative array and fixed coefficient.
Every entry uses only the chosen metric, the first tensor and the
chosen chart. -/
open Pass Schedule Spin LabelExtension
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)

def six (z : Probe.Domain) (s : ℝ) : Mat6 := fun i j =>
  mixedPair e he hr n (Atlas.e (lead i)) (Atlas.e (tail i))
    (Atlas.e (lead j)) (Atlas.e (tail j)) (z,s)

def probe (z : Probe.Domain) : Probe where
  B := adjusted (six e he hr n z 0)
  H := fun i j => deriv (fun s => six e he hr n z s i j) 0
  fixed := fixedProbe e he hr n z

theorem regular_probe (h : Oriented Y n)
    (hp : ∀ z ∈ regularLabels, (probe e he hr n z).definite) :
    Probe.Regular (probe e he hr n) where
  pd := hp
  matrix a b k := by
    have h' (i j : Weighted.Six) : ContDiffOn ℝ k
        (fun z => six e he hr n z 0 i j) regularLabels :=
      zeroPair_smooth e he hr n h (Atlas.e (lead i)) (Atlas.e (tail i)) (Atlas.e (lead j)) (Atlas.e (tail j)) k
    have ha (a b : Vec) : ContDiffOn ℝ k (fun z => pair (six e he hr n z 0) a b)
        regularLabels :=
      (ContDiffOn.sum (fun (i : Fin 5) _ => ContDiffOn.sum (fun (j : Fin 5) _ =>
        (((h' i.castSucc j.castSucc).mul contDiffOn_const).mul contDiffOn_const)))).sub
        (((h' 5 3).add (h' 3 5)).mul contDiffOn_const)
    exact ((ha a b).add (ha b a)).div_const 2
  row i j k := firstPair_smooth e he hr n h (Atlas.e (lead i)) (Atlas.e (tail i)) (Atlas.e (lead j)) (Atlas.e (tail j)) k
  fixed k := fixedProbe_smooth e he hr n h k

def inverseBasis (Y : Adaptive u ρ B Q) (ε r : ℕ → ℝ) (n : ℕ) (t : ℝ) (q : Label) :=
  ((coMatrix (ambientAxes Y ε r n (t,q.val)))⁻¹).mulVecLin

local notation "L" => coLinear (chosenAxes Y ε r t (n,q))
local notation "A" => inverseBasis Y ε r n t q
local notation "m" => read ht q (metricField Y he hr n)
local notation "h₁" => read ht q (firstField e n)

include e he hr ht ho in
theorem inverse_axis (x : PointVec) : A (L x) = x :=
  (chosen_bijective e he hr n ht q ho).1 (liftAxis_eq e he hr n ht q ho (L x))

include ho in
theorem raw_matrix (x y : PointVec) (s : ℝ) :
    wedgeSquare x y (curv (m + s • h₁)) =
      form (six e he hr n (t,q.val) s) (wedge (L x) (L y)) := by
  have ha := six_formula A (L x) (L y) (m + s • h₁)
  rw [inverse_axis e he hr n ht q ho,inverse_axis e he hr n ht q ho] at ha
  have hm : six e he hr n (t,q.val) s = fun i j =>
      pairing (m + s • h₁) (left A i) (right A i) (left A j) (right A j) := by
    funext i j
    rw [six,mixedPair,deformation_read e he hr n ht q]
    rfl
  rw [hm]
  exact ha
end

open Pass Schedule Spin LabelExtension
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)

local notation "L" => coLinear (chosenAxes Y ε r t (n,q))
local notation "A" => inverseBasis Y ε r n t q
local notation "m" => read ht q (metricField Y he hr n)
local notation "h₁" => read ht q (firstField e n)
local notation "p₀" => probe e he hr n (t,q.val)

include ht ho in
theorem first_six (x y : PointVec) :
    deriv (fun s : ℝ => wedgeSquare x y (curv (m+s • h₁))) 0 =
      form (p₀).H (wedge (L x) (L y)) := by
  have hd (i j : Weighted.Six) : DifferentiableAt ℝ
      (fun s => six e he hr n (t,q.val) s i j) 0 := by
    have h := mixedPair_smooth e he hr n ht q ho (Atlas.e (lead i)) (Atlas.e (tail i))
      (Atlas.e (lead j)) (Atlas.e (tail j)) 1
    exact (h.comp (f:=fun s => ((t,q.val),s)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt le_rfl
  simp_rw [raw_matrix e he hr n ht q ho x y]
  apply HasDerivAt.deriv
  unfold form
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact (((hd i j).hasDerivAt.mul_const _).mul_const _)

include ho in
theorem fixed_six (x y : PointVec) (hx : L x = ![1,0,0,0]) (hy : L y = ![0,0,0,1]) :
    deriv (deriv (fun s : ℝ => wedgeSquare x y (curv (m+s • h₁)))) 0 / 2 =
      (p₀).fixed := by
  have h (s : ℝ) : wedgeSquare x y (curv (m+s • h₁)) =
      mixedPair e he hr n ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] ((t,q.val),s) := by
    rw [mixedPair,deformation_read e he hr n ht q,← hx,← hy]
    have hv (v : PointVec) : liftAxis Y ε r n (L v) (t,q.val) = v :=
      inverse_axis e he hr n ht q ho v
    rw [hv,hv]
    rfl
  simp_rw [h]
  rfl

include ho in
theorem reading (hK : Kills (six e he hr n (t,q.val) 0))
    (hz : (p₀).H 5 5 = 0) : ReadMatrix p₀ m h₁ L := by
  refine ⟨packet_invertible e he hr n ht q,packet_metric Y he hr n ht q ho,?_,
    first_six e he hr n ht q ho,fixed_six e he hr n ht q ho,hz⟩
  intro x y
  have h := raw_matrix e he hr n ht q ho x y 0
  rw [zero_smul,add_zero,adjusted_wedge hK] at h
  exact h
end Twisted.Actual

/-! Smoothness, positivity and stationarity in both coframe conventions,
including the mixed-row condition for the graph computation. -/
namespace Twisted.LeafChart
open Atlas Weighted Filter Topology LabelExtension Hopf Hopf.AngularCharts

variable {d : Data} {κ C η R : ℝ} {P : Probe.Domain → Probe} {p : Probe}

theorem Weights.definite (w : Weights κ C η p) (hk : 0 < κ) (h : 0 < η) :
    p.definite := by
  intro v hv
  have hs := ScaledBlocks.mass_pos (h.trans_le w.radial.1) (h.trans_le w.weight.1) hv
  exact lt_of_lt_of_le (mul_pos (lt_min hk (by norm_num)) hs)
    (w.blocks.mass_bound (h.le.trans w.weight.1) v)

theorem Weights.side (i : Bool) (w : Weights κ C η (Probe.side i p))
    (hk : 0 < κ) (h : 0 < η) : p.definite ∧ p.H 5 5 = 0 := by
  have hp := w.definite hk h
  have hz := w.rows.flat
  cases i
  · exact ⟨hp,hz⟩
  · refine ⟨?_,?_⟩
    · intro v hv
      have hn : Probe.move v ≠ 0 := by
        intro he
        apply hv
        rw [← Probe.undo_move v,he,map_zero]
      have hpos : 0 < p.right.B (Probe.move v) (Probe.move v) := hp _ hn
      rwa [Probe.right_B,Probe.undo_move] at hpos
    · simpa [Probe.side,Probe.right,Probe.sign,Probe.idx] using hz

theorem Cover.definite (F : Cover d κ C R P) (hk : 0 < κ)
    (t : ℝ) (ht : regular t) (q : Label) :
    (P (t,q.val)).definite ∧ (P (t,q.val)).H 5 5 = 0 := by
  obtain ⟨i,η,hη,h⟩ := F.patches _ ht
  exact Weights.side i (h.self_of_nhds q).some hk hη

end Twisted.LeafChart

set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Actual Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)

local notation "P" => (Actual.probe e he hr)
local notation "D" => (datum e (e.tensors ε r (Actual.probe e he hr)))

def Tests (n : ℕ) :=
  Cover (D n) κ C R (P n) ∧ ∀ t, regular t → ∀ q : Label,
    Actual.Kills (Actual.six e he hr n (t,q.val) 0)

theorem tested (hρ : EndMargin Geo.base ρ) (hr₀ : Tendsto r atTop (𝓝 0))
    (hk : 0 < κ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, e.Tests he hr n) :
    Atlas.StandardTarget := by
  have ht := h.and (oriented_eventual Y)
  apply e.standard_cover he hr P hρ hr₀ hk hc
  · intro t h₁ q
    have hh : Tendsto Prod.fst (atTop ×ˢ 𝓝 q) (atTop : Filter ℕ) := tendsto_fst
    filter_upwards [hh.eventually ht] with z hz
    obtain ⟨⟨F,H⟩,ho⟩ := hz
    exact Actual.reading e he hr z.1 h₁ z.2 (ho _ _) (H t h₁ z.2) (F.definite hk t h₁ z.2).2
  · filter_upwards [ht] with n hn
    obtain ⟨⟨F,_⟩,ho⟩ := hn
    exact ⟨Actual.regular_probe e he hr n ho
      (fun z hz => (F.definite hk _ hz.1 ⟨z.2,hz.2⟩).1),F⟩

end Twisted.Schedule.Spin.Adaptive.Active

import FamPoleReverse

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000

/-! Curvature components can be read in the global coframe.
The shrinking weights are tested in the appropriate inward coframe. -/
namespace Twisted.LeafChart
open Atlas Weighted Filter Topology LabelExtension Hopf Hopf.AngularCharts
section
structure Raw (d : Data) (c : Chart) (z : X) (p : Probe) where
  L : X →ₗ[ℝ] PureTrace.V
  metric : ∀ u v, PureTrace.dot (L u) (L v) = eval d.g c z u v
  back : ∀ u v, (z,u,v) ∈ unitFrames d.g c →
    let a := Weighted.transverse (wedge (L u) (L v))
    frameSection d.g d.h₁ 0 c (z,u,v) 0 = p.B a a
  first : ∀ u v, ∀ h : (z,u,v) ∈ unitFrames d.g c,
    deriv (N d.g d.h₁ (unitFrame d.g c (z,u,v) h)) 0 = form p.H (wedge (L u) (L v))

variable {d : Data} {p : Probe} {z : X} {c : Chart} {κ C η : ℝ}

def Raw.rotate (a : Raw d c z p) : Raw d c z p.right where
  L := Probe.turn.comp a.L
  metric u v := (Probe.turn_metric _ _).trans (a.metric u v)
  back u v h := by
    simp only [LinearMap.comp_apply,Probe.right_B,(Probe.wedge_turn _ _).1,Probe.undo_move]
    exact a.back u v h
  first u v h := by
    rw [a.first u v h,LinearMap.comp_apply,LinearMap.comp_apply,Probe.right_form]

def Raw.onSide (a : Raw d c z p) (i : Bool) : Raw d c z (Probe.side i p) := by
  cases i
  · exact a
  · exact a.rotate

structure Weights (κ C η : ℝ) (p : Probe) where
  x : ℝ
  w : ℝ
  radial : η ≤ x ∧ x ≤ 1
  weight : η ≤ w ∧ w ≤ 2
  blocks : Model κ x w (fun v => p.B v v)
  rows : Rows C x w p.H

def Weights.coframe (w : Weights κ C η p) (h : 0 < η) (a : Raw d c z p)
    (hz : Atlas.w z ≠ 0) : Coframe d.g d.h₁ κ C c z where
  basis := a.L
  metric := a.metric
  normal h := (hz h).elim
  x := w.x
  W₀ := w.w
  radius := ⟨h.le.trans w.radial.1,w.radial.2⟩
  weight := ⟨h.le.trans w.weight.1,w.weight.2⟩
  B v := p.B v v
  H := p.H
  blocks := w.blocks
  rows := w.rows
  curvature := a.back
  derivative := a.first

theorem Weights.control {R : ℝ} (w : Weights κ C η p) (h : 0 < η) (hp : p.definite)
    (hm : |p.fixed| ≤ R) : Probe.Controlled κ C R p :=
  ⟨hp,hm,w.x,w.w,⟨h.le.trans w.radial.1,w.radial.2⟩,
    ⟨h.le.trans w.weight.1,w.weight.2⟩,w.blocks,w.rows⟩
end

structure Cover (d : Data) (κ C R : ℝ) (P : Probe.Domain → Probe) : Prop where
  core : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p = 0 →
    Nonempty (Coframe d.g d.h₁ κ C c p)
  raw : ∀ t, regular t → ∀ q c p, SamePoint (d.b.chart t q) (d.b.point t q) c p →
    p ∈ Metric.closedBall (0 : X) 1 → Nonempty (Raw d c p (P (t,q.val)))
  fixed_eq : ∀ t, regular t → ∀ q : Label, (P (t,q.val)).fixed = fixed d t q
  bound : ∀ t, regular t → ∀ q : Label, |(P (t,q.val)).fixed| ≤ R
  symm : ∀ t, regular t → ∀ q : Label, ∀ u v, (P (t,q.val)).B u v = (P (t,q.val)).B v u
  patches : ∀ t, regular t → ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
    Nonempty (Weights κ C η (Probe.side i (P (s,q.val))))

namespace Cover
variable {d : Data} {κ C R : ℝ} {P : Probe.Domain → Probe}
  (F : Cover d κ C R P) {A : ℝ → Label ≃ Label}
  (ang : AngularCharts d.b A) (hi : SmoothInverse A) (hs : Probe.Regular P)

include F hs in
theorem radial (hk : 0 < κ) (hc : 0 ≤ C) :
    OpenRadial (Probe.source P) (R + ceilingLoss κ C) where
  bound t ht q := by
    obtain ⟨i,η,hη,h⟩ := F.patches t ht
    have hw := (h.self_of_nhds q).some
    have hm := F.bound t ht q
    rw [← Probe.side_fixed _ i] at hm
    have hpd := (Probe.side_reg hs i).pd (t,q.val) ⟨ht,q.property⟩
    rw [Probe.source,← Probe.side_val _ (hs.pd (t,q.val) ⟨ht,q.property⟩) (F.symm t ht q) i]
    exact (hw.control hη hpd hm).bound hk hc
  radial q := (hs.smooth 0).continuousOn.comp
    (f:=fun t : ℝ => (t,q.val)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,q.property⟩)
  transverse t ht := (hs.smooth 0).continuousOn.comp_continuous
    (f:=fun q : Label => (t,q.val)) (continuous_const.prodMk continuous_subtype_val)
      (fun q => ⟨ht,q.property⟩)

include F ang in
theorem adapted : Adapted d.g d.h₁ κ C := by
  intro c z hz
  by_cases hw : Atlas.w z = 0
  · exact F.core c z hz hw
  have ht := time_regular c hw
  let q := inverseLabel A c z hw
  obtain ⟨i,η,hη,h⟩ := F.patches _ ht
  have a := (F.raw _ ht q c z (ang.cover c hw).2 hz).some
  exact ⟨(h.self_of_nhds q).some.coframe hη (a.onSide i) hw⟩

include F ang hi hs in
theorem local_exists (c : Chart) (x : Triple) (hw : Atlas.w x.1 ≠ 0) :
    let q := inverseLabel A c x.1 hw
    ∃ L : Probe.Local d κ C c x, (L.P x.1).fixed = fixed d (time c x.1) q ∧
        (L.P x.1).value = Probe.source P (time c x.1) q := by
  let f := inverseMap A c
  have ht := time_regular c hw
  let q := inverseLabel A c x.1 hw
  obtain ⟨i,η,hη,h⟩ := F.patches _ ht
  have hp := Probe.side_reg hs i
  have hc := (inverseMap_smooth hi c hw).continuousAt
  have hm := w_smooth.continuous.continuousAt.eventually_ne hw
  have he : ∀ᶠ p in 𝓝 x.1, f p ∈ regularLabels := by
    filter_upwards [hm] with p hp'
    unfold f
    rw [inverseMap_eq _ c hp']
    exact ⟨time_regular c hp',(inverseLabel A c p hp').property⟩
  refine ⟨⟨(Probe.side i ∘ P) ∘ f,(Coefficients.continuous hp _ he.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto,he⟩),he.mono fun p hz => hp.pd _ hz,
    η,hη,?_⟩,?_,?_⟩
  · filter_upwards [hm,(time_smooth c hw).continuousAt.eventually h] with p hp' hl
    intro hb
    have ht' := time_regular c hp'
    let r := inverseLabel A c p hp'
    obtain ⟨a⟩ := F.raw _ ht' r c p (ang.cover c hp').2 hb
    obtain ⟨b⟩ := hl r
    simp only [Function.comp_apply,f,inverseMap_eq _ c hp']
    exact ⟨b.coframe hη (a.onSide i) hp',fun _ => rfl,rfl,
      Probe.side_symm _ (F.symm _ ht' r) i,b.radial.1,b.weight.1⟩
  · simp only [Function.comp_apply,f,inverseMap_eq _ c hw,Probe.side_fixed]
    exact F.fixed_eq _ ht q
  · simp only [Function.comp_apply,f,inverseMap_eq _ c hw]
    exact Probe.side_val _ (hs.pd (time c x.1,q.val) ⟨ht,q.property⟩) (F.symm _ ht q) i

end Cover
end Twisted.LeafChart

/-! Identification of both moving two-jets in the selected affine charts. -/
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Geo Geo.Koszul Hopf.AngularCharts Kernel9
open First9 (width)

section Decompose
variable {a p d : ℝ} {A : ℝ → Label ≃ Label}
  (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
  (G : Gluing a p) (h : Return7.Return (flow a p) (τ a p) (δ a p) d)
  {t : ℝ} (ht : regular t) (q : Label)
local notation "Cyl" => Glide.cylinder ha p hf hi
local notation "H" => G.first ha hf hi h + Mix.extra a p A

include ht in
theorem radial_axis (x : Atlas.X) :
    Atlas.eval radialSq ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).T t q) x =
      (Glide.pull A t q x).1 := by
  have h₁ : value (fun _ _ => 1) ((Cyl).chart t q) ((Cyl).point t q) = 1 :=
    value_selected (fun _ _ => 1) ht (A t q)
  rw [radialSq,eval_pair,radial_read ha p hf hi ht,radial_read ha p hf hi ht,
    readT ha p hf hi ht,h₁,one_mul,one_mul]

include ht in
theorem first_decompose (he : Ends A G) (x y : Atlas.X) :
    Atlas.eval (H) ((Cyl).chart t q) ((Cyl).point t q) x y =
      (Atlas.eval (Lift.lift a p (profile .minus) (pole .minus))
            ((Cyl).chart t q) ((Cyl).point t q) x y +
        Atlas.eval (Lift.lift a p (profile .plus) (pole .plus))
            ((Cyl).chart t q) ((Cyl).point t q) x y) +
      (Cyl).pull (H) (Cyl).T (Cyl).T t q * (Glide.pull A t q x).1 * (Glide.pull A t q y).1 +
      Mix.value a p width (t,q.val) (Glide.pull A t q x) (Glide.pull A t q y) := by
  have hh := Mix.augmented ha p hf hi (G.first_entries ha hf hi h he)
  rw [hh.tt t q ht,eval_add,Mix.extra_eval ha p hf hi ht,Gluing.first,Return7.fill,
    eval_add,Lift.tangential,eval_add]
  have hc := Return7.square_pull (coords ha p hf hi) radialSq
    (Return7.correction (G.solL h) (G.solR h)) (fun _ _ => x) (fun _ _ => y) t q ht
  unfold Cylinder.pull at hc
  rw [radial_axis ha hf hi ht q,radial_axis ha hf hi ht q] at hc
  rw [hc]
  rfl

end Decompose

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

def InFrame (c : Cylinder) (X : ℝ → Label → Idx → Atlas.X)
    (H : Atlas.Tensor) (f : Form) := ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ i j,
  Atlas.eval H (c.chart t q) (c.point t q) (X t q i) (X t q j) = atR ht q (f i j)

theorem background_read {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n) (n : ℕ) :
    InFrame (e.chart n) (axisVector e n) (e.background n (ε n) (r n)) (metricField Y he hr n) :=
  fun _ h q i j => metricField_atlas Y he hr e n h q i j _ _
    (axis_read h q e n i) (axis_read h q e n j)

theorem first_read (n : ℕ) :
    InFrame (e.chart n) (axisVector e n) (e.first n) (firstField e n) := by
  intro t ht q i j
  have ha := sq_pos_of_pos Y.hu
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have h := first_decompose ha (e.diffeo n).1 (e.diffeo n).2
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (returns ha (Glide.large n)) ht q he
      (axisVector e n t q i) (axisVector e n t q j)
  rw [axis_read ht q e n i,axis_read ht q e n j] at h
  refine h.trans ?_
  simp only [firstField,map_add,map_mul,scalar_at,read_smoothR,mixForm_eq]
  rw [← pole_read ht q e n .minus i j,← pole_read ht q e n .plus i j,
    ← frameVelocity_frame q i,← frameVelocity_frame q j]
  rfl

end Twisted.Pass

/-! Column convergence from the coframe, in cylinder coordinates. The coframe
has ordered components dt, f₁·i, f₂·j, k. The component array is transposed
when used as a matrix on coordinate columns. -/
namespace Twisted.Pass
open Weighted Geo Geo.Koszul PolarCalculation Filter Topology

def roundCoframe (t : ℝ) (i : Idx) : PointVec :=
  ![(unitFrame i).dt, f₁ t * (unitFrame i).i, f₂ t * (unitFrame i).j, (unitFrame i).k]

def coMatrix (C : Idx → PointVec) : Matrix Idx Idx ℝ := Matrix.of fun j i => C i j

def invColumn (C : Idx → PointVec) (v : PointVec) : PointVec :=
  ((coMatrix C)⁻¹).mulVec v

def slopeCols (C : Idx → PointVec) (v : schurSpace) : Columns :=
  ((invColumn C ![1,0,0,0],invColumn C ![0,0,0,1]),
   (invColumn C ![0,-v.val 2,v.val 1,0],invColumn C ![0,v.val 0,v.val 4,0]))

def roundInverse (t : ℝ) : Matrix Idx Idx ℝ :=
  !![1,0,0,0; 0,0,0,1; 0,(f₁ t)⁻¹,0,0; 0,0,(f₂ t)⁻¹,0]

variable {t : ℝ} (ht : regular t)

include ht in
theorem round_product : coMatrix (roundCoframe t) * roundInverse t = 1 := by
  have h := (f₁_pos ht).ne'
  have g := (f₂_pos ht).ne'
  ext i j
  revert i j
  apply Twisted.forallFour <;> apply Twisted.forallFour <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,coMatrix,roundInverse,roundCoframe,
      unitFrame,h,g]

include ht in
theorem round_det : (coMatrix (roundCoframe t)).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (round_product ht)

include ht in
theorem inv_round (v : PointVec) :
    invColumn (roundCoframe t) v = ![v 0,v 3,v 1 / f₁ t,v 2 / f₂ t] := by
  have he : (coMatrix (roundCoframe t))⁻¹ = roundInverse t := by
    have h := Matrix.nonsing_inv_mul (coMatrix (roundCoframe t)) (isUnit_iff_ne_zero.mpr (round_det ht))
    calc
      _ = (coMatrix (roundCoframe t))⁻¹ * (coMatrix (roundCoframe t) * roundInverse t) :=
        by rw [round_product ht,mul_one]
      _ = _ := by rw [← mul_assoc,h,one_mul]
  rw [invColumn,he]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,roundInverse,div_eq_mul_inv,mul_comm]

include ht in
theorem cols_round (v : schurSpace) :
    slopeCols (roundCoframe t) v = refCols t v := by simp [slopeCols,refCols,inv_round ht]

theorem column_spec {C : Idx → PointVec} (hd : (coMatrix C).det ≠ 0) (v : PointVec) :
    (coMatrix C).mulVec (invColumn C v) = v := by
  rw [invColumn,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

variable {I : Type*} {l : Filter I} {C : I → Idx → PointVec}
    (hc : ∀ i, Tendsto (fun z => C z i) l (𝓝 (roundCoframe t i)))

include ht hc in
theorem column_limit (v : PointVec) :
    Tendsto (fun z => invColumn (C z) v) l (𝓝 (invColumn (roundCoframe t) v)) := by
  have h : Tendsto C l (𝓝 (roundCoframe t)) := tendsto_pi_nhds.mpr hc
  have hg (i j : Idx) : ContDiffAt ℝ 0 (fun c => coMatrix c i j) (roundCoframe t) := by
    simp only [coMatrix,Matrix.of_apply]
    fun_prop
  refine tendsto_pi_nhds.mpr fun i => ?_
  unfold invColumn Matrix.mulVec dotProduct
  apply tendsto_finset_sum
  intro j _
  have ha := (Atlas.inverse_contDiffAt (M:=coMatrix) hg (round_det ht) i j).continuousAt
  exact (ha.tendsto.comp h).mul_const _

include ht hc in
theorem columns_limit (v : schurSpace) :
    Tendsto (fun z => slopeCols (C z) v) l (𝓝 (refCols t v)) := by
  rw [← cols_round ht]
  have h := column_limit ht hc
  exact ((h _).prodMk_nhds (h _)).prodMk_nhds ((h _).prodMk_nhds (h _))

include ht hc in
theorem columns_regular : ∀ᶠ z in l, (coMatrix (C z)).det ≠ 0 := by
  have h : Tendsto C l (𝓝 (roundCoframe t)) := tendsto_pi_nhds.mpr hc
  have hd : Continuous (fun c => (coMatrix c).det) := by
    apply Continuous.matrix_det
    refine continuous_pi fun i => ?_
    refine continuous_pi fun j => ?_
    exact (continuous_apply i).comp (continuous_apply j)
  exact ((hd.tendsto _).comp h).eventually (isOpen_ne.mem_nhds (round_det ht))

end Twisted.Pass

/-! The coframe limit plus its pointwise curvature identities give precisely
the matching statement used for the fifteen interior samples. -/
namespace Twisted.Pass
open Geo Geo.Koszul Weighted Filter Topology

def coLinear (C : Idx → PointVec) : PointVec →ₗ[ℝ] PureTrace.V :=
  (coMatrix C).mulVecLin

theorem coLinear_unit (C : Idx → PointVec) (i : Idx) :
    coLinear C (Pi.single i 1) = C i := by
  funext j
  simp [coLinear,coMatrix,Matrix.mulVec,dotProduct,Pi.single_apply]

theorem coLinear_unique {C : Idx → PointVec} {L : PointVec →ₗ[ℝ] PureTrace.V}
    (h : ∀ i, L (Pi.single i 1) = C i) : L = coLinear C := by
  apply LinearMap.ext
  intro x
  have he : (∑ i, x i • (Pi.single i 1 : PointVec)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  simp only [map_sum,map_smul,h,coLinear_unit]

theorem follows_cols {C : Idx → PointVec}
    (hd : (coMatrix C).det ≠ 0) (v : schurSpace) :
    follows (coLinear C) (slopeCols C v) v :=
  ⟨column_spec hd _,column_spec hd _,column_spec hd _,column_spec hd _⟩

end Twisted.Pass

namespace Twisted.Schedule.Spin.Adaptive.Active
open Geo Geo.Koszul Weighted Filter Topology Pass
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)

theorem matches_of_coframe (F : ℝ → ℕ × Label → Idx → PointVec)
    (hc : ∀ t, regular t → ∀ q : Label, ∀ i,
      Tendsto (fun z => F t z i) (atTop ×ˢ 𝓝 q) (𝓝 (roundCoframe t i)))
    (hm : ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
      e.Reads he hr P z.1 t ht z.2 (coLinear (F t z))) : e.Matches he hr P := by
  intro t ht q v _
  have h := hc t ht q
  refine ⟨fun z => slopeCols (F t z) v,columns_limit ht h v,?_⟩
  filter_upwards [hm t ht q,columns_regular ht h] with z hz hd
  exact ⟨_,hz,follows_cols hd v⟩

end Twisted.Schedule.Spin.Adaptive.Active

/-! A smooth choice of two transverse axes. On each collar the two
    seed covectors are the actual orthogonal fiber and base covectors,
    in the order prescribed by the reference coframe. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology

structure Plane where
  B : Form
  D : Line
  E : Line
  I : Params
  J : Params

namespace Plane
variable (M : Plane)

def det := M.D M.I * M.E M.J - M.D M.J * M.E M.I
def U := M.E M.J • M.I - M.E M.I • M.J
def V := M.D M.I • M.J - M.D M.J • M.I
def along := M.B M.U M.V / M.B M.U M.U
def Z := M.V - M.along • M.U

def first : Line := (Real.sqrt (M.B M.U M.U))⁻¹ • M.B M.U
def second : Line := (Real.sqrt (M.B M.Z M.Z))⁻¹ • M.B M.Z

structure Good : Prop where
  symm : ∀ u v, M.B u v = M.B v u
  pos : ∀ u, M.D u ≠ 0 ∨ M.E u ≠ 0 → 0 < M.B u u
  orient : 0 < M.det

theorem U_D : M.D M.U = M.det := by simp [U,det]; ring
theorem U_E : M.E M.U = 0 := by simp [U]; ring
theorem V_D : M.D M.V = 0 := by simp [V]; ring
theorem V_E : M.E M.V = M.det := by simp [V,det]
theorem Z_E : M.E M.Z = M.det := by rw [Z,map_sub,V_E,map_smul,U_E,smul_zero,sub_zero]

variable {M}
namespace Good
variable (h : M.Good)

include h in
theorem U_pos : 0 < M.B M.U M.U :=
  h.pos _ (Or.inl (M.U_D ▸ h.orient.ne'))

include h in
theorem Z_pos : 0 < M.B M.Z M.Z :=
  h.pos _ (Or.inr (M.Z_E ▸ h.orient.ne'))

include h in
theorem orth : M.B M.U M.Z = 0 := by
  rw [Z,map_sub,map_smul,smul_eq_mul,along,div_mul_cancel₀ _ h.U_pos.ne',sub_self]

include h in
theorem expand {u : Params} (hu : ∃ r s : ℝ, ∀ y, M.B u y =
    r * M.B M.I y + s * M.B M.J y) :
    ∃ r s : ℝ, ∀ y, M.B u y = r * M.B M.U y + s * M.B M.Z y := by
  obtain ⟨r,s,hr⟩ := hu
  let m := (r * M.D M.I + s * M.D M.J) / M.det
  let n := (r * M.E M.I + s * M.E M.J) / M.det
  refine ⟨m + n*M.along,n,?_⟩
  intro y
  rw [hr]
  simp only [Z,V,U,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  unfold m n
  have hd := h.orient.ne'
  field_simp
  unfold det
  poly_close

include h in
theorem split {u : Params} (hu : ∃ r s : ℝ, ∀ y, M.B u y =
    r * M.B M.I y + s * M.B M.J y) :
    (M.first u)^2 + (M.second u)^2 = M.B u u := by
  obtain ⟨r,s,hr⟩ := h.expand hu
  have he : M.B M.U u = r * M.B M.U M.U := by
    rw [h.symm M.U u,hr,h.symm M.Z M.U,h.orth,mul_zero,add_zero]
  have hf : M.B M.Z u = s * M.B M.Z M.Z := by
    rw [h.symm M.Z u,hr,h.orth,mul_zero,zero_add]
  simp only [first,second,LinearMap.smul_apply,smul_eq_mul,hr u,he,hf,
    mul_pow,inv_pow,Real.sq_sqrt h.U_pos.le,Real.sq_sqrt h.Z_pos.le]
  have ha := h.U_pos.ne'
  have hb := h.Z_pos.ne'
  field_simp

private theorem normalize {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (x : ℝ) :
    (Real.sqrt (a*(d*d)))⁻¹ * (a*(d*x)) = Real.sqrt a * x := by
  rw [Real.sqrt_mul ha.le,Real.sqrt_mul_self hd.le]
  have hp := Real.sqrt_pos.mpr ha
  field_simp
  simp [Real.sq_sqrt ha.le]

include h in
theorem diagonal {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ u v, M.B u v = a * (M.D u * M.D v) + b * (M.E u * M.E v)) (u : Params) :
    M.first u = Real.sqrt a * M.D u ∧ M.second u = Real.sqrt b * M.E u := by
  have hZ : M.Z = M.V := by
    simp only [Z,along,hB,U_D,V_D,U_E,mul_zero,zero_mul,add_zero,zero_div,zero_smul,sub_zero]
  simp only [first,second,LinearMap.smul_apply,smul_eq_mul,hZ,hB,U_D,U_E,V_D,V_E,
    zero_mul,mul_zero,add_zero,zero_add]
  exact ⟨normalize ha h.orient _,normalize hb h.orient _⟩

end Good
end Plane
end Twisted.Metric10

/-! Reduction of the deformed cylinder metric by the radial and Reeb axes. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background

variable {a p t : ℝ} (G : Gluing a p) (ε b : ℝ)

private def sq (f : Line) : Form where
  toFun v := f v • f
  map_add' u v := by rw [map_add,add_smul]
  map_smul' c u := by simp [mul_smul]

def plane (z : Params) : Plane where
  B := forms G ε b z - sq (Mix.T a p z) - sq (Mix.K a p z)
  D := -((1-ramp z.1) • gamma a p G.l z.2 + ramp z.1 • tran G z.2)
  E := (1-ramp z.1) • Mix.J a p z - ramp z.1 • vertical G z.2
  I := (0, generatorI z.2)
  J := (0, Gauge9.generatorJ z.2)

def orient (G : Gluing a p) (z : Params) := (plane G 0 0 z).det

theorem plane_B (z u v : Params) :
    (plane G ε b z).B u v = forms G ε b z u v -
      u.1 * v.1 - alpha a p z.2 u.2 * alpha a p z.2 v.2 := rfl

theorem plane_D (z u : Params) :
    (plane G ε b z).D u =
      -((1-ramp z.1) * gamma a p G.l z.2 u + ramp z.1 * tran G z.2 u) := rfl

theorem plane_E (z u : Params) :
    (plane G ε b z).E u =
      (1-ramp z.1) * Mix.J a p z u - ramp z.1 * vertical G z.2 u := rfl

theorem energy_B (z u v : Params) :
    (plane G ε b z).B u v =
    (1-ramp z.1) * (coeff ε b z.1 * (Mix.J a p z u * Mix.J a p z v) +
      fSquared z.1 * (gamma a p G.l z.2 u * gamma a p G.l z.2 v)) +
    ramp z.1 * (coeff ε b (Real.pi-z.1) * (tran G z.2 u * tran G z.2 v) +
      fSquared (Real.pi-z.1) * (vertical G z.2 u * vertical G z.2 v)) := by
  rw [plane_B,forms_apply]
  have he (x y z t : ℝ) : x+y+z+t-x-y = z+t := by ring
  exact he _ _ _ _

private theorem zeros {a b μ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 ≤ μ)
    (h : μ * (a * (x*x) + b * (y*y)) ≤ 0) : μ*x = 0 ∧ μ*y = 0 := by
  rcases hμ.eq_or_lt with h' | h'
  · simp [← h']
  have hz := nonpos_of_mul_nonpos_right h h'
  have hx : x = 0 := by
    by_contra hh
    nlinarith only [hz,mul_pos ha (mul_self_pos.mpr hh),mul_nonneg hb.le (mul_self_nonneg y)]
  have hy : y = 0 := by
    by_contra hh
    nlinarith only [hz,mul_pos hb (mul_self_pos.mpr hh),mul_nonneg ha.le (mul_self_nonneg x)]
  simp [hx,hy]

theorem fs_pos (ht : regular t) : 0 < fSquared t := by
  rw [RoundAtlas.fSquared_eq ht]
  exact Gauge9.f₁sq_pos ht

theorem det_eq (z : Params) : (plane G ε b z).det = orient G z := by
  simp only [orient,Plane.det,plane_D,plane_E]
  rfl

theorem plane_good {z : Params} (ht : regular z.1) (ho : 0 < orient G z) :
    (plane G ε b z).Good := by
  refine ⟨?_,?_,by rw [det_eq];exact ho⟩
  · intro u v
    rw [plane_B,plane_B,forms_symm G ε b z u v]
    poly_close
  · intro u hu
    apply lt_of_not_ge
    intro h
    rw [energy_B] at h
    have hl : 0 ≤ 1-ramp z.1 := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hr : 0 ≤ ramp z.1 := Real.smoothTransition.nonneg _
    have hm := Gauge9.reflected_regular ht
    have hk (t : ℝ) (ht : regular t) (x y : ℝ) :
        0 ≤ coeff ε b t * (x*x) + fSquared t * (y*y) :=
      add_nonneg (mul_nonneg (coeff_pos ε b ht).le (mul_self_nonneg x))
        (mul_nonneg (fs_pos ht).le (mul_self_nonneg y))
    obtain ⟨h₁,h₂⟩ := zeros (coeff_pos ε b ht) (fs_pos ht) hl
      ((le_add_of_nonneg_right (mul_nonneg hr (hk _ hm _ _))).trans h)
    obtain ⟨h₃,h₄⟩ := zeros (coeff_pos ε b hm) (fs_pos hm) hr
      ((le_add_of_nonneg_left (mul_nonneg hl (hk _ ht _ _))).trans h)
    simp [plane_D,plane_E,h₁,h₂,h₃,h₄] at hu

theorem plane_left {z : Params} (ht : regular z.1) (ho : 0 < orient G z)
    (hr : z.1 ≤ 1) (u : Params) :
    (plane G ε b z).first u = -(Real.sqrt (fSquared z.1) * gamma a p G.l z.2 u) ∧
    (plane G ε b z).second u = Real.sqrt (coeff ε b z.1) * Mix.J a p z u := by
  have hd := (plane_good G ε b ht ho).diagonal (fs_pos ht) (coeff_pos ε b ht)
    (by intro v w; rw [energy_B,plane_D,plane_D,plane_E,plane_E,ramp_left hr];poly_close) u
  simpa only [plane_D,plane_E,ramp_left hr,sub_zero,one_mul,zero_mul,
    add_zero,mul_neg] using hd

theorem plane_right {z : Params} (ht : regular z.1) (ho : 0 < orient G z)
    (hr : 2 ≤ z.1) (u : Params) :
    (plane G ε b z).first u = -(Real.sqrt (coeff ε b (Real.pi-z.1)) * tran G z.2 u) ∧
    (plane G ε b z).second u = -(Real.sqrt (fSquared (Real.pi-z.1)) * vertical G z.2 u) := by
  have hm := Gauge9.reflected_regular ht
  have hd := (plane_good G ε b ht ho).diagonal (coeff_pos ε b hm) (fs_pos hm)
    (by intro v w; rw [energy_B,plane_D,plane_D,plane_E,plane_E,ramp_right hr];poly_close) u
  simpa only [plane_D,plane_E,ramp_right hr,sub_self,one_mul,zero_mul,zero_sub,
    zero_add,mul_neg] using hd

end Twisted.Metric10

/-! The chosen linear map in the actual regular chart. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open PureTrace (V dot)

theorem tangent_axes (a p : ℝ) (q : Label) (v : Params) (h : q.val ⬝ᵥ v.2 = 0) :
    ∃ d r s : ℝ, v = v.1 • ((1:ℝ),(0:X)) + d • ((0:ℝ),field a p q.val) +
      r • ((0:ℝ),generatorI q.val) + s • ((0:ℝ),Gauge9.generatorJ q.val) := by
  let d := (v.2 ⬝ᵥ generator q.val)/(field a p q.val ⬝ᵥ generator q.val)
  let w := v.2 - d • field a p q.val
  have hK : w ⬝ᵥ generator q.val = 0 := by
    unfold w
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (dot_K_pos a p q).ne').symm
  have hq : w ⬝ᵥ q.val = 0 := by
    simp [w,sub_dotProduct,smul_dotProduct,field_tangent,dotProduct_comm v.2 q.val,h]
  have hW : w = (w ⬝ᵥ generatorI q.val) • generatorI q.val +
      (w ⬝ᵥ Gauge9.generatorJ q.val) • Gauge9.generatorJ q.val := by
    calc
      _ = (∑ i, q.val i ^ 2) • w - (w ⬝ᵥ generator q.val) • generator q.val -
          (w ⬝ᵥ q.val) • q.val := by simp [hq,hK,q.property]
      _ = _ := by
        funext i
        fin_cases i <;> simp [dotProduct,Fin.sum_univ_succ,generatorI,Gauge9.generatorJ] <;> poly_close
  refine ⟨d,w ⬝ᵥ generatorI q.val,w ⬝ᵥ Gauge9.generatorJ q.val,Prod.ext ?_ ?_⟩
  · simp
  · simp only [Prod.snd_add,Prod.smul_snd,smul_zero,zero_add,add_assoc,← hW]
    exact (add_sub_cancel _ _).symm

variable {a p : ℝ} (G : Gluing a p) (ε b : ℝ)

def coform (z : Params) : Params →ₗ[ℝ] V where
  toFun u := ![u.1,(plane G ε b z).first u,(plane G ε b z).second u,Mix.K a p z u]
  map_add' u v := by funext i; fin_cases i <;> simp
  map_smul' r u := by funext i; fin_cases i <;> simp

theorem coform_norm (ha : 0 < a) {t : ℝ} (ht : regular t) (q : Label)
    (ho : 0 < orient G (t,q.val)) (u : Params) (hu : q.val ⬝ᵥ u.2 = 0) :
    dot (coform G ε b (t,q.val) u) (coform G ε b (t,q.val) u) =
      forms G ε b (t,q.val) u u := by
  let M := plane G ε b (t,q.val)
  have hg : M.Good := plane_good G ε b ht ho
  have hT (v : Params) : M.B (1,0) v = 0 := by
    unfold M
    rw [plane_B,forms_T]
    simp [alpha,radialZ]
  have hX (v : Params) : M.B (0,field a p q.val) v = 0 := by
    unfold M
    rw [plane_B,forms_X ha,alpha_field ha]
    simp
  have h : M.first u ^ 2 + M.second u ^ 2 = M.B u u := by
    apply hg.split
    obtain ⟨d,r,s,h⟩ := tangent_axes a p q u hu
    refine ⟨r,s,fun v => ?_⟩
    rw [h]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hT,hX,mul_zero,zero_add]
    rfl
  change M.first u ^ 2 + M.second u ^ 2 = (plane G ε b (t,q.val)).B u u at h
  rw [plane_B] at h
  change u.1 * u.1 + M.first u * M.first u + M.second u * M.second u +
    alpha a p q.val u.2 * alpha a p q.val u.2 = _
  linear_combination h

def regBasis (A : ℝ → Label ≃ Label) (c : Chart) (x : X) : X →ₗ[ℝ] V :=
  (coform G ε b (inverseMap A c x)).comp (fderiv ℝ (inverseMap A c) x).toLinearMap

theorem regBasis_metric (ha : 0 < a) {A : ℝ → Label ≃ Label} (hi : SmoothInverse A)
    (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (ho : 0 < orient G (inverseMap A c x))
    (u v : X) : dot (regBasis G ε b A c x u) (regBasis G ε b A c x v) =
      eval (metric G A ε b) c x u v := by
  refine pair_metric (symmetric G A ε b c x) ?_ u v
  intro t
  obtain ⟨s,hs,hd,_⟩ := read_path hi c hw t
  rw [eval_regular G A ε b c hw]
  simp only [regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    inverseMap_eq A c hw,← hs] at ho ⊢
  exact coform_norm G ε b ha (time_regular c hw) (s 0) ho _ (path_tangent hd)

end Twisted.Metric10

/-! A positive determinant for every label and every mixing time,
    uniformly for all sufficiently large indices. -/
namespace Twisted.Metric10
open Pass Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul

def blendD (s : ℝ) (x : Pass.Six) := -((1-s)*x.2.2.2.1 + s*x.2.2.2.2.1)
def blendE (s : ℝ) (x : Pass.Six) := (1-s)*x.2.2.1 - s*x.2.2.2.2.2

def blendDet (s r : ℝ) (x y : Pass.Six) := blendD s x * blendE r y - blendD s y * blendE r x

theorem det_pos {x y : Pass.Six} (h₀ : 0 < blendDet 0 0 x y)
    (h₁ : 0 < blendDet 1 0 x y) (h₂ : 0 < blendDet 0 1 x y)
    (h₃ : 0 < blendDet 1 1 x y) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    0 < blendDet s s x y := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (1-s)*a+s*b := by
    rcases hs.eq_or_lt with h | h
    · simpa [← h] using ha
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) ha.le) (mul_pos h hb)
  convert h _ _ (h _ _ h₀ h₁) (h _ _ h₂ h₃) using 1
  unfold blendDet blendD blendE
  poly_close

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

theorem six_limit (q : Label) (i : Idx) :
    Tendsto (fun z : ℕ × Label => sixAt Y z.1 i (0,z.2.val)) (atTop ×ˢ 𝓝 q)
      (𝓝 (sixUnit i)) := by
  have hz := moving_tangent (t:=0) q 0 0
  have hs (z : ℕ × Label) : ∃ p : Label, (tangentAt 0 0 (0,z.2.val)).1.1.2 = p.val := ⟨z.2,rfl⟩
  have hx := (six_moves Y tendsto_fst hz hs i).tends.fst_nhds.fst_nhds
  rw [← sixBase_eq Y 0 q i]
  exact hx

def axesDet (s r : ℝ) (n : ℕ) (q : Label) :=
  blendDet s r (sixAt Y n 2 (0,q.val)) (sixAt Y n 3 (0,q.val))

theorem axesDet_pos (s r : ℝ) :
    ∀ᶠ n in atTop, ∀ q : Label, 0 < axesDet Y s r n q := by
  apply eventually_all_labels
  intro q
  have hc : Continuous (fun z : Pass.Six × Pass.Six => blendDet s r z.1 z.2) := by
    unfold blendDet blendD blendE; fun_prop
  have hl := (hc.tendsto _).comp ((six_limit Y q 2).prodMk_nhds (six_limit Y q 3))
  have h : 0 < blendDet s r (sixUnit 2) (sixUnit 3) := by
    simp [blendDet,blendD,blendE,sixUnit,unitFrame]
  exact hl.eventually (lt_mem_nhds h)

theorem axesDet_eq (n : ℕ) (q : Label) (t : ℝ) :
    orient ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val) =
      axesDet Y (ramp t) (ramp t) n q := by
  simp only [axesDet,blendDet,blendD,blendE,sixAt,six,evalSix,
    show velocity 2 (0,q.val) = frameVelocity q 2 from rfl,
    show velocity 3 (0,q.val) = frameVelocity q 3 from rfl,
    rightMap_eq,rightMap_deriv,orient,Plane.det,plane_D,plane_E,
    gamma,tran,vertical,forward,Mix.J_apply,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,vert,Gluing.restrict]
  rfl

theorem orient_eventual : ∀ᶠ n in atTop, ∀ t : ℝ, ∀ q : Label,
    0 < orient ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val) := by
  filter_upwards [axesDet_pos Y 0 0,axesDet_pos Y 1 0,axesDet_pos Y 0 1,
    axesDet_pos Y 1 1] with n h₀ h₁ h₂ h₃ t q
  rw [axesDet_eq]
  exact det_pos (h₀ q) (h₁ q) (h₂ q) (h₃ q) _ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

end Twisted.Metric10

/-! Stability of the two moving orthonormal coordinates at a diagonal limit. -/
namespace Twisted.Metric10.Plane
open Hopf Glide Hopf.AngularCharts Filter Topology

variable {ι : Type*} {l : Filter ι} {M : ι → Plane} {a b : ℝ}

structure Converges (l : Filter ι) (M : ι → Plane) (a b : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  d₁ : Tendsto (fun z => (M z).D (M z).I) l (𝓝 1)
  d₂ : Tendsto (fun z => (M z).D (M z).J) l (𝓝 0)
  e₁ : Tendsto (fun z => (M z).E (M z).I) l (𝓝 0)
  e₂ : Tendsto (fun z => (M z).E (M z).J) l (𝓝 1)
  ii : Tendsto (fun z => (M z).B (M z).I (M z).I) l (𝓝 (a^2))
  ij : Tendsto (fun z => (M z).B (M z).I (M z).J) l (𝓝 0)
  ji : Tendsto (fun z => (M z).B (M z).J (M z).I) l (𝓝 0)
  jj : Tendsto (fun z => (M z).B (M z).J (M z).J) l (𝓝 (b^2))

namespace Converges
variable (h : Converges l M a b)
include h

theorem Ux {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 x))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 y)) :
    Tendsto (fun z => (M z).B (M z).U (v z)) l (𝓝 x) := by
  simp only [U,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [one_mul,zero_mul,sub_zero] using (h.e₂.mul hx).sub (h.e₁.mul hy)

theorem Vx {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 x))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 y)) :
    Tendsto (fun z => (M z).B (M z).V (v z)) l (𝓝 y) := by
  simp only [V,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [one_mul,zero_mul,sub_zero] using (h.d₁.mul hy).sub (h.d₂.mul hx)

theorem UU : Tendsto (fun z => (M z).B (M z).U (M z).U) l (𝓝 (a^2)) := by
  apply h.Ux (y:=0)
  · simp only [U,map_sub,map_smul,smul_eq_mul]
    simpa using (h.e₂.mul h.ii).sub (h.e₁.mul h.ij)
  · simp only [U,map_sub,map_smul,smul_eq_mul]
    simpa using (h.e₂.mul h.ji).sub (h.e₁.mul h.jj)

theorem UV : Tendsto (fun z => (M z).B (M z).U (M z).V) l (𝓝 0) := by
  apply h.Ux (y:=b^2)
  · simp only [V,map_sub,map_smul,smul_eq_mul]
    simpa using (h.d₁.mul h.ij).sub (h.d₂.mul h.ii)
  · simp only [V,map_sub,map_smul,smul_eq_mul]
    simpa using (h.d₁.mul h.jj).sub (h.d₂.mul h.ji)

theorem ratio : Tendsto (fun z => (M z).along) l (𝓝 0) := by
  simpa only [along,zero_div] using h.UV.div h.UU (pow_ne_zero _ h.ha.ne')

theorem Zx {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 x))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 y)) :
    Tendsto (fun z => (M z).B (M z).Z (v z)) l (𝓝 y) := by
  simp only [Z,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [zero_mul,sub_zero] using (h.Vx hx hy).sub (h.ratio.mul (h.Ux hx hy))

theorem ZZ : Tendsto (fun z => (M z).B (M z).Z (M z).Z) l (𝓝 (b^2)) := by
  apply h.Zx (x:=0)
  · simp only [Z,U,V,map_sub,map_smul,smul_eq_mul]
    simpa using ((h.d₁.mul h.ij).sub (h.d₂.mul h.ii)).sub
      (h.ratio.mul ((h.e₂.mul h.ii).sub (h.e₁.mul h.ij)))
  · simp only [Z,U,V,map_sub,map_smul,smul_eq_mul]
    simpa using ((h.d₁.mul h.jj).sub (h.d₂.mul h.ji)).sub
      (h.ratio.mul ((h.e₂.mul h.ji).sub (h.e₁.mul h.jj)))

theorem coordinates {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 (a^2*x)))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 (b^2*y))) :
    Tendsto (fun z => (M z).first (v z)) l (𝓝 (a*x)) ∧
    Tendsto (fun z => (M z).second (v z)) l (𝓝 (b*y)) := by
  have ha := h.UU.sqrt
  have hb := h.ZZ.sqrt
  rw [Real.sqrt_sq h.ha.le] at ha
  rw [Real.sqrt_sq h.hb.le] at hb
  have h₁ := (ha.inv₀ h.ha.ne').mul (h.Ux hx hy)
  have h₂ := (hb.inv₀ h.hb.ne').mul (h.Zx hx hy)
  have hh (r x : ℝ) (hp : 0 < r) : r⁻¹ * (r^2*x) = r*x := by field_simp
  rw [hh _ _ h.ha] at h₁
  rw [hh _ _ h.hb] at h₂
  exact ⟨h₁,h₂⟩

end Converges
end Twisted.Metric10.Plane

/-! At every regular time the chosen frame tends to the four
    normalized axes of the round cylinder, locally in the label. -/
namespace Twisted.Metric10
open Pass Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Geo.Koszul PolarCalculation
variable {u ρ B t : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε b : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hb : ∀ n, 0 < b n)
    (hb₀ : Tendsto b atTop (𝓝 0)) (ht : regular t) (q : Label)

def current (ε b : ℕ → ℝ) (t : ℝ) (z : ℕ × Label) : Plane :=
  plane ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1)) (ε z.1) (b z.1) (t,z.2.val)

theorem D_current (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) (z : ℕ × Label) :
    (current Y ε b t z).D (frameVelocity z.2 i) =
      blendD (ramp t) (sixAt Y z.1 i (0,z.2.val)) := by
  simp only [current,plane_D,blendD,sixAt,six,evalSix,
    show Pass.velocity i (0,z.2.val) = frameVelocity z.2 i from rfl,
    rightMap_eq,rightMap_deriv,gamma,tran,forward,Mix.J_apply,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,vert,Gluing.restrict]
  rfl

theorem E_current (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) (z : ℕ × Label) :
    (current Y ε b t z).E (frameVelocity z.2 i) =
      blendE (ramp t) (sixAt Y z.1 i (0,z.2.val)) := by
  simp only [current,plane_E,blendE,sixAt,six,evalSix,
    show Pass.velocity i (0,z.2.val) = frameVelocity z.2 i from rfl,
    rightMap_eq,rightMap_deriv,vertical,forward,Mix.J_apply,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,Gluing.restrict]
  rfl

theorem D_limit (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Label => (current Y ε b t z).D (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (unitFrame i).i) := by
  have hc : Continuous (blendD (ramp t)) := by unfold blendD; fun_prop
  have hl := (hc.tendsto _).comp (six_limit Y q i)
  have he : blendD (ramp t) (sixUnit i) = (unitFrame i).i := by unfold blendD sixUnit; dsimp; ring
  simp only [D_current,← he]
  exact hl

theorem E_limit (ε b : ℕ → ℝ) (t : ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Label => (current Y ε b t z).E (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (unitFrame i).j) := by
  have hc : Continuous (blendE (ramp t)) := by unfold blendE; fun_prop
  have hl := (hc.tendsto _).comp (six_limit Y q i)
  have he : blendE (ramp t) (sixUnit i) = (unitFrame i).j := by unfold blendE sixUnit; dsimp; ring
  simp only [E_current,← he]
  exact hl

include he hb hb₀ ht in
theorem B_limit (i j : Idx) :
    Tendsto (fun z : ℕ × Label => (current Y ε b t z).B (frameVelocity z.2 i) (frameVelocity z.2 j))
      (atTop ×ˢ 𝓝 q) (𝓝 (atR ht q (back i j) -
        (unitFrame i).dt * (unitFrame j).dt - (unitFrame i).k * (unitFrame j).k)) := by
  have hl := (metric_scalar Y he hb hb₀ ht q i j).val
  unfold Pass.Converges at hl
  have h := (hl.sub ((six_limit Y q i).fst_nhds.mul (six_limit Y q j).fst_nhds)).sub
    ((six_limit Y q i).snd_nhds.fst_nhds.mul (six_limit Y q j).snd_nhds.fst_nhds)
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [metricField_eq]
  rfl

include he hb hb₀ ht in
theorem I_limit (i : Idx) :
    Tendsto (fun z : ℕ × Label =>
      (current Y ε b t z).B (current Y ε b t z).I (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (f₁ t ^ 2 * (unitFrame i).i)) := by
  have h := B_limit Y he hb hb₀ ht q 2 i
  have h' : atR ht q (back 2 i) - (unitFrame 2).dt * (unitFrame i).dt -
      (unitFrame 2).k * (unitFrame i).k = f₁ t ^ 2 * (unitFrame i).i := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ ht in
theorem J_limit (i : Idx) :
    Tendsto (fun z : ℕ × Label =>
      (current Y ε b t z).B (current Y ε b t z).J (frameVelocity z.2 i))
      (atTop ×ˢ 𝓝 q) (𝓝 (f₂ t ^ 2 * (unitFrame i).j)) := by
  have h := B_limit Y he hb hb₀ ht q 3 i
  have h' : atR ht q (back 3 i) - (unitFrame 3).dt * (unitFrame i).dt -
      (unitFrame 3).k * (unitFrame i).k = f₂ t ^ 2 * (unitFrame i).j := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ ht in
theorem current_limit :
    Plane.Converges (atTop ×ˢ 𝓝 q) (current Y ε b t) (f₁ t) (f₂ t) := by
  have h₁ := I_limit Y he hb hb₀ ht q 2
  have h₂ := I_limit Y he hb hb₀ ht q 3
  have h₃ := J_limit Y he hb hb₀ ht q 2
  have h₄ := J_limit Y he hb hb₀ ht q 3
  simp [unitFrame] at h₁ h₂ h₃ h₄
  exact ⟨f₁_pos ht,f₂_pos ht,D_limit Y q ε b t 2,D_limit Y q ε b t 3,
    E_limit Y q ε b t 2,E_limit Y q ε b t 3,h₁,h₂,h₃,h₄⟩

include he hb hb₀ ht in
theorem coform_limit (i : Idx) :
    Tendsto (fun z : ℕ × Label => coform ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1))
      (ε z.1) (b z.1) (t,z.2.val) (frameVelocity z.2 i)) (atTop ×ˢ 𝓝 q)
      (𝓝 ![(unitFrame i).dt, f₁ t * (unitFrame i).i, f₂ t * (unitFrame i).j,(unitFrame i).k]) := by
  obtain ⟨h₁,h₂⟩ := (current_limit Y he hb hb₀ ht q).coordinates
    (I_limit Y he hb hb₀ ht q i) (J_limit Y he hb hb₀ ht q i)
  refine tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact (six_limit Y q i).fst_nhds
  · exact h₁
  · exact h₂
  · exact (six_limit Y q i).snd_nhds.fst_nhds

end Twisted.Metric10

/-! Interior sample limits on the chosen family. The only hypothesis involving
the curvature calculation is the pointwise identity for the probe in its
own coframe. No convergence of curvatures or of graph coefficients is assumed. -/
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Weighted Filter Topology

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def chosenAxes (ε r : ℕ → ℝ) (t : ℝ) (z : ℕ × Label) (i : Idx) : PointVec :=
  Metric10.coform ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1))
    (ε z.1) (r z.1) (t,z.2.val) (frameVelocity z.2 i)

end Twisted.Pass

namespace Twisted.Schedule.Spin.Adaptive.Active
open Geo Geo.Koszul Weighted Filter Topology Pass LabelExtension
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)

def ReadsChosen : Prop :=
  ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ᶠ z : ℕ × Label in atTop ×ˢ 𝓝 q,
    e.Reads he hr P z.1 t ht z.2 (coLinear (chosenAxes Y ε r t z))

theorem matches_of_reads (hr₀ : Tendsto r atTop (𝓝 0)) (hm : e.ReadsChosen he hr P) :
    e.Matches he hr P :=
  e.matches_of_coframe he hr P (chosenAxes Y ε r)
    (fun _ ht q i => Metric10.coform_limit Y he hr hr₀ ht q i) hm

end Twisted.Schedule.Spin.Adaptive.Active

set_option synthInstance.maxSize 2048
namespace Twisted.Schedule.Spin.Adaptive.Active
open Atlas Glide LeafChart Weighted Pass LabelExtension Filter Topology
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (P : ℕ → Probe.Domain → Probe)
local notation "D" => (datum e (e.tensors ε r P))

include he hr in
theorem local_readout (n : ℕ) (hk : 0 < κ)
    (F : Cover (D n) κ C R (P n)) (hs : Probe.Regular (P n))
    (c : Chart) (x : Triple) (hx : x ∈ unitFrames (D n).g c) (hw : Atlas.w x.1 ≠ 0)
    (hz : frameSection (D n).g (e.first n) 0 c x 0 ≤ 0) :
    Nonempty (Probe.Readout (D n) κ C c x) := by
  let ha := sq_pos_of_pos (Y.x n).hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  have ha' := angular ha (amplitude n) hf hi
  have ht := Hopf.time_regular c hw
  let q := Hopf.AngularCharts.inverseLabel (e.A n) c x.1 hw
  have hp := (ha'.cover c hw).2
  obtain ⟨L,hL,hV⟩ := F.local_exists ha' hi hs c x hw
  obtain ⟨B,_,_,_,h₁,h₂⟩ := L.frame.self_of_nhds hx.1
  have hg := e.background_metric n (he n) (hr n)
  have hu := LeafChart.unique ha hf hi ((Y.x n).tiltData (bound Y n)) (ε n) (r n)
    ht hg (u:=x.2.1) (v:=x.2.2) hp B hk L.pos h₁ h₂ hx hz
  exact ⟨⟨L,Hopf.time c x.1,q,ht,hp,hL.trans (hu.quadratic hg (e.variation n)).symm,
    hV.symm,LeafChart.variation ha hf hi ((Y.x n).tiltData (bound Y n))
      (ε n) (r n) ht hg hu⟩⟩

def geometry_from_cover (hε : ∀ n, 0 < ε n) (hb : ∀ n, 0 < r n)
    (n : ℕ) (hk : 0 < κ) (hc : 0 ≤ C)
    (F : Cover (D n) κ C R (P n)) (hs : Probe.Regular (P n)) : Geometry (D n) where
  model := e.background_model n (hε n) (hb n) _ rfl
  first := e.variation n
  band := e.band_variation n
  A := e.A n
  charts := angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  forward := (e.diffeo n).1
  backward := (e.diffeo n).2
  velocities := Glide.velocities (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2
  κ := κ
  M := C
  pos := hk
  nonneg := hc
  coframes := F.adapted (angular (sq_pos_of_pos Y.hu) (amplitude n) (e.diffeo n).1 (e.diffeo n).2)
  regular := Probe.regular_calculation hk (e.variation n) (e.local_readout hε hb P n hk F hs)
  smoothQ := hs.on_sphere

end Twisted.Schedule.Spin.Adaptive.Active

import FamMixTensor

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1750000

/-! Tangent and connection contributions in the smooth section at either
    core. Cartesian covectors absorb the singular factors before taking
    any derivatives. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
section
open RoundAtlas (B B_smooth B_eq B_zero r_sq radial_derivatives denom denom_pos)
open Pole (Pair)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

def spinC (a p : ℝ) (c : Chart) (x v : X) :=
  addSpin a p (Core.sectionValue c x) (Core.horizontal c x v)

/- Joint smoothness also gives smoothness at every fixed parameter. -/
namespace CoreRow

abbrev Param := ℝ × X

lemma spin_joint (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun t : Param => spinC a t.1 c t.2 v) := by
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c v
  have hm := contDiff_infty.mpr (smooth_m)
  have hz : ContDiff ℝ ∞ Glide.z := by unfold Glide.z; fun_prop
  have hy : ContDiff ℝ ∞ Glide.y := by unfold Glide.y; fun_prop
  have hq := contDiff_infty.mpr (quotient_smooth ha)
  have hc := contDiff_infty.mpr (cap_smooth a)
  have hp (p r : ℝ) : 1+p^2*cap a r ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _)
      (Real.smoothTransition.nonneg _))).ne'
  unfold spinC addSpin area
  simp only [axisPair,Matrix.cons_val_zero,Matrix.cons_val_one]
  fun_prop (disch := intro x; exact hp _ _)

lemma stretch_joint (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun t : Param => stretchTerm a t.1 c t.2 v) := by
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c v
  have hm := contDiff_infty.mpr (smooth_m)
  have hz : ContDiff ℝ ∞ Glide.z := by unfold Glide.z; fun_prop
  have hy : ContDiff ℝ ∞ Glide.y := by unfold Glide.y; fun_prop
  have hq := contDiff_infty.mpr (quotient_smooth ha)
  simp [stretchTerm,latitude,baseZ,dotProduct,Fin.sum_univ_succ,axisPair]
  fun_prop

end CoreRow

theorem spin_smooth (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => spinC a p c x v) :=
  (CoreRow.spin_joint ha c v).comp (f := fun x : X => (p,x))
    (contDiff_const.prodMk contDiff_id)

theorem stretch_smooth (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => stretchTerm a p c x v) :=
  (CoreRow.stretch_joint ha c v).comp (f := fun x : X => (p,x))
    (contDiff_const.prodMk contDiff_id)

def iB (c : Chart) (v x : X) := σ₁ (B c x) (fderiv ℝ (B c) x v)
def jB (c : Chart) (v x : X) := σ₂ (B c x) (fderiv ℝ (B c) x v)
def kB (c : Chart) (v x : X) := σ₃ (B c x) (fderiv ℝ (B c) x v)

theorem derivatives (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    let q := labelValue c x
    let u := (fderiv ℝ (ambientCoords c) x v).2
    let z := fiberSquare c x
    iB c v x = z*σ₁ q u ∧ jB c v x = z*σ₂ q u ∧ kB c v x = z*σ₃ q u := by
  dsimp only
  rw [iB,jB,kB,B_eq,(radial_derivatives c hw v).1,← r_sq c x]
  refine ⟨?_,?_,?_⟩ <;> simp [σ₁,σ₂,σ₃] <;> poly_close

theorem smooth_derivatives (c : Chart) (v : X) :
    ContDiff ℝ ∞ (iB c v) ∧ ContDiff ℝ ∞ (jB c v) ∧ ContDiff ℝ ∞ (kB c v) := by
  have hs := B_smooth c
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ (B c) x v) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))
  refine ⟨?_,?_,?_⟩
  · unfold iB σ₁; fun_prop
  · unfold jB σ₂; fun_prop
  · unfold kB σ₃; fun_prop

theorem section_values (a p : ℝ) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    let q := labelValue c x
    let u := (fderiv ℝ (ambientCoords c) x v).2
    let w := Core.tangent q u
    spinC a p c x v = addSpin a p q w ∧
      warp a p q w ⬝ᵥ warp a p q w = σ₃ q u ^ 2 + σ₂ q u ^ 2 + stretchTerm a p c x v := by
  have hq : labelValue c x = rotateI (Core.angle c x) (Core.sectionValue c x) :=
    congrArg Subtype.val (Core.label_spin c hw)
  have he : Core.tangent (labelValue c x) (fderiv ℝ (ambientCoords c) x v).2 =
      Pole.rotate (-(2*Core.angle c x)) (Core.horizontal c x v) := by
    rw [← Core.rotate_angular c hw v,Pole.rotate_add,neg_add_cancel,Pole.rotate_zero]
    rfl
  dsimp only
  constructor
  · rw [he,hq,spin_rotate]; rfl
  · have hn := warp_norm a p (label c x hw)
      (Core.tangent (labelValue c x) (fderiv ℝ (ambientCoords c) x v).2)
    change warp a p (labelValue c x) _ ⬝ᵥ warp a p (labelValue c x) _ =
      _ + latitude a p (labelValue c x) * (axisPair (labelValue c x) ⬝ᵥ _)^2 at hn
    rw [hn]
    congr 1
    · simp [Core.tangent,dotProduct,Fin.sum_univ_succ,sq]
    · rw [he,hq,latitude,z_I,axis_I,rot_inner]
      rfl

theorem profiles (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) :
    let t := chartDepth c x
    let z := fiberSquare c x
    fSquared t = z*(z+4) / denom z ∧ defect t = z^2 / denom z := by
  have ht := depth_reg c hw
  have hz : Gauge9.z (chartDepth c x) = fiberSquare c x := by
    simp [Gauge9.z,Hopf.ρ,chartDepth,Real.tan_arctan,Real.sq_sqrt (fiberSquare_nonneg c x)]
  have hr : fSquared (Real.pi - chartDepth c x) = Gauge9.f₂sq (chartDepth c x) :=
    RoundAtlas.fSquared_eq (Gauge9.reflected_regular ht)
  have hd := denom_pos (fiberSquare_nonneg c x)
  dsimp only
  rw [RoundAtlas.fSquared_eq ht,Gauge9.f₁sq_eq ht,defect,hr,Gauge9.f₂sq_eq ht,hz]
  refine ⟨rfl,?_⟩
  change 1 - _ / denom _ = _
  field_simp
  unfold denom
  poly_close
end

/-! Closed Cartesian formula for the deformed metric near both cores. -/
section
open RoundAtlas (B B_zero denom denom_pos)
open Pole (Pair)
open FamCollar (χ)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

def rotBeta (G : Gluing a p) (A : ℝ → Label ≃ Label) (j : Bool) (v : Pair) (y : X) :=
  Pole.rotate (2*angle G A j y) (warp a p y v) 1

theorem rotBeta_smooth (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (j : Bool) (v : Pair) : ContDiff ℝ ∞ (rotBeta G A j v) := by
  have hw : ContDiff ℝ ∞ (fun y => warp a p y v) :=
    (warp_smooth ha p).comp (f:=fun y : X => (y,v)) (contDiff_id.prodMk contDiff_const)
  have hg := angle_smooth G hi j
  unfold rotBeta; simp only [Pole.rotate,Matrix.cons_val_one,Matrix.cons_val_zero]
  fun_prop

theorem rotBeta_lin (G : Gluing a p) (A : ℝ → Label ≃ Label) (j : Bool) (v : Pair) (y : X) :
    rotBeta G A j v y =
      rotBeta G A j Pole.axis y * v 0 + rotBeta G A j Pole.perp y * v 1 := by
  simp [rotBeta,Pole.rotate,warp,dotProduct,Fin.sum_univ_succ,Pole.axis,Pole.perp]
  poly_close

def flatPart (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) (v x : X) :=
  let L := rotBeta G A c.2 Pole.axis
  let R := rotBeta G A c.2 Pole.perp
  turn ε b (fun y => L y ^ 2) c x * kB c v x ^ 2 +
    2 * turn ε b (fun y => L y * R y) c x * kB c v x * jB c v x +
    turn ε b (fun y => R y ^ 2) c x * jB c v x ^ 2

theorem flatPart_smooth (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (flatPart G A ε b c v) := by
  have h := rotBeta_smooth ha G hi c.2 Pole.axis
  have k := rotBeta_smooth ha G hi c.2 Pole.perp
  obtain ⟨_,hj,hk⟩ := smooth_derivatives c v
  have ht (F : X → ℝ) (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (turn ε b F c) :=
    turn_smooth hε hb (fun _ => hf.contDiffAt) c
  exact (((ht _ (h.pow 2)).mul (hk.pow 2)).add
    (((contDiff_const.mul (ht _ (h.mul k))).mul hk).mul hj)).add
      ((ht _ (k.pow 2)).mul (hj.pow 2))

theorem flatPart_eq (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    let y := labelValue c x
    let u := (fderiv ℝ (ambientCoords c) x v).2
    flatPart G A ε b c v x =
      χ ε b (chartDepth c x) * (fiberSquare c x * rotBeta G A c.2 (Core.tangent y u) y)^2 := by
  obtain ⟨_,hj,hk⟩ := derivatives c hw v
  dsimp only
  rw [flatPart,hj,hk,rotBeta_lin G A c.2 (Core.tangent _ _)]
  simp only [turn,Core.tangent,Matrix.cons_val_zero,Matrix.cons_val_one]
  poly_close

def cart (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) (v x : X) :=
  let z := fiberSquare c x
  let w := spinC a p c x v
  eval RoundAtlas.extended c x v v + stretchTerm a p c x v +
    (z+4)/denom z * (z*w^2 - 2*iB c v x*w) +
    (jB c v x ^ 2 - flatPart G A ε b c v x) / denom z

theorem cart_smooth (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (cart G A ε b c v) := by
  have hz := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom; fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hw := spin_smooth ha p c v
  obtain ⟨hi',hj,_⟩ := smooth_derivatives c v
  exact (((RoundAtlas.length_smooth c v).add (stretch_smooth ha p c v)).add
    (((hz.add contDiff_const).div hd hn).mul ((hz.mul (hw.pow 2)).sub
      ((contDiff_const.mul hi').mul hw)))).add
        (((hj.pow 2).sub (flatPart_smooth ha G hi hε hb c v)).div hd hn)

theorem cart_core (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    eval (metric G A ε b) c x v v = cart G A ε b c v x := by
  have hy : fiberSquare c x = 0 := by simp [fiberSquare,hw]
  rw [eval_core _ _ _ _ _ hw]
  simp [cart,hy,flatPart,iB,jB,kB,B_zero c hw,σ₁,σ₂,σ₃]

theorem cart_regular (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (hl : chartDepth c x < 1) (v : X) :
    let y := labelValue c x
    let d := fderiv ℝ (ambientCoords c) x v
    let w := Core.tangent y d.2
    let H := warp a p y w
    let t := chartDepth c x
    cart G A ε b c v x = d.1^2 + H ⬝ᵥ H +
      fSquared t * (-σ₁ y d.2 + addSpin a p y w)^2 -
      defect t * χ ε b t * rotBeta G A c.2 w y ^2 := by
  obtain ⟨hi,hj,_⟩ := derivatives c hw v
  obtain ⟨hs,ht⟩ := section_values a p c hw v
  obtain ⟨hf,hg⟩ := profiles c hw
  have hd := depth_reg c hw
  have hb : Gauge9.f₂sq (chartDepth c x) = 1 - defect (chartDepth c x) := by
    have hr : fSquared (Real.pi - chartDepth c x) = Gauge9.f₂sq (chartDepth c x) :=
      RoundAtlas.fSquared_eq (Gauge9.reflected_regular hd)
    rw [defect,hr,sub_sub_cancel]
  dsimp only
  rw [ht,cart,flatPart_eq G A ε b c hw,hi,hj,hs,RoundAtlas.eval_regular _ hw,
    RoundAtlas.length_regular c hw hl,hb,← RoundAtlas.fSquared_eq hd,hf,hg]
  poly_close
end

/-! Exact identification of the regular metric with its Cartesian formula
    in a punctured neighborhood of each pole. -/

open FamCollar (χ)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

theorem end_label (he : Ends A G) (c : Chart) {x : X} (hw : Atlas.w x ≠ 0)
    (hl : chartDepth c x < 1/2) :
    A (time₀ c.2) (inverseLabel A c x hw) = label c x hw := by
  rw [turn_at he]
  rw [chartDepth_eq c hw] at hl
  have hd : A (time c x) (inverseLabel A c x hw) = label c x hw :=
    Equiv.apply_symm_apply _ _
  split at hl
  · next h =>
      rw [he.right _ (time_regular c hw) (by linarith)] at hd
      simp only [shift,l,Q,h,if_true]
      exact hd
  · next h =>
      rw [he.left _ (time_regular c hw) hl] at hd
      simp only [shift,l,Q,h]
      exact hd

theorem end_path (hi : SmoothInverse A) (he : Ends A G) (c : Chart)
    {x : X} (hw : Atlas.w x ≠ 0) (hl : chartDepth c x < 1/2) (v : X) :
    let u := fderiv ℝ (inverseMap A c) x v
    let w := fderiv ℝ (ambientCoords c) x v
    ∃ s : ℝ → Label, s 0 = inverseLabel A c x hw ∧
      HasDerivAt (fun t => (s t).val) u.2 0 ∧ u.1 = w.1 ∧
      A (time₀ c.2) (s 0) = label c x hw ∧ pushV G c.2 (s 0) u.2 = w.2 := by
  obtain ⟨s,hs,hd,hc⟩ := read_path hi c hw v
  refine ⟨s,hs,hd,?_,by rw [hs,end_label he c hw hl],?_⟩
  · have hD := ((coord_smooth c hw).differentiableAt (by simp)).hasFDerivAt.fst
    have hI := ((inverseMap_smooth hi c hw).differentiableAt (by simp)).hasFDerivAt.fst
    exact DFunLike.congr_fun (hI.unique hD) v
  let γ : ℝ → X := fun t => x + t • v
  have h0 : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hg := ((coord_smooth c (show Atlas.w (γ 0) ≠ 0 by rw [h0];exact hw)).differentiableAt
      (by simp)).hasFDerivAt.snd.comp_hasDerivAt 0 hγ
  rw [h0] at hg
  apply (push_path he c.2 hd).unique
  apply hg.congr_of_eventuallyEq
  have hx : chartDepth c (γ 0) < 1/2 := by rw [h0]; exact hl
  filter_upwards [hc,hγ.continuousAt.eventually
    ((depth_cont c).continuousAt.eventually (gt_mem_nhds hx))] with y hy hl'
  obtain ⟨hy,hh⟩ := hy
  rw [hh,end_label he c hy hl']
  rfl

theorem end_energy (hg : Strict G) (ε b : ℝ) (c : Chart)
    {x : X} (hw : Atlas.w x ≠ 0) (hl : chartDepth c x < 1/2)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0) :
    forms G ε b (time c x,(s 0).val) v v =
      energy a p ε b (chartDepth c x) (l G c.2) (Q G c.2 (s 0)) (v.1,dQ G c.2 (s 0) v.2) := by
  rw [split hg ε b (time c x) hs,chartDepth_eq c hw]
  rw [chartDepth_eq c hw] at hl
  split at hl
  · next h =>
      rw [ramp_right (by linarith [Real.pi_gt_three] : 2 ≤ time c x)]
      simp only [l,Q,dQ,h,if_true,sub_self,zero_mul,zero_add,one_mul]
  · next h =>
      rw [ramp_left (by linarith : time c x ≤ 1)]
      simp only [l,Q,dQ,h,sub_zero,one_mul,zero_mul,add_zero]
      rfl

theorem rotate_energy (he : Ends A G) (ε b t : ℝ) (j : Bool)
    {s : ℝ → Label} {v : Params} (hs : HasDerivAt (fun t => (s t).val) v.2 0) :
    let y := (A (time₀ j) (s 0)).val
    let w := pushV G j (s 0) v.2
    let z := Core.tangent y w
    let H := warp a p y z
    energy a p ε b t (l G j) (Q G j (s 0)) (v.1,dQ G j (s 0) v.2) =
      v.1^2 + H ⬝ᵥ H + fSquared t * (-σ₁ y w + addSpin a p y z)^2 -
        defect t * χ ε b t * rotBeta G A j z y ^2 := by
  obtain ⟨hα,hγ⟩ := push_forms he j hs
  dsimp only
  rw [energy,hγ,rotBeta,angle_eq,hα,rot_inner,Pole.rotate_add,add_neg_cancel,Pole.rotate_zero]
  simp [dotProduct,Fin.sum_univ_succ,coeff]
  poly_close

theorem cart_eq (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (ε b : ℝ) (c : Chart) {x : X} (hl : chartDepth c x < 1/2) (v : X) :
    eval (metric G A ε b) c x v v = cart G A ε b c v x := by
  by_cases hw : Atlas.w x = 0
  · exact cart_core _ _ _ _ _ hw _
  obtain ⟨s,hs,hd,h1,h2,h3⟩ := end_path hi he c hw hl v
  rw [eval_regular _ _ _ _ c hw,inverseMap_eq A c hw,← hs,
    end_energy hg ε b c hw hl (s:=s) hd,rotate_energy he ε b _ c.2 (s:=s) hd,
    cart_regular G A ε b c hw (by linarith) v]
  rw [h1,h2,h3]
  rfl
end Twisted.Metric10

/-! Construction of the smooth nonround background. The assignments
    in the model record use the deformed coframe and the spin label
    read back through the selected twisted atlas. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide Filter Topology Background

variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}
variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
    (he : Ends A G) (hg : Strict G) (hε : 0 < ε) (hb : 0 < b)

include ha hi he hg hε hb in
theorem length_smooth (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => eval (metric G A ε b) c x v v) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hw : w x = 0
  · apply (cart_smooth ha G hi hε hb c v).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds
      (show chartDepth c x < 1/2 by rw [chartDepth_zero c hw]; norm_num))] with y hy
    exact cart_eq hi he hg ε b c hy v
  · unfold eval
    refine ContDiffAt.sum ?_
    intro i _
    refine ContDiffAt.sum ?_
    intro j _
    exact ((contDiffAt_infty.mpr (regular_smooth ha G hi hε hb c hw i j)).mul
      contDiffAt_const).mul contDiffAt_const

include ha hi he hg hε hb in
theorem variation : Variation (metric G A ε b) := by
  have hs := polarize (symmetric G A ε b) (length_smooth ha hi he hg hε hb)
  refine ⟨fun c i j => contDiff_infty.mp (hs c i j),symmetric G A ε b,
    compatible_of_regular hs (Mix.pullback_compatible hi (forms G ε b)) ?_⟩
  intro c x hw v w
  rw [eval_regular _ _ _ _ c hw,Mix.eval_pullback A _ c hw]

include ha hf hi he hg hε hb in
theorem isMetric : Atlas.IsMetric (metric G A ε b) (Atlas.inverseField (metric G A ε b)) :=
  (variation ha hi he hg hε hb).toMetric (definite ha hf hi he hg ε b)

def model {D : Data} (N : ℕ) (hN : 2 ≤ N)
    (hD : D.g = metric G A ε b) (hC : D.b = Glide.cylinder ha p hf hi)
    (he' : Ends A G) (hg' : Strict G) (hε' : 0 < ε) (hb' : 0 < b) :
    Background.Model D where
  inv := inverseField (metric G A ε b)
  initial := by rw [hD]; exact isMetric ha hf hi he' hg' hε' hb'
  N := N
  large := hN
  latitudeCut := fun θ => cap a (Real.sin θ ^ 2)
  ψ := Profile.psi
  ε := ε
  width := b
  εpos := hε'
  width_pos := hb'
  mix := ramp
  component := fun t q v => G.components q (Glide.pull A t q v)
  metricFormula := by
    intro t q v ht
    rw [hD,hC,read ha G hf hi ε b ht q,forms_squared _ _ _ ht q]
  flatPair := by
    intro t q u v ht
    rw [hC]
    exact G.flatPair ha hf hi ht q u v

end Twisted.Metric10

/-! The background for the chosen data, with the original chart and
    first variation of FamGap.lean, for every positive flattening width. -/
namespace Twisted.Schedule.Spin.Adaptive.Active
open Glide Metric10
variable {u ρ B ε b : ℝ} {P : ℕ → ℝ → Prop} {Y : Adaptive u ρ B P}

def background (e : Y.Active) (n : ℕ) (ε b : ℝ) : Atlas.Tensor :=
  Metric10.metric ((Y.x n).tiltData (bound Y n)) (e.A n) ε b

theorem background_metric (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b) :
    Atlas.IsMetric (e.background n ε b) (Atlas.inverseField (e.background n ε b)) :=
  Metric10.isMetric (sq_pos_of_pos (Y.x n).hu) (e.diffeo n).1 (e.diffeo n).2
    ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (bound Y n)) hε hb

def background_model (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b)
    (T : Tensors) (hT : T.g n = e.background n ε b) :
    Background.Model (datum e T n) :=
  Metric10.model (G:=(Y.x n).tiltData (bound Y n))
    (sq_pos_of_pos (Y.x n).hu) (e.diffeo n).1 (e.diffeo n).2 (n+3) (by omega)
    hT rfl ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (bound Y n)) hε hb

end Twisted.Schedule.Spin.Adaptive.Active

/-! Equality of coordinate two-jets and its behavior under polarizing
    quadratic expressions, perturbing the metric and taking curvature. -/
namespace Twisted.Metric10
open Atlas Filter Topology

structure JetEq (x : X) (f g : X → ℝ) : Prop where
  left : ContDiff ℝ ∞ f
  right : ContDiff ℝ ∞ g
  eq : f x = g x
  d : ∀ i, partialD i f x = partialD i g x
  dd : ∀ i j, partialD j (partialD i f) x = partialD j (partialD i g) x

namespace JetEq
variable {x : X} {f g h k : X → ℝ}

private theorem pd_diff (h : ContDiff ℝ ∞ f) (i : I4) :
    Differentiable ℝ (partialD i f) :=
  ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const _)

private theorem pd_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : I4) (p : X) :
    partialD i (fun y => f y * g y) p =
      f p * partialD i g p + g p * partialD i f p := by
  unfold partialD
  rw [fderiv_fun_mul (hf p) (hg p)]
  rfl

private theorem pd_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : I4) (p : X) :
    partialD i (fun y => f y + g y) p = partialD i f p + partialD i g p := by
  unfold partialD
  rw [fderiv_fun_add (hf p) (hg p)]
  rfl

private theorem pd2_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : I4) (p : X) :
    partialD j (partialD i (fun y => f y * g y)) p =
      f p * partialD j (partialD i g) p + partialD i g p * partialD j f p +
      (g p * partialD j (partialD i f) p + partialD i f p * partialD j g p) := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  rw [funext (pd_mul df dg i),pd_add (df.fun_mul (pd_diff hg i)) (dg.fun_mul (pd_diff hf i)),
    pd_mul df (pd_diff hg i),pd_mul dg (pd_diff hf i)]

theorem refl (x : X) (hf : ContDiff ℝ ∞ f) : JetEq x f f :=
  ⟨hf,hf,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem add (a : JetEq x f g) (b : JetEq x h k) :
    JetEq x (fun y => f y + h y) (fun y => g y + k y) := by
  have df := a.left.differentiable (by simp)
  have dg := a.right.differentiable (by simp)
  have dh := b.left.differentiable (by simp)
  have dk := b.right.differentiable (by simp)
  refine ⟨a.left.add b.left,a.right.add b.right,by rw [a.eq,b.eq],?_,?_⟩
  · intro i
    rw [pd_add df dh,pd_add dg dk,a.d,b.d]
  · intro i j
    rw [funext (pd_add df dh i),funext (pd_add dg dk i),
      pd_add (pd_diff a.left i) (pd_diff b.left i),
      pd_add (pd_diff a.right i) (pd_diff b.right i),a.dd,b.dd]

theorem mul (a : JetEq x f g) (b : JetEq x h k) :
    JetEq x (fun y => f y * h y) (fun y => g y * k y) := by
  refine ⟨a.left.mul b.left,a.right.mul b.right,by rw [a.eq,b.eq],?_,?_⟩
  · intro i
    rw [pd_mul (a.left.differentiable (by simp)) (b.left.differentiable (by simp)),
      pd_mul (a.right.differentiable (by simp)) (b.right.differentiable (by simp)),
      a.eq,b.eq,a.d,b.d]
  · intro i j
    rw [pd2_mul a.left b.left,pd2_mul a.right b.right]
    simp only [a.eq,b.eq,a.d,b.d,a.dd,b.dd]

theorem sub (a : JetEq x f g) (b : JetEq x h k) :
    JetEq x (fun y => f y - h y) (fun y => g y - k y) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using
    a.add ((refl x (contDiff_const (c := (-1 : ℝ)))).mul b)

theorem congr (a : JetEq x f g) (hh : ContDiff ℝ ∞ h) (ha : h =ᶠ[𝓝 x] f) :
    JetEq x h g := by
  refine ⟨hh,a.right,ha.eq_of_nhds.trans a.eq,?_,?_⟩
  · intro i
    rw [← a.d,partialD,partialD,ha.fderiv_eq]
  · intro i j
    have hd : partialD i h =ᶠ[𝓝 x] partialD i f := by
      filter_upwards [ha.fderiv (𝕜 := ℝ)] with z hz
      rw [partialD,partialD,hz]
    rw [← a.dd]
    exact congrArg (fun d : X →L[ℝ] ℝ => d (Atlas.e j)) (hd.fderiv_eq (𝕜 := ℝ))

theorem triple (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hf₀ : f x = 0) (hg₀ : g x = 0) (hh₀ : h x = 0) :
    JetEq x (fun y => f y * g y * h y) (fun _ => 0) := by
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have dh := hh.differentiable (by simp)
  have dz (i : I4) : partialD i (fun _ => 0) = 0 := by
    funext u
    simp [partialD]
  refine ⟨(hf.mul hg).mul hh,contDiff_const,by rw [hf₀,zero_mul,zero_mul],?_,?_⟩
  · intro i
    rw [pd_mul (df.fun_mul dg) dh,dz]
    simp [hf₀,hh₀]
  · intro i j
    rw [pd2_mul (hf.mul hg) hh,dz]
    simp [pd_mul df dg,hf₀,hg₀,hh₀,Pi.zero_def,dz]
end JetEq

def Jets (g k : Atlas.Tensor) (c : Chart) (x : X) : Prop :=
  ∀ i j, JetEq x (fun y => g c y i j) (fun y => k c y i j)

namespace Jets
variable {g k : Atlas.Tensor} {c : Chart} {x : X}

theorem matrices (he : Jets g k c x) :
    g c x = k c x ∧ dg g c x = dg k c x ∧ ddg g c x = ddg k c x :=
  ⟨funext fun i => funext fun j => (he i j).eq,
    funext fun i => funext fun j => funext fun l => (he i j).d l,
    funext fun i => funext fun j => funext fun l => funext fun m => (he i j).dd l m⟩

theorem deform (he : Jets g k c x) {h r : Atlas.Tensor}
    (hh : Variation h) (hr : Variation r) (s : ℝ) :
    Jets (family g h r s) (family k h r s) c x := by
  intro i j
  exact ((he i j).add (JetEq.refl x (contDiff_const.mul
    (contDiff_infty.mpr (hh.smooth c i j))))).add (JetEq.refl x (contDiff_const.mul
    (contDiff_infty.mpr (hr.smooth c i j))))

theorem curvature_eq (he : Jets g k c x) :
    curvature g (inverseField g) c x = curvature k (inverseField k) c x := by
  obtain ⟨h,h₁,h₂⟩ := he.matrices
  have hi : inverseField g c x = inverseField k c x := by
    unfold inverseField matrixAt
    rw [h]
  funext i j l m
  simp only [curvature,contract,christoffel,h₂,h₁,hi]

theorem sectional_eq (he : Jets g k c x) (u v : X) :
    sectionalAt g (inverseField g) c x u v = sectionalAt k (inverseField k) c x u v := by
  simp only [sectionalAt,he.curvature_eq,areaSquared,eval,he.matrices.1]

theorem section_eq (he : Jets g k c x) {h r : Atlas.Tensor}
    (hh : Variation h) (hr : Variation r) (u v : X) :
    frameSection g h r c (x,u,v) = frameSection k h r c (x,u,v) :=
  funext fun s => (he.deform hh hr s).sectional_eq u v

end Jets
end Twisted.Metric10

/-! Cancellation of the cutoff term to second order at each core,
    with no dependence on the angular isotopy or the flattening width. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open RoundAtlas (B B_zero denom denom_pos)
open FamCollar (χ)

def connLength (a p : ℝ) (c : Chart) (v x : X) :=
  let z := fiberSquare c x
  let w := spinC a p c x v
  eval RoundAtlas.extended c x v v + stretchTerm a p c x v +
    (z+4)/denom z * (z*w^2 - 2*iB c v x*w) +
    jB c v x ^ 2 / denom z

/-- A chart expression for calculating all sectional curvatures at a core. -/
def conn (a p : ℝ) : Atlas.Tensor := fun c x i j =>
  let u := Atlas.e i
  let v := Atlas.e j
  (connLength a p c (frameMix u v 1 1) x - connLength a p c u x - connLength a p c v x) / 2

variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

theorem flatPart_jet (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    JetEq x (flatPart G A ε b c v) (fun _ => 0) := by
  have h := rotBeta_smooth ha G hi c.2 Pole.axis
  have k := rotBeta_smooth ha G hi c.2 Pole.perp
  obtain ⟨_,hj,hk⟩ := smooth_derivatives c v
  have ht {F : X → ℝ} (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (turn ε b F c) :=
    turn_smooth hε hb (fun _ => hf.contDiffAt) c
  have hz (F : X → ℝ) : turn ε b F c x = 0 := by
    simp [turn,χ,Profile.extend,chartDepth_zero c hw]
  have hj₀ : jB c v x = 0 := by simp [jB,B_zero c hw,σ₂]
  have hk₀ : kB c v x = 0 := by simp [kB,B_zero c hw,σ₃]
  have hl := JetEq.triple (ht (h.pow 2)) hk hk (hz _) hk₀ hk₀
  have hm := JetEq.triple ((contDiff_const (c := (2:ℝ))).mul (ht (h.mul k))) hk hj
    (by simp [hz]) hk₀ hj₀
  have hr := JetEq.triple (ht (k.pow 2)) hj hj (hz _) hj₀ hj₀
  unfold flatPart
  simpa only [sq,mul_assoc,zero_add] using (hl.add hm).add hr

theorem length_jet (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    JetEq x (fun y => eval (metric G A ε b) c y v v) (connLength a p c v) := by
  have hz := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom; fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hw' := spin_smooth ha p c v
  obtain ⟨hi',hj,_⟩ := smooth_derivatives c v
  have hu := ((RoundAtlas.length_smooth c v).add (stretch_smooth ha p c v)).add
    (((hz.add (contDiff_const (c := (4:ℝ)))).div hd hn).mul ((hz.mul (hw'.pow 2)).sub
      (((contDiff_const (c := (2:ℝ))).mul hi').mul hw')))
  have hf := flatPart_jet ha G hi hε hb c hw v
  have hj' := ((JetEq.refl x (hj.pow 2)).sub hf).mul (JetEq.refl x (hd.inv hn))
  have hcart : JetEq x (cart G A ε b c v) (connLength a p c v) := by
    simpa only [cart,connLength,div_eq_mul_inv,sub_zero] using (JetEq.refl x hu).add hj'
  refine hcart.congr (length_smooth ha hi he hg hε hb c v) ?_
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds
      (show chartDepth c x < 1/2 by rw [chartDepth_zero c hw]; norm_num))] with y hy
  exact cart_eq hi he hg ε b c hy v

theorem core_jets (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0) :
    Jets (metric G A ε b) (conn a p) c x := by
  intro i j
  have l := length_jet ha hi he hg hε hb c hw
  let u := Atlas.e i
  let v := Atlas.e j
  let t := frameMix u v 1 1
  have hu := (((l t).sub (l u)).sub (l v)).mul (JetEq.refl x (contDiff_const (c := (2:ℝ)⁻¹)))
  have basis_eval (g : Atlas.Tensor) (y : X) (i j : I4) :
      eval g c y (Atlas.e i) (Atlas.e j) = g c y i j := by
    simp [eval,Atlas.e,mul_ite]
  have eq (y : X) : (eval (metric G A ε b) c y t t - eval (metric G A ε b) c y u u -
      eval (metric G A ε b) c y v v) * (2:ℝ)⁻¹ = metric G A ε b c y i j := by
    unfold t u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,
      symmetric G A ε b c y j i]
    poly_close
  simpa only [conn,div_eq_mul_inv,eq] using hu

theorem core_section (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0)
    {h r : Atlas.Tensor} (hh : Variation h) (hr : Variation r) (u v : X) :
    frameSection (metric G A ε b) h r c (x,u,v) = frameSection (conn a p) h r c (x,u,v) :=
  (core_jets ha hi he hg hε hb c hw).section_eq hh hr u v

end Twisted.Metric10

/-! Orthonormal coordinates for the actual metric at both cores.
    The first pair is normal, the second pair is the stretched coframe. -/
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open PureTrace (V dot)

theorem pair_metric {g : Atlas.Tensor} {c : Chart} {x : X} {L : X →ₗ[ℝ] V}
    (hs : ∀ i j, g c x i j = g c x j i)
    (hl : ∀ u, dot (L u) (L u) = eval g c x u u) (u v : X) :
    dot (L u) (L v) = eval g c x u v := by
  have he := hl (frameMix u v 1 1)
  have hv : frameMix u v 1 1 = u + v := by funext i; simp [frameMix]
  rw [eval_frameMix,eval_symm_at hs u v,hv,map_add,
    ← hl,← hl] at he
  unfold dot at he ⊢
  simp only [Pi.add_apply] at he
  linear_combination he/2

theorem horizontal_norm (c : Chart) (x v : X) :
    Core.horizontal c x v ⬝ᵥ Core.horizontal c x v = (v 0 ^ 2 + v 1 ^ 2) / Core.D c x ^ 4 := by
  have hr (p : X) (hw : Atlas.w p ≠ 0) : Core.horizontal c p v ⬝ᵥ Core.horizontal c p v =
      (v 0 ^ 2 + v 1 ^ 2) / Core.D c p ^ 4 := by
    rw [← Core.rotate_angular c hw,rot_inner,← RoundAtlas.base_length c hw v]
    change Core.tangent (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 ⬝ᵥ
      Core.tangent (labelValue c p) (fderiv ℝ (ambientCoords c) p v).2 = _
    simp [dotProduct,Fin.sum_univ_succ,Core.tangent,sq]
  by_cases hw : Atlas.w x = 0
  · let γ : ℝ → X := fun s => x + s • Atlas.e 2
    have hγ : Continuous γ := by unfold γ; fun_prop
    have ht : Tendsto γ (𝓝[≠] (0:ℝ)) (𝓝 x) := by
      have ht' := (hγ.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [γ] using ht'
    have ha := (Core.horizontal_smooth c v).continuous
    have hf : Continuous (fun p => Core.horizontal c p v ⬝ᵥ Core.horizontal c p v) := by
      simp [dotProduct,Fin.sum_univ_succ]
      fun_prop
    have hg : Continuous (fun p => (v 0 ^ 2 + v 1 ^ 2) / Core.D c p ^ 4) :=
      continuous_const.div ((Core.D_smooth c).continuous.pow 4)
        (fun p => pow_ne_zero _ (Core.D_pos c p).ne')
    apply tendsto_nhds_unique ((hf.continuousAt.tendsto.comp ht).congr' _)
      (hg.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply hr
    intro hh
    have h2 : x 2 = 0 := congrArg Complex.re hw
    have hx : (γ s) 2 = 0 := congrArg Complex.re hh
    exact hs (by simpa [γ,Atlas.e,h2] using hx)
  · exact hr x hw

def baseLinear (a p : ℝ) (c : Chart) (x : X) : X →ₗ[ℝ] Pole.Pair where
  toFun := Lift.horizontal a p c x
  map_add' u v := by
    have h : Core.horizontal c x (u+v) = Core.horizontal c x u + Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> poly_close
    simp only [Lift.horizontal,h,warp,dotProduct_add,mul_add,add_smul]
    abel
  map_smul' r v := by
    have h : Core.horizontal c x (r • v) = r • Core.horizontal c x v := by
      funext i
      fin_cases i <;> simp [Core.horizontal,Core.tangent,σ₃,σ₂] <;> poly_close
    simp only [Lift.horizontal,h,warp,dotProduct_smul,RingHom.id_apply,smul_add,
      smul_eq_mul,smul_smul,mul_left_comm r]

theorem baseLinear_norm (a p : ℝ) (c : Chart) (x v : X) :
    (baseLinear a p c x v 0)^2 + (baseLinear a p c x v 1)^2 =
      (v 0 ^ 2 + v 1 ^ 2) / Core.D c x ^ 4 + stretchTerm a p c x v := by
  have he := warp_norm a p (Core.sectionLabel c x) (Core.horizontal c x v)
  rw [horizontal_norm] at he
  have h : baseLinear a p c x v ⬝ᵥ baseLinear a p c x v = (v 0 ^ 2 + v 1 ^ 2) / Core.D c x ^ 4 + stretchTerm a p c x v := he
  simpa only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,Fin.succ_zero_eq_one,← sq] using h

def coreBasis (a p : ℝ) (c : Chart) (x : X) : X →ₗ[ℝ] V where
  toFun v := ![Real.sqrt (fiberScale c x) * v 2, Real.sqrt (fiberScale c x) * v 3,
    baseLinear a p c x v 0, baseLinear a p c x v 1]
  map_add' v w := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by funext i; fin_cases i <;> simp [mul_left_comm r]

theorem fiberScale_eq (c : Chart) (x : X) :
    fiberScale c x = 4 * RoundAtlas.vertical c x := by
  rw [fiberScale,RoundAtlas.vertical,Core.D_sq]
  split <;> simp [div_eq_mul_inv]

theorem coreBasis_normal (a p : ℝ) (c : Chart) (x v : X) :
    normalForm c x v v = (coreBasis a p c x v 0)^2 + (coreBasis a p c x v 1)^2 := by
  have hh : 0 ≤ fiberScale c x := by
    rw [fiberScale_eq]
    have hv := RoundAtlas.vertical_pos c x
    positivity
  simp [normalForm,coreBasis,sq]
  nlinarith only [congrArg (fun t => t * (v 2*v 2 + v 3*v 3)) (Real.sq_sqrt hh)]

theorem coreBasis_metric {a p : ℝ} (G : Gluing a p) (A : ℝ → Label ≃ Label)
    (ε b : ℝ) (c : Chart) {x : X} (hw : Atlas.w x = 0) (u v : X) :
    dot (coreBasis a p c x u) (coreBasis a p c x v) = eval (metric G A ε b) c x u v := by
  refine pair_metric (symmetric G A ε b c x) ?_ u v
  intro t
  have h := coreBasis_normal a p c x t
  rw [normalForm,fiberScale_eq] at h
  have h' : (coreBasis a p c x t 2)^2 + (coreBasis a p c x t 3)^2 = _ :=
    baseLinear_norm a p c x t
  rw [eval_core G A ε b c hw,RoundAtlas.eval_core c hw,dot]
  linear_combination h' - h

end Twisted.Metric10

/- Reflection of the two normal coordinates in each affine chart. -/
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted

def sign (i : I4) : ℝ := if i < 2 then 1 else -1

def flip : X →L[ℝ] X := LinearMap.toContinuousLinearMap
  { toFun := fun v i => sign i * v i
    map_add' := by intros;ext;simp [mul_add]
    map_smul' := by intros;ext;simp [mul_left_comm] }

lemma flip_apply (x : X) (i : I4) : flip x i = sign i*x i := rfl
lemma flip_sign (i : I4) : sign i * sign i = 1 := by unfold sign;split <;> norm_num
lemma flip_e (i : I4) : flip (Atlas.e i) = sign i • Atlas.e i := by
  ext j;by_cases hi : i=j <;> simp [flip_apply,Atlas.e,hi]

lemma flip_single (i : I4) : flip (Pi.single i 1) = sign i • (Pi.single i 1 : X) := by
  ext j;by_cases hi : j=i <;> simp [flip_apply,hi]

lemma flip_z (x : X) : Atlas.z (flip x) = Atlas.z x := by simp [Atlas.z,flip_apply,sign]

lemma flip_w (x : X) : Atlas.w (flip x) = - Atlas.w x := by
  apply Complex.ext <;> simp [Atlas.w,flip_apply,sign]

lemma flip_at_core {x : X} (hx : Atlas.w x=0) : flip x = x := by
  have h₂ : x 2=0 := congrArg Complex.re hx
  have h₃ : x 3=0 := congrArg Complex.im hx
  ext i;fin_cases i <;> simp [flip_apply,sign,h₂,h₃]

lemma flip_base (x : X) : Core.base (flip x) = Core.base x := by simp [Core.base,flip_z]

lemma flip_label (c : Chart) (x : X) : Core.sectionLabel c (flip x) = Core.sectionLabel c x := by
  unfold Core.sectionLabel
  congr 1
  exact flip_base x

lemma flip_sec (c : Chart) (x : X) : Core.sectionValue c (flip x) = Core.sectionValue c x :=
  congrArg Subtype.val (flip_label c x)

lemma flip_D (c : Chart) (x : X) : Core.D c (flip x) = Core.D c x := by rw [Core.D,flip_base];rfl

lemma flip_square (c : Chart) (x : X) : fiberSquare c (flip x) = fiberSquare c x := by
  simp [fiberSquare,flip_z,flip_w]

lemma flip_depth (c : Chart) (x : X) : chartDepth c (flip x) = chartDepth c x := by
  rw [chartDepth,flip_square];rfl

lemma flip_fiber (c : Chart) (x : X) : Core.fiber c (flip x) = -Core.fiber c x := by
  unfold Core.fiber
  split <;> simp [flip_w,flip_D,neg_div]

lemma flip_normal (c : Chart) (x : X) : Core.normal c (flip x) = -Core.normal c x := by
  ext i;fin_cases i <;> simp [Core.normal,flip_square,flip_fiber]

lemma flip_B (c : Chart) (x : X) : RoundAtlas.B c (flip x) = -RoundAtlas.B c x := by
  simp [RoundAtlas.B,flip_sec,flip_fiber,add_comm]

lemma flip_diff (f : X → X) (h : ContDiff ℝ ∞ f) (x v : X) :
    fderiv ℝ f (flip x) (flip v) = fderiv ℝ (f ∘ flip) x v := by
  rw [fderiv_comp x ((h.differentiable (by simp)) _) (flip.differentiable _),flip.fderiv]
  rfl

lemma flip_dB (c : Chart) (x v : X) :
    fderiv ℝ (RoundAtlas.B c) (flip x) (flip v) = -fderiv ℝ (RoundAtlas.B c) x v := by
  rw [flip_diff _ (RoundAtlas.B_smooth c),show (RoundAtlas.B c ∘ flip) = -RoundAtlas.B c from
    funext (flip_B c),fderiv_neg]
  rfl

lemma flip_horizontal (c : Chart) (x v : X) :
    Core.horizontal c (flip x) (flip v) = Core.horizontal c x v := by
  rw [Core.horizontal,flip_sec,flip_diff _ (Core.section_smooth c),
    show (Core.sectionValue c ∘ flip)=Core.sectionValue c from funext (flip_sec c)]
  rfl

/- Reflection fixes the background length to second order.
   The actual tangential end variation changes sign. -/

lemma flip_round (c : Chart) (x v : X) :
    RoundAtlas.cart c (flip x) (flip v) = RoundAtlas.cart c x v := by
  simp [RoundAtlas.cart,flip_dB,flip_B,flip_D,flip_square,σ₀,σ₂,flip_apply,sign]

lemma flip_round_length (c : Chart) {x : X} (hx : chartDepth c x < 1) (v : X) :
    eval RoundAtlas.extended c (flip x) (flip v) (flip v) = eval RoundAtlas.extended c x v v := by
  have eq {y : X} (hy : chartDepth c y < 1) (u : X) :
      eval RoundAtlas.extended c y u u = RoundAtlas.cart c y u := by
    by_cases h : Atlas.w y = 0
    · exact RoundAtlas.cart_core c h u
    · rw [RoundAtlas.eval_regular c h]
      exact RoundAtlas.cart_eq c h hy u
  rw [eq ((flip_depth c x).trans_lt hx),eq hx,flip_round]

lemma flip_conn (a p : ℝ) (c : Chart) {x : X} (hx : chartDepth c x < 1) (v : X) :
    connLength a p c (flip v) (flip x) = connLength a p c v x := by
  have hz : baseZ c (flip x) (flip v)=baseZ c x v := by
    simp [baseZ,flip_horizontal,flip_sec]
  simp [connLength,stretchTerm,spinC,flip_round_length c hx,flip_square,flip_horizontal,
    flip_sec,hz,iB,jB,flip_B,flip_dB,σ₁,σ₂]

def endTensor (c : Chart) := if c.2 then tensorPlus else tensorMinus

def tang (a p : ℝ) : Atlas.Tensor :=
  fun c x i j => Lift.cartesian a p (endTensor c) c x (Pi.single i 1) (Pi.single j 1)

lemma tang_zero (a p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0) (i j : I4) :
    tang a p c x i j = 0 := by simp [tang,Lift.cartesian,Core.normal_zero c hx]

lemma flip_tang (a p : ℝ) (c : Chart) (x : X) (i j : I4) :
    sign i * sign j * tang a p c (flip x) i j = - tang a p c x i j := by
  have he (i : I4) : sign i • Lift.horizontal a p c (flip x) (Pi.single i 1) =
      Lift.horizontal a p c x (Pi.single i 1) := by
    change _ • baseLinear a p c (flip x) _ = _
    rw [← map_smul,← flip_single]
    change Lift.horizontal a p c (flip x) (flip _) = _
    rw [Lift.horizontal,flip_sec,flip_horizontal]; rfl
  rw [tang,tang,Lift.cartesian,Lift.cartesian,flip_normal,flip_label]
  conv_rhs => rw [← he i,← he j]
  simp only [map_neg,map_smul,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul]
  poly_close

lemma tang_germ (a p : ℝ) (c : Chart) {x : X} (hx : Atlas.w x=0) :
    ∀ᶠ y in 𝓝 x, ∀ i j, Lift.tangential a p c y i j = tang a p c y i j := by
  filter_upwards [(depth_cont c).continuousAt.eventually
    (gt_mem_nhds (show chartDepth c x < 1/4 by rw [chartDepth_zero c hx]; norm_num))] with y hy i j
  exact Lift.local_eq a p c hy (Pi.single i 1) (Pi.single j 1)

/- Pullback of first and second jets through the constant reflection. -/

variable {x : X} {f k g : X → ℝ}

lemma pd_flip (hf : ContDiff ℝ ∞ f) (s : ℝ) (i : I4) (v : X) :
    partialD i (fun y => s * f (flip y)) v = s * sign i * partialD i f (flip v) := by
  have h := ((hf.differentiable (by simp)) (flip v)).hasFDerivAt.comp v (flip.hasFDerivAt)
  unfold partialD
  change fderiv ℝ (fun y => s * (f ∘ flip) y) v (Atlas.e i) = _
  rw [(h.const_mul s).fderiv]
  simp [flip_e,smul_eq_mul,mul_assoc]

lemma pd_cont (hf : ContDiff ℝ ∞ f) (i : I4) :
    ContDiff ℝ ∞ (partialD i f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=Atlas.e i))

lemma dd_flip (hf : ContDiff ℝ ∞ f) (s : ℝ) (i j : I4) (v : X) :
    partialD j (partialD i (fun y => s*f (flip y))) v =
      s * sign i * sign j * partialD j (partialD i f) (flip v) := by
  rw [funext (pd_flip hf s i),pd_flip (pd_cont hf i)]

lemma pull (hx : Atlas.w x=0) (a : JetEq x f g) (s : ℝ) :
    JetEq x (fun y => s*f (flip y)) (fun y => s*g (flip y)) := by
  refine ⟨contDiff_const.mul (a.left.comp flip.contDiff),
    contDiff_const.mul (a.right.comp flip.contDiff),by rw [flip_at_core hx,a.eq],?_,?_⟩
  · intro i
    rw [pd_flip a.left,pd_flip a.right,flip_at_core hx,a.d]
  · intro i j
    rw [dd_flip a.left,dd_flip a.right,flip_at_core hx,a.dd]

lemma joined (a : JetEq x f g) (b : JetEq x k g) : JetEq x f k :=
  ⟨a.left,b.left,a.eq.trans b.eq.symm,fun i => (a.d i).trans (b.d i).symm,
    fun i j => (a.dd i j).trans (b.dd i j).symm⟩

def reflT (g : Atlas.Tensor) : Atlas.Tensor :=
  fun c x i j => sign i * sign j * g c (flip x) i j

lemma reflected_length (g : Atlas.Tensor) (c : Chart) (x v : X) :
    eval (reflT g) c x v v = eval g c (flip x) (flip v) (flip v) := by
  simp only [eval,reflT,flip_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma reflected_sym {T : Atlas.Tensor} (c : Chart)
    (ht : ∀ x i j, T c x i j = T c x j i) (x : X) (i j : I4) :
    reflT T c x i j = reflT T c x j i := by rw [reflT,ht _ i j,reflT,mul_comm (sign i)]

lemma reflect_diag {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}
    (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) (hx : Atlas.w x = 0) (v : X) :
    JetEq x (fun y => eval (reflT (metric G A ε b)) c y v v)
      (fun y => eval (metric G A ε b) c y v v) := by
  have H := length_jet ha hi he hg hε hb c hx
  have h := pull hx (H (flip v)) 1
  simp only [one_mul] at h
  simp_rw [reflected_length]
  apply joined h
  refine (joined (H v) ((JetEq.refl x (H v).right).congr h.right ?_))
  filter_upwards [(depth_cont c).continuousAt.eventually
    (gt_mem_nhds (show chartDepth c x < 1 by rw [chartDepth_zero c hx]; norm_num))] with y hy
  exact flip_conn a p c hy v

lemma diagonal_jets {g k : Atlas.Tensor} (c : Chart)
    (sg : ∀ y i j, g c y i j = g c y j i) (sk : ∀ y i j, k c y i j = k c y j i)
    (h : ∀ v, JetEq x (fun y => eval g c y v v) (fun y => eval k c y v v)) :
    Jets g k c x := by
  intro i j
  let u := Atlas.e i
  let v := Atlas.e j
  let w := frameMix u v 1 1
  have basis_eval (T : Atlas.Tensor) (y : X) (i j : I4) :
      eval T c y (Atlas.e i) (Atlas.e j) = T c y i j := by simp [eval,Atlas.e,mul_ite]
  have eq (T : Atlas.Tensor) (hs : ∀ y i j, T c y i j = T c y j i) (y : X) :
      (eval T c y w w - eval T c y u u - eval T c y v v) * (2:ℝ)⁻¹ = T c y i j := by
    unfold w u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,hs y j i]
    poly_close
  have hu := (((h w).sub (h u)).sub (h v)).mul (JetEq.refl x (contDiff_const (c := (2:ℝ)⁻¹)))
  simpa only [eq g sg,eq k sk] using hu
end Twisted.Metric10.CoreRow

import FamRealMetricCorrection

/-! Closed Cartesian formula for the deformed metric near both cores. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open scoped ContDiff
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
  ring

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
  ring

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
  ring

end Twisted.Metric10
end


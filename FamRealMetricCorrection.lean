import FamRealMetricPositive

/-! Tangent and connection contributions in the smooth section at either
    core. Cartesian covectors absorb the singular factors before taking
    any derivatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open scoped ContDiff
open RoundAtlas (B B_smooth B_eq B_zero r_sq radial_derivatives denom denom_pos)
open Pole (Pair)
variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

def spinC (a p : ℝ) (c : Chart) (x v : X) :=
  addSpin a p (Core.sectionValue c x) (Core.horizontal c x v)

theorem spin_smooth (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => spinC a p c x v) := by
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c v
  have hm := contDiff_infty.mpr (smooth_m)
  have hz : ContDiff ℝ ∞ Glide.z := by unfold Glide.z; fun_prop
  have hy : ContDiff ℝ ∞ Glide.y := by unfold Glide.y; fun_prop
  have hq := contDiff_infty.mpr (quotient_smooth ha)
  have hc := contDiff_infty.mpr (cap_smooth a)
  have hp (r : ℝ) : 1+p^2*cap a r ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _)
      (Real.smoothTransition.nonneg _))).ne'
  unfold spinC addSpin area
  simp only [axisPair,Matrix.cons_val_zero,Matrix.cons_val_one]
  fun_prop (disch := intro x; exact hp _)

theorem stretch_smooth (ha : 0 < a) (p : ℝ) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (fun x => stretchTerm a p c x v) := by
  have he := Core.section_smooth c
  have hv := Core.horizontal_smooth c v
  have hm := contDiff_infty.mpr (smooth_m)
  have hz : ContDiff ℝ ∞ Glide.z := by unfold Glide.z; fun_prop
  have hy : ContDiff ℝ ∞ Glide.y := by unfold Glide.y; fun_prop
  have hq := contDiff_infty.mpr (quotient_smooth ha)
  simp [stretchTerm,latitude,baseZ,dotProduct,Fin.sum_univ_succ,axisPair]
  fun_prop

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
  refine ⟨?_,?_,?_⟩ <;> simp [σ₁,σ₂,σ₃] <;> ring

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
  ring
end Twisted.Metric10
end


import FamPolarRowsRay
/- Extract exactly one factor of chart depth from each smooth angular
covector. The remaining function is smooth in independent variables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open RoundAtlas (B B_smooth denom denom_pos)
open FamCollar (χ)

def invDepth (c : Chart) (x : X) := (2 * atanFactor (fiberSquare c x))⁻¹

lemma atan_pos (c : Chart) (x : X) : 0 < 2 * atanFactor (fiberSquare c x) := by
  rcases (fiberSquare_nonneg c x).eq_or_lt with he|he
  · rw [← he,atanFactor_zero]; norm_num
  have h := Real.sqrt_pos.mpr he
  have ht := Real.arctan_pos.mpr h
  rw [arctan_factor,Real.sq_sqrt he.le] at ht
  exact mul_pos (by norm_num) (pos_of_mul_pos_right ht h.le)

lemma invDepth_smooth (c : Chart) : ContDiff ℝ ∞ (invDepth c) :=
  (contDiff_const.mul ((contDiff_infty.mpr atanFactor_smooth).comp (fiberSquare_smooth c))).inv
    fun x => (atan_pos c x).ne'

lemma B_scale (c : Chart) (x : X) :
    B c x = chartDepth c x • (invDepth c x • labelValue c x) := by
  rw [smul_comm,← ray_eq,ray,invDepth,inv_smul_smul₀ (atan_pos c x).ne']

abbrev Args := X × ℝ × ℝ × X × ℝ
def inputs {a p : ℝ} (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ) (c : Chart)
    (x : X) : Args :=
  (x,p,angle G A c.2 (labelValue c x),labelValue c x,χ ε b (chartDepth c x))

def shiftBeta (a : ℝ) (v : Pole.Pair) (z : Args) :=
  Pole.rotate (2*z.2.2.1) (warp a z.2.1 z.2.2.2.1 v) 1

def Jscaled (c : Chart) (v : X) (z : Args) :=
  σ₂ (invDepth c z.1 • z.2.2.2.1) (fderiv ℝ (B c) z.1 v)
def Kscaled (c : Chart) (v : X) (z : Args) :=
  σ₃ (invDepth c z.1 • z.2.2.2.1) (fderiv ℝ (B c) z.1 v)

def remainder (a : ℝ) (c : Chart) (v : X) (z : Args) :=
  z.2.2.2.2 * (shiftBeta a Pole.axis z * Kscaled c v z +
    shiftBeta a Pole.perp z * Jscaled c v z)^2 / denom (fiberSquare c z.1)

lemma remainder_eq {a p : ℝ} (G : Gluing a p) (A : ℝ → Label ≃ Label) (ε b : ℝ)
    (c : Chart) (v x : X) :
    cart G A ε b c v x = connLength a p c v x -
      chartDepth c x ^ 2 * remainder a c v (inputs G A ε b c x) := by
  have hj : jB c v x = chartDepth c x * Jscaled c v (inputs G A ε b c x) := by
    rw [jB,B_scale c x]
    simp [Jscaled,inputs,σ₂]
    ring
  have hk : kB c v x = chartDepth c x * Kscaled c v (inputs G A ε b c x) := by
    rw [kB,B_scale c x]
    simp [Kscaled,inputs,σ₃]
    ring
  simp only [cart,connLength,flatPart,hj,hk,turn,rotBeta,remainder,shiftBeta,inputs]
  ring

lemma shiftBeta_smooth {a : ℝ} (ha : 0 < a) (v : Pole.Pair) :
    ContDiff ℝ ∞ (shiftBeta a v) := by
  have hz := contDiff_infty.mpr (quotient_smooth ha)
  unfold shiftBeta; simp [Pole.rotate,warp,axisPair,m,y,Glide.z,dotProduct,Fin.sum_univ_succ]
  fun_prop

lemma JK_smooth (c : Chart) (v : X) :
    ContDiff ℝ ∞ (Jscaled c v) ∧ ContDiff ℝ ∞ (Kscaled c v) := by
  have h : ContDiff ℝ ∞ (fun z : Args => fderiv ℝ (B c) z.1 v) :=
    (((B_smooth c).fderiv_right (m:=∞) (by simp)).comp contDiff_fst).clm_apply contDiff_const
  have hk := invDepth_smooth c
  constructor
  · unfold Jscaled σ₂;fun_prop
  · unfold Kscaled σ₃;fun_prop

lemma remainder_smooth {a : ℝ} (ha : 0 < a) (c : Chart) (v : X) :
    ContDiff ℝ ∞ (remainder a c v) := by
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by
    have h := fiberSquare_smooth c
    unfold denom;fun_prop
  obtain ⟨hJ,hK⟩ := JK_smooth c v
  exact (contDiff_snd.snd.snd.snd.mul ((((shiftBeta_smooth ha _).mul hK).add
    ((shiftBeta_smooth ha _).mul hJ)).pow 2)).div (hd.comp contDiff_fst)
      fun x => (denom_pos (fiberSquare_nonneg c x.1)).ne'

end Twisted.Metric10.PolarRows
end

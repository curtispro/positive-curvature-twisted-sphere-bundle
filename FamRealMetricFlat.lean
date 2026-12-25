import FamRealMetricHom

/-! Multiplication by the logarithmic cutoff makes an arbitrary smooth
    function of the spin label smooth in the physical affine charts.
    No Fourier truncation or uniform higher derivative bound is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Metric10
open Atlas Hopf Filter Topology
open scoped ContDiff
open RoundAtlas (B B_eq B_smooth r r_sq)
open FamCollar (χ)
def ray (c : Chart) (x : X) := (2 * atanFactor (fiberSquare c x)) • B c x

theorem ray_smooth (c : Chart) : ContDiff ℝ ∞ (ray c) :=
  (contDiff_const.mul ((contDiff_infty.mpr atanFactor_smooth).comp
    (fiberSquare_smooth c))).smul (B_smooth c)

theorem ray_eq (c : Chart) (x : X) : ray c x = chartDepth c x • labelValue c x := by
  rw [ray,B_eq,smul_smul,chartDepth,arctan_factor,Real.sq_sqrt (fiberSquare_nonneg c x)]
  rw [show Real.sqrt (fiberSquare c x) = r c x from rfl]
  ring_nf

theorem depth_cont (c : Chart) : Continuous (chartDepth c) := continuous_const.mul
  (Real.continuous_arctan.comp (Real.continuous_sqrt.comp (fiberSquare_smooth c).continuous))

theorem depth_reg (c : Chart) {x : X} (hw : w x ≠ 0) : regular (chartDepth c x) := by
  rw [chartDepth_eq c hw]
  split
  · exact Gauge9.reflected_regular (time_regular c hw)
  · exact time_regular c hw

theorem ray_length (c : Chart) {x : X} (hw : w x ≠ 0) :
    len (ray c x) = chartDepth c x ∧ dir (ray c x) = labelValue c x := by
  have h := (depth_reg c hw).1
  have hs : d (ray c x) = chartDepth c x ^ 2 := by
    have he : σ₀ (labelValue c x) (labelValue c x) = 1 := σ₀_unit (label c x hw)
    rw [d,ray_eq]
    linear_combination (norm:= (simp [σ₀]; ring)) chartDepth c x ^ 2 * he
  have hlen : len (ray c x) = chartDepth c x := by rw [len,hs,Real.sqrt_sq h.le]
  exact ⟨hlen,by rw [dir,hlen,ray_eq,inv_smul_smul₀ h.ne']⟩

def turn (ε b : ℝ) (F : X → ℝ) (c : Chart) (x : X) : ℝ :=
  χ ε b (chartDepth c x) * F (labelValue c x)

theorem tail_div {ε b t : ℝ} (hb : 0 < b) (ht : 0 < t) (j : ℕ) :
    Profile.tail ε b 0 1 t =
      Profile.tail ε b j 1 t / b^j * t^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih]
    simp only [Profile.tail,if_neg ht.not_ge]
    rw [Profile.tail_step ε hb ht j,pow_succ b,pow_succ t]
    field_simp

theorem depth_sq (c : Chart) : ContDiff ℝ ∞ (fun x => chartDepth c x ^ 2) := by
  apply contDiff_infty.mpr
  intro n
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact contDiffAt_atanSquare ((contDiff_infty.mp (fiberSquare_smooth c) n).contDiffAt)
    (Eventually.of_forall (fiberSquare_nonneg c))

theorem turn_smooth {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    {F : X → ℝ} (hf : Angular F) (c : Chart) : ContDiff ℝ ∞ (turn ε b F c) := by
  apply contDiff_infty.mpr
  intro n
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hw : w x = 0
  · have hg := Profile.psi_admissible.extend_germ (half_pos hε) (sq_pos_of_pos hb)
    have ha := (Profile.tail_smooth (half_pos hε) (sq_pos_of_pos hb) (n+1) 1).comp (depth_sq c)
    have hm : ContDiff ℝ n (hom (2*n) F) :=
      (hom_smooth (2*n) hf).of_le (by exact_mod_cast (show n ≤ 2*n by omega))
    have hu := ((contDiff_infty.mp ha n).div_const ((b^2)^(n+1))).mul
      (hm.comp (contDiff_infty.mp (ray_smooth c) n))
    apply hu.contDiffAt.congr_of_eventuallyEq
    have hz : Tendsto (fun y => chartDepth c y ^ 2) (𝓝 x) (𝓝 0) := by
      simpa [chartDepth_zero c hw] using (depth_sq c).continuous.continuousAt (x:=x) |>.tendsto
    filter_upwards [hz.eventually hg] with y hy
    by_cases h : w y = 0
    · simp [turn,χ,Profile.extend,Function.comp_apply,chartDepth_zero c h,ray_eq,hom_zero]
    have hh := (depth_reg c h).1
    obtain ⟨hr,hd⟩ := ray_length c h
    change χ (ε/2) (b^2) (chartDepth c y ^ 2) = _ at hy
    rw [turn,RoundAtlas.χ_square ε b hh.le,hy,tail_div (sq_pos_of_pos hb) (sq_pos_of_pos hh) (n+1)]
    simp only [Function.comp_apply,hom,hr,hd,mul_assoc,← pow_mul,
      show 2*(n+1) = 2*n+2 by omega]
  · have hs : ContDiffAt ℝ ∞ F (labelValue c x) := hf (label c x hw)
    exact contDiffAt_infty.mp (((RoundAtlas.χ_depth_smooth hε hb c).contDiffAt).mul
      (hs.comp x (labelValue_smooth c hw))) n

end Twisted.Metric10
end


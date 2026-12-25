import FamRealMetricAxes
import FamPassActual
import GeoCovariant

/-! The cylinder commutator, both for the parameterization itself
    and for the derivative fields obtained from it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Geo Geo.Koszul Pass Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def d (i : Idx) (F : Domain → E) (z : Domain) : E := fderiv ℝ F z (velocity i z)

theorem d_vel (j : Idx) (z v : Domain) :
    fderiv ℝ (velocity j) z v = velocity j v - velocity j 0 := by
  have h : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hh := ((velocity_smooth j).differentiable (by norm_num) (z+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [zero_smul,add_zero] at hh
  apply hh.unique
  have he (s : ℝ) : velocity j (z+s • v) = velocity j z + s • (velocity j v - velocity j 0) := by
    fin_cases j <;> apply Prod.ext
    all_goals simp [velocity]
    all_goals funext i; fin_cases i <;> simp [Hopf.generator,End8.generatorI,Gauge9.generatorJ] <;> ring
  simp only [Function.comp_def,he]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (velocity j v - velocity j 0)).const_add (velocity j z))

theorem velocity_bracket (z : Domain) (i j : Idx) :
    d i (velocity j) z - d j (velocity i) z =
      ∑ m, structureCoeff i j m • velocity m z := by
  simp only [d,d_vel]
  fin_cases i <;> fin_cases j <;> apply Prod.ext
  all_goals simp [velocity,structureCoeff,Fin.sum_univ_four]
  all_goals funext k; fin_cases k <;>
    simp [Hopf.generator,End8.generatorI,Gauge9.generatorJ] <;> ring

variable {F : Domain → E} {z : Domain}

theorem d_smooth (h : ContDiffAt ℝ ∞ F z) (i : Idx) : ContDiffAt ℝ ∞ (d i F) z :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_infty.mpr (velocity_all i)).contDiffAt

theorem bracket (h : ContDiffAt ℝ ∞ F z) (i j : Idx) :
    d i (d j F) z - d j (d i F) z =
      ∑ m, structureCoeff i j m • d m F z := by
  have hd := (h.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hv (k : Idx) := (velocity_smooth k).differentiable (by norm_num) z
  have he (k l : Idx) : d k (d l F) z =
      fderiv ℝ F z (d k (velocity l) z) +
        fderiv ℝ (fderiv ℝ F) z (velocity k z) (velocity l z) := by
    unfold d
    rw [fderiv_clm_apply hd (hv l)]
    rfl
  rw [he,he,(contDiffAt_infty.mp h 2).isSymmSndFDerivAt (by norm_num) (velocity i z) (velocity j z),
    add_sub_add_right_eq_sub,← map_sub,velocity_bracket,map_sum]
  simp only [d,map_smul]

end Twisted.PacketChart
end

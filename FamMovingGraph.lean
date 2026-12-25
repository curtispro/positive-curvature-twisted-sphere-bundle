import FamMovingPacket
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Weighted Filter Topology
open ScaledBlocks (Vec)

def offset (v : schurSpace) : Vec :=
  ![0,0,0,-v.val 2*v.val 4-v.val 1*v.val 0,0]

def graphA (v : schurSpace) (s : ℝ) : PureTrace.V := ![1,-s*v.val 2,s*v.val 1,0]
def graphB (v : schurSpace) (s : ℝ) : PureTrace.V := ![0,s*v.val 0,s*v.val 4,1]
def graphZ (v : schurSpace) (s : ℝ) := Weighted.wedge (graphA v s) (graphB v s)

theorem graph_wedge (v : schurSpace) (s : ℝ) :
    transverse (graphZ v s) = s • (v.val + s • offset v) ∧ graphZ v s 5 = 1 := by
  have h3 : v.val 3 = 0 := v.property
  constructor
  · funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    fin_cases i <;> simp [transverse,graphZ,Weighted.wedge,PureTrace.normalMinor,
      PureTrace.baseMinor,graphA,graphB,offset,h3]; ring
  · simp [graphZ,Weighted.wedge,graphA,graphB]

theorem graph_zero (B : Quadratic) (v : schurSpace) :
    Tendsto (fun s => B (transverse (graphZ v s)) (transverse (graphZ v s)) / s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (B v.val v.val)) := by
  let d := offset v
  let f := fun s : ℝ => B v.val v.val + s * B v.val d + s * (B d v.val + s * B d d)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = B v.val v.val := by simp [f]
  rw [← he]
  refine ((hc.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  simp only [f,d,(graph_wedge v s).1,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem graph_first (H : Six → Six → ℝ) (hz : H 5 5 = 0) (v : schurSpace) :
    Tendsto (fun s => Weighted.form H (graphZ v s) / s)
      (𝓝[≠] (0:ℝ)) (𝓝 (2 * mixedRow H v.val)) := by
  let a := fun s : ℝ => v.val + s • offset v
  let f := fun s : ℝ => s * (∑ i : Fin 5, ∑ j : Fin 5,
    H i.castSucc j.castSucc * a s i * a s j) + 2 * mixedRow H (a s)
  have hc : Continuous f := by
    simp only [f,a,map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
    fun_prop
  have he : f 0 = 2 * mixedRow H v.val := by simp [f,a]
  rw [← he]
  refine ((hc.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  rw [split_identity,(graph_wedge v s).1,(graph_wedge v s).2,hz,eq_div_iff hs]
  simp only [f,a,map_smul,smul_eq_mul,Pi.smul_apply]
  have eq : (∑ i : Fin 5, ∑ j : Fin 5,
      H i.castSucc j.castSucc * (s * a s i) * (s * a s j)) =
      s^2 * (∑ i : Fin 5, ∑ j : Fin 5, H i.castSucc j.castSucc * a s i * a s j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold a at eq
  rw [eq]
  ring

end Twisted.Pass
end

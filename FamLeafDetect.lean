import FamLeafResult
import FamRealMetricFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Twisted.LeafChart
open Atlas PureTrace Weighted ScaledBlocks Glide Hopf.AngularCharts Filter Topology

/-- With positive transverse weights, the only zero plane has coordinates 03. -/
def Axial (r : V) : Prop := r 1 = 0 ∧ r 2 = 0

theorem identify {u v : V} (hu : normSq u = 1) (hv : normSq v = 1) (hd : dot u v = 0)
    (h : Weighted.size (Weighted.transverse (wedge u v)) ≤ 0) :
    Axial u ∧ Axial v ∧ u 0 * v 3 - u 3 * v 0 ≠ 0 := by
  let ξ := Weighted.transverse (wedge u v)
  have hz (i : Fin 5) : ξ i = 0 := by
    have hs : (ξ i)^2 ≤ 0 := (Finset.single_le_sum (f:=fun j => (ξ j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h
    exact pow_eq_zero (le_antisymm hs (sq_nonneg _))
  have a : u 0*v 1-u 1*v 0 = 0 := hz 0
  have b : u 2*v 3-u 3*v 2 = 0 := hz 1
  have c : u 3*v 1-u 1*v 3 = 0 := hz 2
  have d : u 1*v 2-u 2*v 1 = 0 := hz 3
  have e : u 0*v 2-u 2*v 0 = 0 := hz 4
  have hd' : u 0*v 3-u 3*v 0 ≠ 0 := by
    intro hh
    have hm := minors_energy u v
    simp [hu,hv,hd,Six,Fin.sum_univ_succ,wedge,normalMinor,baseMinor,a,b,c,d,e,hh] at hm
  have elim (x : ℝ) (he : x * (u 0*v 3-u 3*v 0) = 0) : x = 0 := (mul_eq_zero.mp he).resolve_right hd'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hd'⟩ <;> apply elim
  · linear_combination u 3 * a - u 0 * c
  · linear_combination u 3 * e + u 0 * b
  · linear_combination v 3 * a - v 0 * c
  · linear_combination v 3 * e + v 0 * b

variable {g h inv : Tensor} {κ C η : ℝ} {c : Chart} {p u v : X}

theorem axial (A : Coframe g h κ C c p) (hk : 0 < κ) (hη : 0 < η)
    (hx : η ≤ A.x) (hw : η ≤ A.W₀) (hu : (p,u,v) ∈ unitFrames g c)
    (hz : frameSection g h 0 c (p,u,v) 0 ≤ 0) :
    Axial (A.basis u) ∧ Axial (A.basis v) ∧
       A.basis u 0 * A.basis v 3 - A.basis u 3 * A.basis v 0 ≠ 0 := by
  obtain ⟨ha,hb,hd⟩ := A.unit hu
  rw [A.curvature u v hu] at hz
  exact identify ha hb hd ((A.coercive hk hη hx hw _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz))

theorem span_axial (A : Coframe g h κ C c p) (hg : IsMetric g inv)
    (a : Axial (A.basis u)) (b : Axial (A.basis v))
    (hd : A.basis u 0 * A.basis v 3 - A.basis u 3 * A.basis v 0 ≠ 0)
    {z : X} (hz : Axial (A.basis z)) :
    ∃ r s : ℝ, z = frameMix u v r s := by
  have hi : Function.Injective A.basis := by
    intro x y h
    by_contra hn
    have hp := hg.definite c p (x-y) (sub_ne_zero.mpr hn)
    rw [← A.metric,map_sub,h,sub_self] at hp
    simp [dot] at hp
  let U := A.basis u
  let V := A.basis v
  let Z := A.basis z
  let D := U 0*V 3-U 3*V 0
  let r := (Z 0*V 3-Z 3*V 0)/D
  let s := (U 0*Z 3-U 3*Z 0)/D
  refine ⟨r,s,hi ?_⟩
  change A.basis z = A.basis (r • u + s • v)
  rw [map_add,map_smul,map_smul]
  change Z = r • U + s • V
  change Axial U at a
  change Axial V at b
  change Axial Z at hz
  change D ≠ 0 at hd
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change Z 0 = r * U 0 + s * V 0
    unfold r s
    field_simp
    unfold D
    ring
  · exact show Z 1 = r * U 1 + s * V 1 by rw [hz.1,a.1,b.1]; ring
  · exact show Z 2 = r * U 2 + s * V 2 by rw [hz.2,a.2,b.2]; ring
  · change Z 3 = r * U 3 + s * V 3
    unfold r s
    field_simp
    unfold D
    ring

end Twisted.LeafChart
end

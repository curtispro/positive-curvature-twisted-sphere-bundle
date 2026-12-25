import FamEndFrameComponents
import FamRaySymbol

/-! The unnormalized structure coefficients for the inward basis.
They are computed on the punctured chart before taking derivatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide
open Inward.Point (bracket)
open scoped ContDiff

def structureTable (a p : ℝ) (L : X → ℝ) (P : X → Params) : Brackets :=
  fun i j r y => bracket (k L (spin P y)) (H a p (spin P y)) (m a p L (spin P y)) i j r

theorem signed (k H m : ℝ) (i j : I4) :
    let o : I4 → ℝ := ![0,-k,m,0]
    ![0,-H*(Atlas.e i 3 * Atlas.e j 2 - Atlas.e j 3 * Atlas.e i 2),
      -(-o i * Atlas.e j 3 + o j * Atlas.e i 3),
      -(o i * Atlas.e j 2 - o j * Atlas.e i 2)] = bracket k H m i j := by
  fin_cases i <;> fin_cases j <;> simp [Atlas.e] <;> rfl

namespace Polar
variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}
  (R : Polar a p L P F x)
include R

theorem exterior (i j : I4) :
    let Q := spin P
    let u := dir F i Q x
    let v := dir F j Q x
    coframe a p L P x (comm F i j x) =
    ![0,dOmega a p (Q x) u v / 2,-dBeta a p (Q x) u v,-dAlpha a p (Q x) u v] := by
  have hv := R.values
  have hT (i j : I4) : dir F i (dir F j (radius P)) x = 0 :=
    dir_const (a:=Atlas.e j 0) (hv.mono fun _ h => (h j).1) i
  have h₁ := (tilted R.ha p R.smoothL).constant (Q:=spin P) R.smoothF R.smoothP.snd
    (fun i => -Atlas.e i 1) (hv.mono fun _ h i => (h i).2.1) i j
  have h₂ := (EndFrame.transverse R.ha p).constant (Q:=spin P) R.smoothF R.smoothP.snd
    (fun i => Atlas.e i 2) (hv.mono fun _ h i => (h i).2.2.1) i j
  have h₃ := (contact R.ha p).constant (Q:=spin P) R.smoothF R.smoothP.snd
    (fun i => Atlas.e i 3) (hv.mono fun _ h i => (h i).2.2.2) i j
  have ht := comm_map R.smoothF (Q:=radius P) R.smoothP.fst i j
  rw [hT,hT,sub_zero] at ht
  rw [tilted_eq] at h₁
  dsimp only
  rw [read_diff a p L (R.smoothP.differentiableAt (by norm_num))]
  funext r
  fin_cases r
  · exact ht.symm
  · exact neg_eq_iff_eq_neg.mpr h₁
  · exact h₂
  · exact h₃

theorem cartan (i j : I4) :
    coframe a p L P x (comm F i j x) =
      bracket (k L (spin P x)) (H a p (spin P x)) (m a p L (spin P x)) i j := by
  obtain ⟨q,hq⟩ := R.near_unit.self_of_nhds
  have ht (r : I4) : q.val ⬝ᵥ dir F r (spin P) x = 0 := by rw [← hq]; exact R.tangent _
  have hα (r : I4) := (R.values.self_of_nhds r).2.2.2
  have hβ (r : I4) := (R.values.self_of_nhds r).2.2.1
  have hω (r : I4) := R.speed.self_of_nhds r
  rw [R.exterior]
  simp only [hq] at hα hβ hω ⊢
  rw [cartan_omega R.ha _ _ _ _ (ht i) (ht j),cartan_alpha R.ha _ _ _ _ (ht i) (ht j),
    cartan_beta R.ha _ _ _ _ (ht i) (ht j)]
  simp only [hα,hβ,hω]
  rw [← signed]
  dsimp only [H]
  have h (z y : ℝ) : -z*y/2 = -(z/2)*y := by ring
  rw [h]

theorem brackets : HasBrackets F (structureTable a p L P) x := by
  intro i j
  apply R.injective
  rw [map_sum]
  simp only [map_smul,R.dual.self_of_nhds]
  rw [← comm,R.cartan]
  funext r
  simp [Finset.sum_apply,Atlas.e,structureTable]

end Polar
end Twisted.EndFrame
end

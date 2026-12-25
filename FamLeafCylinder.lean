import FamLeafGauss
import FamCylinder
import Twisted.Linearization

/-! Intrinsic curvature of the pullback to a leaf. The chart is held
fixed over a neighborhood and may differ from the preferred chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

def sheet (r s : ℝ) : X := r • e 0 + s • e 1

theorem pull_tt (hk : Variation k) (hf : ContDiffAt ℝ 3 F 0) (a b : X) :
    deriv (deriv (fun r => coeff k d F a b (sheet r 0))) 0 = D₂ k d F 0 a b (e 0) (e 0) := by
  have he (r : ℝ) : deriv (fun s : ℝ => coeff k d F a b (r • e 0 + s • e 0)) 0 =
      deriv (fun y => coeff k d F a b (sheet y 0)) r := by
    simpa only [sheet,zero_smul,add_zero,add_smul] using
      (deriv_comp_const_add (fun y => coeff k d F a b (sheet y 0)) r (0 : ℝ))
  simpa only [he] using along_twice (d:=d) hk hf a b (e 0) (e 0)

theorem pull_xx (hk : Variation k) (hf : ContDiffAt ℝ 3 F 0) (a b : X) :
    deriv (deriv (fun s => coeff k d F a b (sheet 0 s))) 0 = D₂ k d F 0 a b (e 1) (e 1) := by
  have he (r : ℝ) : deriv (fun s : ℝ => coeff k d F a b (r • e 1 + s • e 1)) 0 =
      deriv (fun y => coeff k d F a b (sheet 0 y)) r := by
    simpa only [sheet,zero_smul,zero_add,add_zero,add_smul] using
      (deriv_comp_const_add (fun y => coeff k d F a b (sheet 0 y)) r (0 : ℝ))
  simpa only [he] using along_twice (d:=d) hk hf a b (e 1) (e 1)

structure LeafData (b : Cylinder) (t : ℝ) (q : Label) (d : Chart) (F : X → X) : Prop where
  smooth : ContDiffAt ℝ 3 F 0
  read : ∀ k, Variation k → ∀ᶠ z : ℝ × ℝ in 𝓝 0,
    coeff k d F (e 0) (e 0) (sheet z.1 z.2) = b.pull k b.T b.T (t+z.1) (b.φ z.2 q) ∧
    coeff k d F (e 0) (e 1) (sheet z.1 z.2) = b.pull k b.T b.X (t+z.1) (b.φ z.2 q) ∧
    coeff k d F (e 1) (e 1) (sheet z.1 z.2) = b.pull k b.X b.X (t+z.1) (b.φ z.2 q)

variable {b : Cylinder} {t : ℝ} {q : Label}

theorem LeafData.lin (L : LeafData b t q d F) (hk : Variation k) :
    intrinsic k d F 0 (e 0) (e 1) = b.lin k t q := by
  have h := L.read k hk
  have ht : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ : (fun r => coeff k d F (e 1) (e 1) (sheet r 0)) =ᶠ[𝓝 0]
      fun r => b.pull k b.X b.X (t+r) q := by
    filter_upwards [ht.eventually h] with r hr
    simpa only [b.start] using hr.2.2
  have h₂ : (fun s => coeff k d F (e 0) (e 0) (sheet 0 s)) =ᶠ[𝓝 0]
      fun s => b.pull k b.T b.T t (b.φ s q) := by
    filter_upwards [hs.eventually h] with s hp
    simpa only [add_zero] using hp.1
  have h₃ : (fun r => deriv (fun s => coeff k d F (e 0) (e 1) (sheet r s)) 0) =ᶠ[𝓝 0]
      fun r => along b.φ (b.pull k b.T b.X (t+r)) q := by
    filter_upwards [ht.eventually h.eventually_nhds] with r hr
    apply EventuallyEq.deriv_eq
    have H : Tendsto (fun s : ℝ => (r,s)) (𝓝 0) (𝓝 (r,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (H.eventually hr).mono fun _ hv => hv.2.1
  have hx := along_twice (d:=d) hk L.smooth (e 0) (e 1) (e 1) (e 0)
  unfold sheet at h₃
  rw [intrinsic_eq hk L.smooth,← pull_tt hk L.smooth, ← pull_xx hk L.smooth,← hx,
    h₃.deriv_eq, h₁.deriv.deriv_eq, h₂.deriv.deriv_eq, Cylinder.lin,along_twice_curve]
  have ht' (v : ℝ → ℝ) : deriv (fun r => v (t+r)) = fun r => deriv v (t+r) :=
    funext fun r => deriv_comp_const_add v t r
  rw [ht' (fun y => b.pull k b.X b.X y q)]
  rw [congrFun (ht' (deriv (fun y => b.pull k b.X b.X y q))) 0,
    congrFun (ht' (fun y => along b.φ (b.pull k b.T b.X y) q)) 0,add_zero]

end Twisted.Atlas.Leaf
end

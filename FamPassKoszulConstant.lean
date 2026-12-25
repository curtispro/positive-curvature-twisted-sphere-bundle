import FamPassKoszulHorizontal

/-! The angular coefficients are constant in inward depth. The first
variation in the radial block therefore has exactly zero second
radial derivative throughout the common strip. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Glide End8 Filter Topology Schedule Spin
open scoped ContDiff

variable {u ρ K : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ K F}
    (e : Y.Active) {n : ℕ} {j : Bool} {c : Chart} {x : X}
    (h : Ready Y n) (hx : strip j c x)
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "D" => (radiusH e n j c)

include h hx in
theorem radiusH_scalar : Scalar T 0 x D 1 := by
  have hp := (pole_smooth e n j c hx.1).differentiableAt (by simp)
  refine ⟨hp.fst,?_⟩
  have H := congrArg Prod.fst (E_pole e h hx 0)
  unfold dir radiusH
  rw [hp.hasFDerivAt.fst.fderiv]
  exact H

include h hx in
theorem entryH_scalar (i k : I4) : Scalar T 0 x (entryH e n j c i k) 0 := by
  have hp := (pole_smooth e n j c hx.1).differentiableAt (by simp)
  have ha := (angularH_smooth j (shift_smooth Y n j) i k).differentiable (by simp)
  have hd := (ha (P x).2).hasFDerivAt.comp x hp.hasFDerivAt.snd
  refine ⟨hd.differentiableAt,?_⟩
  have H : (fderiv ℝ P x (T 0 x)).2 = 0 := congrArg Prod.snd (E_pole e h hx 0)
  unfold dir
  rw [show entryH e n j c i k = angularH j (shift Y j n) i k ∘ (fun y => (P y).2) from rfl,
    hd.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (angularH j (shift Y j n) i k) (P x).2 (fderiv ℝ P x (T 0 x)).2 = 0
  rw [H,map_zero]

variable {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
local notation "b" => (fun y => Metric10.coeff ε r (D y))

include h hx he hr in
theorem radial_derivative : dir T 0 b x = deriv (Metric10.coeff ε r) (D x) := by
  have ha := radiusH_scalar e h hx
  have hd := ((Metric10.coeff_smooth he hr).differentiable (by simp) (D x)).hasDerivAt
  have hf := hd.comp_hasFDerivAt x ha.diff.hasFDerivAt
  change fderiv ℝ (Metric10.coeff ε r ∘ D) x (T 0 x) = _
  rw [hf.fderiv]
  change deriv (Metric10.coeff ε r) (D x) * dir T 0 D x = _
  rw [ha.eq,mul_one]

include h hx he hr in
theorem radial_law {B : Brackets} (hE : LocalFrame T B x)
    (hB : ∀ᶠ y in 𝓝 x, Radial.Normal B y) :
    Radial.Law T B x b D (entryH e n j c 2 2) (entryH e n j c 2 3) (entryH e n j c 3 3) := by
  have hu := strip_near j c hx
  refine ⟨hE,hB,hu.mono (fun _ hy => radiusH_scalar e h hy),
    hu.mono (fun _ hy => entryH_scalar e h hy _ _),hu.mono (fun _ hy => entryH_scalar e h hy _ _),
    hu.mono (fun _ hy => entryH_scalar e h hy _ _),?_⟩
  exact (contDiff_infty.mp (Metric10.coeff_smooth he hr) 2).contDiffAt.comp
    (f:=D) x (contDiffAt_infty.mp (pole_smooth e n j c hx.1).fst 2)

end Twisted.EndFrame
end


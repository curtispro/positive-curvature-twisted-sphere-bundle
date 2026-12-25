import FamEndFrameBracket

/-! The actual frame has the inward brackets in a neighborhood of
every regular end point, including the radial normal identities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide Schedule Spin Hopf.AngularCharts
open scoped ContDiff

variable {u ρ B : ℝ} {G : ℕ → ℝ → Prop} {Y : Adaptive u ρ B G} (e : Y.Active)
    {n : ℕ} {j : Bool} {c : Chart} {x : X}

def Z (n : ℕ) (j : Bool) (c : Chart) : Brackets :=
  structureTable (u^2) (amplitude n) (shift Y j n) (pole e n j c)

variable (h : Ready Y n) (hx : strip j c x)

include h hx in
theorem polar : Polar (u^2) (amplitude n) (shift Y j n) (pole e n j c) (E e n j c) x := by
  have he := strip_near j c hx
  have hp := pole_smooth e n j c hx.1
  refine ⟨sq_pos_of_pos Y.hu,shift_smooth Y n j,contDiffAt_infty.mp hp 2,
    fun i => (E_smooth e h hx i).differentiableAt (by simp),?_,?_,
    he.mono fun _ h' => C_E e h h',he.mono fun _ h' => E_pole e h h',
    injective e n j c h.orient hx⟩
  · filter_upwards [he] with y hy
    exact ⟨Metric10.Q (data Y n) j (inverseLabel (e.A n) c y hy.1),
      congrArg Prod.snd (pole_eq e n j c hy.1)⟩
  · intro v
    unfold spin
    rw [(hp.differentiableAt (by simp)).hasFDerivAt.snd.fderiv]
    exact pole_tangent e n j c hx.1 v

include h hx in
theorem E_local : LocalFrame (E e n j c) (Z e n j c) x :=
  ⟨fun i => contDiffAt_infty.mp (E_smooth e h hx i) 2,
    (strip_near j c hx).mono fun _ h' => (polar e h h').brackets⟩

theorem Z_normal (n : ℕ) (j : Bool) (c : Chart) (x : X) :
    Radial.Normal (Z e n j c) x := by
  intro i k
  fin_cases i <;> fin_cases k <;> exact ⟨rfl,rfl,rfl⟩

end Twisted.EndFrame
end

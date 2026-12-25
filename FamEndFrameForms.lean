import FamEndFramePolar

/-! The unnormalized angular coframe is nonsingular on the sphere and
its three explicitly calculated dual fields form the angular frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace Twisted.EndFrame
open Atlas Glide Filter Topology
open End8 (generatorI)
open Gauge9 (generatorJ)
open scoped ContDiff
variable {a p : ℝ} {L : X → ℝ}

def read (a p : ℝ) (L : X → ℝ) (y : X) : Params →ₗ[ℝ] X where
  toFun z := ![z.1,-Metric10.gamma a p L y z,Mix.J a p (0,y) z,Mix.K a p (0,y) z]
  map_add' := by intro u v; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro c u; funext i; fin_cases i <;> simp

theorem read_apply (a p : ℝ) (L : X → ℝ) (y : X) (z : Params) :
    read a p L y z = ![z.1,-vert a p L y z.2,beta a p y z.2,alpha a p y z.2] := rfl

theorem read_smooth (ha : 0 < a) (p : ℝ) (hs : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun w : X × Params => read a p L w.1 w.2) := by
  have hw : ContDiff ℝ ∞ (fun w : X × Params => (p,w.1,w.2.2)) := by fun_prop
  have hγ := ((contDiff_infty.mpr (smooth_omega ha)).comp hw).div_const 2
  have hd := ((hs.fderiv_right (m:=∞) (by simp)).comp
    (f:=fun z : X × Params => z.1) contDiff_fst).clm_apply contDiff_snd.snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_snd.fst
  · exact (hγ.add hd).neg
  · exact (contDiff_infty.mpr (smooth_beta ha)).comp hw
  · exact (contDiff_infty.mpr (smooth_alpha ha)).comp hw

def dirs (a p : ℝ) (L : X → ℝ) (y : X) : I4 → Params :=
  ![(1,0),(0,A L y),(0,V a p L y),(0,field a p y)]

theorem dirs_tangent (a p : ℝ) (L : X → ℝ) (q : Label) (i : I4) :
    q.val ⬝ᵥ (dirs a p L q.val i).2 = 0 := by
  fin_cases i
  · exact dotProduct_zero _
  · exact tangent_A q L
  · exact tangent_V q a p L
  · exact (dotProduct_comm _ _).trans (field_tangent a p q)

variable (ha : 0 < a) (hs : ContDiff ℝ 1 L) (hi : ∀ s q, L (flow a p s q).val = L q.val)
    (q : Label) (hd : den L q.val ≠ 0)

include ha hs hi hd in
theorem read_dirs (i : I4) : read a p L q.val (dirs a p L q.val i) = Atlas.e i := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := dual_A q a p hd
  obtain ⟨hv₁,hv₂,hv₃⟩ := dual_V q ha hs hi hd
  obtain ⟨hx₁,hx₂,hx₃⟩ := dual_X q ha hs hi
  have hz : read a p L q.val (1,0) = Atlas.e 0 := by
    funext i
    fin_cases i <;> simp [read_apply,vert,alpha,beta,omega,Coframe.i,Coframe.j,Coframe.k,
      radialZ,Atlas.e]
  fin_cases i
  · exact hz
  all_goals
    funext i
    fin_cases i <;> simp [dirs,read_apply,ha₁,ha₂,ha₃,hv₁,hv₂,hv₃,hx₁,hx₂,hx₃,Atlas.e]

include ha hs hi hd in
theorem read_kernel {z : Params} (ht : q.val ⬝ᵥ z.2 = 0)
    (hz : read a p L q.val z = 0) : z = 0 := by
  have h₀ : z.1 = 0 := congrFun hz 0
  obtain ⟨d,r,s,h⟩ := Metric10.tangent_axes a p q z ht
  rw [h₀,zero_smul,zero_add] at h
  rw [h,map_add,map_add,map_smul,map_smul,map_smul] at hz
  have hX : read a p L q.val (0,field a p q.val) = Atlas.e 3 := read_dirs ha hs hi q hd 3
  have hI : read a p L q.val (0,generatorI q.val) =
      ![0,den L q.val,0,0] := by
    rw [read_apply]
    simp [beta_vertical,alpha_vertical,den,vert,omega_vertical]
    ring
  rw [hX,hI,read_apply] at hz
  have hs' : s = 0 := by
    have h' := congrFun hz 2
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h'
    simp [Atlas.e] at h'
    exact h'.resolve_right (width_pos q a p).ne'
  rw [hs',zero_smul,add_zero] at hz
  have hr : r = 0 := by
    have h' := congrFun hz 1
    simp [Atlas.e] at h'
    exact h'.resolve_right hd
  have hd' : d = 0 := by simpa [hr,Atlas.e] using congrFun hz 3
  simp [h,hs',hr,hd']

include ha hs hi hd in
theorem read_unique {z v : Params} (hz : q.val ⬝ᵥ z.2 = 0) (hv : q.val ⬝ᵥ v.2 = 0)
    (h : read a p L q.val z = read a p L q.val v) : z = v := by
  apply sub_eq_zero.mp
  exact read_kernel ha hs hi q hd (by simp [dotProduct_sub,hz,hv]) (by rw [map_sub,h,sub_self])

end Twisted.EndFrame
end

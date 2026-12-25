import FamPassStationary
import FamPassKoszulJets

/-! Read every entry of the six-by-six pencil in any affine chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo.Koszul Pass Filter Topology Schedule Spin Weighted

theorem R4_smul {g h : Atlas.Tensor} (hg : IsMetric g h) (c : Chart) (x u v w z : X)
    (a b r s : ℝ) :
    R4 g h c x (a • u) (b • v) (r • w) (s • z) = a*b*r*s*R4 g h c x u v w z := by
  have h₁ (i j k l : X) (a : ℝ) : R4 g h c x (a • i) j k l = a * R4 g h c x i j k l := by
    simp only [R4,curvLin,curvQuad,gammaPair,mixedGamma,firstD,secondD,map_smul,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have h₂ (i j k l : X) (b : ℝ) : R4 g h c x i (b • j) k l = b * R4 g h c x i j k l := by
    rw [swap₁ hg,h₁,swap₁ hg c x j]
    ring
  rw [h₁,h₂,Leaf.curvature_symm hg,h₁,h₂,Leaf.curvature_symm hg]
  ring

variable {u ρ K : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ K Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)

include ht hp ho in
theorem chart_pair (a b d f : X) :
    (fun s : ℝ => mixedPair e he hr n (C a) (C b) (C d) (C f) ((t,q.val),s)) =ᶠ[𝓝 0]
      (fun s => R4 (Atlas.family g₀ g₁ 0 s) (inverseField (Atlas.family g₀ g₁ 0 s)) c x a b d f) := by
  have hu (v : X) :
      assemble (fixedMap (e.A n) c) (t,q.val) (liftAxis Y ε r n (C v) (t,q.val)) = v := by
    obtain ⟨z,hz,hw⟩ := coframe_vector e n ht q hp ε r v
    have heq := (chosen_bijective e he hr n ht q ho).1
      ((liftAxis_eq e he hr n ht q ho (C v)).trans hw.symm)
    rw [heq,assemble_eq e n ht q hp,hz]
  filter_upwards [link_near e he hr n c,det_near e he hr n ht q] with s hl hd
  rw [mixedPair,deformation_read e he hr n ht q,← read_pencil,
    hl.plane_pair ht (patch_at e n ht q hp) (assemble_span e n ht q hp) hd,
    fixed_point e n ht q hp,hu,hu,hu,hu]

include ht hp ho in
theorem chart_entry (i j : Weighted.Six) {a b d f : X}
    (ha : C a = Atlas.e (Metric10.CoreRow.lead i))
    (hb : C b = Atlas.e (Metric10.CoreRow.tail i))
    (hd : C d = Atlas.e (Metric10.CoreRow.lead j))
    (hf : C f = Atlas.e (Metric10.CoreRow.tail j)) :
    (fun s : ℝ => Actual.six e he hr n (t,q.val) s i j) =ᶠ[𝓝 0]
      (fun s => R4 (Atlas.family g₀ g₁ 0 s) (inverseField (Atlas.family g₀ g₁ 0 s)) c x a b d f) := by
  have h := chart_pair e he hr n ht q hp ho a b d f
  rw [ha,hb,hd,hf] at h
  exact h

end Twisted.PacketChart
end


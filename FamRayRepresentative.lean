import FamRayField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

open Hopf

theorem chart_margin : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    ∀ c : Chart, ∀ x ∈ Metric.closedBall (0 : X) 1, chartDepth c x < Real.pi - a := by
  have H : ∀ᶠ a in 𝓝 (0:ℝ), ∀ c : Chart,
      ∀ x ∈ Metric.closedBall (0 : X) 1, chartDepth c x < Real.pi-a := by
    apply eventually_all.mpr
    intro c
    apply (isCompact_closedBall (0:X) 1).eventually_forall_of_forall_eventually
    intro y _
    have ht : chartDepth c y < Real.pi := by
      by_cases hw : Atlas.w y = 0
      · rw [chartDepth_zero _ hw]; exact Real.pi_pos
      exact (Metric10.depth_reg c hw).2
    have hc : Continuous (fun z : ℝ × X => chartDepth c z.2 - (Real.pi - z.1)) :=
      ((Metric10.depth_cont c).comp continuous_snd).sub (continuous_const.sub continuous_fst)
    have hlt : chartDepth c y - (Real.pi - (0:ℝ)) < 0 := by linarith
    have he := (hc.tendsto (0,y)).eventually (gt_mem_nhds hlt)
    exact he.mono fun z hz => sub_neg.mp hz
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < 1 :=
    by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with a ha ha' using ⟨ha,ha'⟩
  obtain ⟨a,⟨h₁,h₂⟩,h₃⟩ := (h₁.and (H.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,h₁,h₂,h₃⟩

include ht in
theorem bounded_chart {a : ℝ} (ha : a < 1)
    (hc : ∀ b : Chart, ∀ y ∈ Metric.closedBall (0 : X) 1, chartDepth b y < Real.pi-a)
    (hd : depth j t ≤ a) :
    ∃ c : Chart, ∃ x ∈ Metric.closedBall (0 : X) 1,
      SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x ∧ strip j c x ∧
        j = c.2 ∧ chartDepth c x = depth j t := by
  obtain ⟨b,y,hp,hy⟩ := bounded_representative ((e.chart n).chart t q) ((e.chart n).point t q)
  have hg := Glide.angular (sq_pos_of_pos Y.hu) (Glide.amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw := hg.nonzero (q:=q) ht hp
  have htime := (hg.recover (q:=q) ht hw hp).1
  have hb : chartDepth b y = depth b.2 t := by rw [chartDepth_eq _ hw,htime]; rfl
  have hj : j = b.2 := by
    have hu := hc b y hy
    rw [hb] at hu
    cases j <;> cases he' : b.2 <;> simp [he',depth] at hu hd ⊢ <;> linarith
  exact ⟨b,y,hy,hp,⟨hw,by rw [htime]; exact hd.trans_lt ha⟩,hj,by rw [hb,hj]⟩

end Twisted.Inward
end

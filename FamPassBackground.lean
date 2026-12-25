import FamPassMetric

/-! Interior two-jet convergence for the actual background in every finite chart.
The positive flattening width can shrink at an arbitrary rate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul
open scoped ContDiff

theorem jet_eq_of_germ {z : J Domain} {f g : Domain → ℝ}
    (h : f =ᶠ[𝓝 z.1.1] g) : jet f z = jet g z := by
  have he : tan f =ᶠ[𝓝 z.1] tan g := by
    have hs := (continuous_fst.tendsto z.1).eventually (eventually_eventually_nhds.mpr h)
    filter_upwards [hs] with w hw
    change f =ᶠ[𝓝 w.1] g at hw
    rw [tan,tan,hw.eq_of_nhds,hw.fderiv_eq]
  change (tan f z.1, fderiv ℝ (tan f) z.1 z.2) = (tan g z.1, fderiv ℝ (tan g) z.1 z.2)
  rw [he.eq_of_nhds,he.fderiv_eq]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0))

def metricBase (a : ℝ) (i j : Idx) (w : Domain) :=
  metricCore (w.1,sixBase a i w,sixBase a j w)

def metricField (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n) (n : ℕ) : Form :=
  fun i j => liftR (f:=fun t q => metricAt Y n (ε n) (r n) i j (t,q.val))
    (show Kernel9.RegularField _ from ⟨metricAt Y n (ε n) (r n) i j,
    fun _ _ => (metricAt_smooth Y n (he n) (hr n) i j).contDiffAt,fun _ _ _ => rfl⟩)

theorem metricField_eq (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (i j : Idx) :
    atR ht q (metricField Y he hr n i j) = Metric10.forms
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n) (t,q.val)
        (frameVelocity q i) (frameVelocity q j) :=
  metricAt_eq Y _ _ _ _ _ _ _

theorem metricField_atlas (e : Y.Active) (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (i j : Idx) (x y : Atlas.X)
    (hx : Glide.pull (e.A n) t q x = frameVelocity q i)
    (hy : Glide.pull (e.A n) t q y = frameVelocity q j) :
    Atlas.eval (e.background n (ε n) (r n)) ((e.chart n).chart t q)
      ((e.chart n).point t q) x y = atR ht q (metricField Y he hr n i j) := by
  rw [metricField_eq]
  have h := Metric10.read (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (e.diffeo n).1 (e.diffeo n).2
    (ε n) (r n) ht q x y
  rw [hx,hy] at h
  exact h

variable {t : ℝ} (ht : regular t) (q : Label)

include he hr hr₀ ht in
theorem metric_moves (i j a b : Idx) :
    Moves (atTop ×ˢ 𝓝 q) (fun z : ℕ × Label => tangentAt a b (t,z.2.val))
      (tangentAt a b (t,q.val))
      (fun z => metricAt Y z.1 (ε z.1) (r z.1) i j) (metricBase (u^2) i j) := by
  have hz := moving_tangent (t:=t) q a b
  have hs (z : ℕ × Label) : ∃ p : Label, (tangentAt a b (t,z.2.val)).1.1.2 = p.val := ⟨z.2,rfl⟩
  have hx (k : Idx) := six_moves Y tendsto_fst hz hs k
  have hT := moves_fixed hz (show ContDiff ℝ 2 (Prod.fst : Domain → ℝ) from contDiff_fst)
  have h := (hT.prod ((hx i).prod (hx j))).map (contDiff_infty.mp metricCore_smooth 2)
  refine ⟨fun z => contDiff_infty.mp (metricAt_smooth Y z.1 (he _) (hr _) i j) 2,h.limit,?_⟩
  apply h.tends.congr'
  have hr' : Tendsto (fun z : ℕ × Label => r z.1) (atTop ×ˢ 𝓝 q) (𝓝 0) := hr₀.comp tendsto_fst
  have hu : 0 < Real.pi - t := sub_pos.mpr ht.2
  filter_upwards [hr'.eventually (gt_mem_nhds ht.1),hr'.eventually (gt_mem_nhds hu)]
    with z hl hh
  apply jet_eq_of_germ
  change _ =ᶠ[𝓝 (t,z.2.val)] _
  have h₁ : Continuous (fun w : Domain => Real.pi-w.1) := continuous_const.sub continuous_fst
  filter_upwards [(continuous_fst.tendsto (t,z.2.val)).eventually (lt_mem_nhds hl),
    (h₁.tendsto (t,z.2.val)).eventually (lt_mem_nhds hh)] with w hL hH
  exact (metric_core (he z.1) (hr z.1) hL.le hH.le _ _).symm

include hr₀ in
theorem metric_scalar (i j : Idx) :
    ScalarJet ht q (fun n => metricField Y he hr n i j) (back i j) := by
  apply scalar_of_moves (G:=fun n => metricAt Y n (ε n) (r n) i j)
    (g:=metricBase (u^2) i j)
  · exact fun _ _ _ _ => rfl
  · intro s hs p
    rw [metricBase,sixBase_eq Y,sixBase_eq Y,metric_ref hs]
  · exact metric_moves Y he hr hr₀ ht q i j

include hr₀ in
theorem background_limit : TwoJet ht q (metricField Y he hr) back := by
  have h := metric_scalar Y he hr hr₀ ht q
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

end Twisted.Pass
end

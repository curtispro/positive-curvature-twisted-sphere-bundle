import FamRealMetricRaw

/-! A flat and stationary unit plane has the same second Taylor
coefficient for the numerator and for sectional curvature. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo.Koszul Pass Filter Topology Schedule Spin Weighted
open scoped ContDiff

theorem flat_raw_jet {g h : Atlas.Tensor} (hg : IsMetric g (inverseField g)) (hh : Variation h)
    (c : Chart) (x u v : X) (hu : areaSquared g c x u v = 1)
    (hi : ∃ i j : I4, u i * v j ≠ u j * v i)
    (h₀ : frameSection g h 0 c (x,u,v) 0 = 0)
    (h₁ : deriv (frameSection g h 0 c (x,u,v)) 0 = 0) :
    deriv (deriv (fun s => raw (Atlas.family g h 0 s) c x u v)) 0 / 2 =
      quadraticAt g h 0 c (x,u,v) := by
  let J := fun s => areaSquared (Atlas.family g h 0 s) c x u v
  let K := frameSection g h 0 c (x,u,v)
  have hJ : ContDiffAt ℝ 2 J 0 := by
    simp only [J,areaSquared,eval_family]
    fun_prop
  have hm : IsMetric (Atlas.family g h 0 0) (inverseField g) := by
    rw [Atlas.family_at_zero]; exact hg
  have hK : ContDiffAt ℝ 2 K 0 :=
    sectionalAt_contDiffAt hg.variation hh zero_variation contDiffAt_id
      contDiffAt_const contDiffAt_const contDiffAt_const c hm hi
  have h0 : J 0 = 1 := by simp only [J, Atlas.family_at_zero,hu]
  have he : (fun s => raw (Atlas.family g h 0 s) c x u v) =ᶠ[𝓝 0] fun s => K s * J s := by
    filter_upwards [hJ.continuousAt.eventually_ne (h0.trans_ne one_ne_zero)] with s hs
    exact (div_mul_cancel₀ _ hs).symm
  have ht := (second_limit hK h₀ h₁).mul
    (hJ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
  rw [h0,mul_one] at ht
  refine second_eq ((hK.mul hJ).congr_of_eventuallyEq he) (ht.congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
  rw [hs]
  ring

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "T₀" => (Cylinder.T (e.chart n) t q)
local notation "X₀" => (Cylinder.X (e.chart n) t q)
local notation "m₀" => (read ht q (metricField Y he hr n))
local notation "m₁" => (read ht q (firstField e n))

include ht in
theorem basis_axes (ε r : ℕ → ℝ) :
    e.basis n (ε n) (r n) c₀ x₀ T₀ = ![1,0,0,0] ∧
    e.basis n (ε n) (r n) c₀ x₀ X₀ = ![0,0,0,1] := by
  have ha := sq_pos_of_pos Y.hu
  have h := Glide.angular ha (Glide.amplitude n) (e.diffeo n).1 (e.diffeo n).2
  have hw : Atlas.w x₀ ≠ 0 := h.nonzero (q:=q) ht (.refl _ _)
  simp only [Adaptive.Active.basis,Metric10.axes,if_neg hw]
  obtain ⟨h₁,h₂⟩ := Metric10.regBasis_axes ha ((Y.x n).tiltData (Adaptive.Active.bound Y n))
    (e.diffeo n).1 (e.diffeo n).2 (ε n) (r n) ht q
  exact ⟨h₁.trans (by funext i;fin_cases i <;> rfl),
    h₂.trans (by funext i;fin_cases i <;> rfl)⟩

include ht he hr in
theorem fixed_raw :
    deriv (deriv (fun s => raw (Atlas.family g₀ g₁ 0 s) c₀ x₀ T₀ X₀)) 0 / 2 =
      quadraticAt g₀ g₁ 0 c₀ (x₀,T₀,X₀) := by
  have ha := sq_pos_of_pos Y.hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hg := e.background_metric n (he n) (hr n)
  have H := LeafChart.leaves ha hf hi G (ε n) (r n) ht q hg
  have hu : areaSquared g₀ c₀ x₀ T₀ X₀ = 1 := by
    change areaSquared (Metric10.metric G (e.A n) (ε n) (r n))
      (Cylinder.chart (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.point (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.T (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.X (Glide.cylinder ha (Glide.amplitude n) hf hi) t q) = _
    rw [areaSquared,Metric10.T_dual ha G hf hi _ _ ht,Metric10.X_dual ha G hf hi _ _ ht,
      Metric10.T_dual ha G hf hi _ _ ht,Glide.readT ha _ hf hi ht,Glide.readX ha _ hf hi ht]
    simp [Glide.alpha_field ha]
  refine flat_raw_jet hg (e.variation n) _ _ _ _ hu ((e.chart n).independent t q ht) ?_
    (((H.2.2 g₁ (e.variation n)).deriv).trans (e.kernel n _ _ ht))
  have hz := H.2.1
  simp only [frameSection,Atlas.family_at_zero] at hz ⊢
  exact hz

include ht in
theorem actual_fixed (ho : OrientedAt Y n t q) :
    (Actual.probe e he hr n (t,q.val)).fixed =
      quadraticAt g₀ g₁ 0 c₀ (x₀,T₀,X₀) := by
  obtain ⟨a,b,h₁,h₂,hg⟩ := actual_packet e he hr n ht q (SamePoint.refl _ _) T₀ X₀
  obtain ⟨hu,hv⟩ := basis_axes e n ht q ε r
  rw [hu] at h₁
  rw [hv] at h₂
  rw [← Actual.fixed_six e he hr n ht q ho a b h₁ h₂, hg.deriv.deriv_eq]
  exact fixed_raw e he hr n ht q

end Twisted.PacketChart
end

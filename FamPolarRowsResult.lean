import FamPolarRowsAxes
/- Ordinary covariant curvature rows on both end strips. The constants
are independent of the choice of return data and flattening width. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open Schedule.Spin
open CoreRow (Axes)
open TiltBound (Valid)

theorem adapted_estimate {u : ℝ} (hu : 0 < u) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
      (n : ℕ) {ε b r : ℝ}, 0 < ε → 0 < b → 0 < r → r < δ →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x = 0 →
    ∀ y, chartDepth c y < First9.width → ‖y-x‖ ≤ L*r →
    ‖jet (e.background n ε b) c y - jet (conn (u^2) (amplitude n)) c y‖ ≤ L*r →
    ∀ W : Axes, Adapted (e.background n ε b c y) W →
      Ordinary C r (coordinates (H (e.background n ε b) (e.first n) c y) W) := by
  obtain ⟨D,hD,s,hs,hd⟩ := observe_bound (sq_pos_of_pos hu) L
  let M := max L (max (Real.sqrt D) (Real.sqrt D*D))
  obtain ⟨C,hC,t,ht,h⟩ := jet_estimate hu M
  refine ⟨C,hC,min s t,lt_min hs ht,?_⟩
  intro ρ B Q Y e n ε b r hε hb hr hr' c x hx hw y hu' hy hj W hW
  obtain ⟨v,hv,eqv⟩ := factor hr hy
  obtain ⟨E,hE,eqE⟩ := factor hr hj
  let z : T := ((amplitude n,x),v,E)
  have hz : z ∈ directions L := ⟨⟨CoreRow.amplitude_unit n,hx,hw⟩,hv,hE⟩
  have he : (gjet (u^2) c (r,z)).1 = e.background n ε b c y := by
    have hjet : gjet (u^2) c (r,z) = jet (e.background n ε b) c y := by
      rw [eqE,eqv];rfl
    exact congrArg Prod.fst hjet
  have H₀ := hd z hz r hr (lt_min_iff.mp hr').1 c
  rw [he] at H₀
  obtain ⟨h₁,h₂⟩ := projection_bounds hW hD hr H₀
  have hm : L*r ≤ M*r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  exact h e n hε hb hr (lt_min_iff.mp hr').2 c x hx hw y hu' (hy.trans hm) (hj.trans hm)
    (projection W) (projection_compatible hW) (h₁.trans ((le_max_left _ _).trans
      (le_max_right _ _))) W (h₂.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hr.le))

theorem ordinary {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ {ε b : ℝ}, Valid ε → 0 < b →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < δ →
    ∀ W : Axes, (∀ i, EndFrame.frame c.2 (e.basis n ε b c x (W i)) = Atlas.e i) →
      Ordinary C (chartDepth c x) (coordinates (H (e.background n ε b) (e.first n) c x) W) := by
  obtain ⟨L,_,hl⟩ := projection_bound
  obtain ⟨M,_,hm⟩ := actual_jet hu
  obtain ⟨C,hC,δ,hδ,h⟩ := adapted_estimate hu (max L M)
  refine ⟨C,hC,min δ First9.width,lt_min hδ First9.width_spec.1,?_⟩
  intro ρ B Q Y e
  filter_upwards [hm e,orient_eventual Y] with n hn ho ε b hε hb c x hx hw hd W hW
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  have hr := (depth_reg c hw).1
  have hh : chartDepth c x < 1/2 := by linarith [First9.width_spec.2.1]
  exact h e n hε.1 hb hr h₁ c (foot x) (foot_ball hx) (foot_zero x) x h₂
    ((hl c x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    ((hn hε hb c x hx hw hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))
    W (adapted e n ho hε.1 hb c hw hh W hW)

end Twisted.Metric10.PolarRows
end

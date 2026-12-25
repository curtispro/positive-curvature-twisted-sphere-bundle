import FamRealMetricTrack

/-! Joint convergence of the two actual packets at every open-cylinder point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul
open First9 (width)
open scoped ContDiff

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (p : Pt)

include he hr hr₀ in
theorem metric_moves (i j a b : Idx) :
    Moves (atTop ×ˢ 𝓝 p) (fun z : ℕ × Pt => tangentAt a b (z.2.1.val,z.2.2.val))
      (tangentAt a b (p.1.val,p.2.val))
      (fun z => metricAt Y z.1 (ε z.1) (r z.1) i j) (metricBase (u^2) i j) := by
  have hz := moving_tangent p a b
  have hs (z : ℕ × Pt) : ∃ p : Label, (tangentAt a b (z.2.1.val,z.2.2.val)).1.1.2 = p.val := ⟨z.2.2,rfl⟩
  have hx (k : Idx) := six_moves Y tendsto_fst hz hs k
  have hT := moves_fixed hz (show ContDiff ℝ 2 (Prod.fst : Domain → ℝ) from contDiff_fst)
  have h := (hT.prod ((hx i).prod (hx j))).map (contDiff_infty.mp metricCore_smooth 2)
  refine ⟨fun z => contDiff_infty.mp (metricAt_smooth Y z.1 (he _) (hr _) i j) 2,h.limit,?_⟩
  apply h.tends.congr'
  have hr' : Tendsto (fun z : ℕ × Pt => r z.1) (atTop ×ˢ 𝓝 p) (𝓝 0) := hr₀.comp tendsto_fst

  have hl := hr'.eventually_lt (locations p).fst_nhds p.1.2.1
  have hh := hr'.eventually_lt
    ((tendsto_const_nhds (x:=Real.pi)).sub (locations p).fst_nhds) (sub_pos.mpr p.1.2.2)
  filter_upwards [hl,hh] with z hl hh
  apply jet_eq_of_germ
  change _ =ᶠ[𝓝 (loc z.2)] _
  have h₁ : Continuous (fun w : Domain => Real.pi-w.1) := continuous_const.sub continuous_fst
  filter_upwards [(continuous_fst.tendsto (loc z.2)).eventually (lt_mem_nhds hl),
    (h₁.tendsto (loc z.2)).eventually (lt_mem_nhds hh)] with w hL hH
  exact (metric_core (he z.1) (hr z.1) hL.le hH.le _ _).symm

include hr₀ in
theorem metric_scalar (i j : Idx) :
    ScalarJet p (fun n => metricField Y he hr n i j) (back i j) := by
  apply scalar_of_moves (G:=fun n => metricAt Y n (ε n) (r n) i j)
    (g:=metricBase (u^2) i j)
  · exact fun _ _ _ _ => rfl
  · intro s hs p
    rw [metricBase,sixBase_eq Y,sixBase_eq Y,metric_ref hs]
  · exact metric_moves Y he hr hr₀ p i j

include hr₀ in
theorem background_limit : TwoJet p (metricField Y he hr) back := by
  have h := metric_scalar Y he hr hr₀ p
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

theorem pole_limit (s : Side) (i j : Idx) (p : Pt) :
    ScalarJet p (fun n => smoothR (liftAt_smooth Y n s i j))
      (smoothR (liftBase_smooth Y s i j)) := by
  apply scalar_of_moves (G:=fun n => liftAt Y n s i j) (g:=liftBase (u^2) s i j)
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro k r
    exact lift_moves Y tendsto_fst (moving_tangent p k r) (fun z => ⟨z.2.2,rfl⟩) s i j

variable {Y} (e : Y.Active)

theorem TT_limit : ScalarJet p (fun n => liftR (tt_reg e n)) (physical First9.width).h := by
  apply scalar_of_moves (G:=radial Y) (g:=radialBase (sq_pos_of_pos Y.hu))
  · exact fun n _ h q => (first_TT e n h q).symm
  · exact fun t _ q => radialBase_eq _ t q
  · intro i r
    exact radial_moves Y tendsto_fst (moving_tangent p i r) (fun z => ⟨z.2.2,rfl⟩)


variable {a : ℝ} (ha : 0 < a)

theorem entry_limit (k i : Idx) :
    ScalarJet p (fun n => entry ha (amplitude n) k i) (entry ha 0 k i) := by
  apply scalar_of_moves (G:=fun n w => covar a k i (amplitude n,w)) (g:=fun w => covar a k i (0,w))
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro r s
    have hz := moving_tangent p r s
    have hx := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
    exact ((moves_const (decays.comp tendsto_fst)).prod hx).map (contDiff_infty.mp (covar_smooth ha k i) 2)

theorem mix_limit (δ : ℝ) (i j : Idx) :
    ScalarJet p (fun n => mixForm ha (amplitude n) δ i j) (mixForm ha 0 δ i j) := by
  have h := entry_limit p ha
  have g (k l : Idx) := ((h k i).mul (h l j)).add ((h l i).mul (h k j))
  exact ((((fixed_scalar p (liftR First9.ti_regular)).mul (g 0 2)).add
      ((fixed_scalar p (liftR First9.tj_regular)).mul (g 0 3))).add
      ((fixed_scalar p (liftR (Mix.ki_regular δ))).mul (g 1 2))).add
      ((fixed_scalar p (liftR (Mix.kj_regular δ))).mul (g 1 3))

theorem first_scalar (i j : Idx) :
    ScalarJet p (fun n => firstField e n i j) (firstBase Y i j) := by
  have hl := pole_limit Y .minus i j p
  have hr := pole_limit Y .plus i j p
  have hd (k : Idx) := fixed_scalar p (scalar (unitFrame k).dt)
  exact ((hl.add hr).add (((TT_limit p e).mul (hd i)).mul (hd j))).add
    (mix_limit p (sq_pos_of_pos Y.hu) width i j)

theorem first_limit : TwoJet p (firstField e) (variation (physical width) normalBlock) := by
  rw [← firstBase_eq Y]
  have h := first_scalar p e
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

end Twisted.Pass.Band
end

import FamBudgetAngles

/-! Joint smoothness and uniform finite-order control of the two normal
angle shifts. The allowable parameter may depend on the frequency. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Schedule.Spin.Normal
open Glide Filter Topology Real BandRealization LabelExtension

variable {n : ℕ} {u : ℝ} {d : Data} (h : Setup n d u)

def reprAngle (i : Side) (z : ℝ × Atlas.X) :=
  onLabel (fun t q => shift h i (t-π/2) q) z

theorem smooth_repr (i : Side) (k : ℕ) :
    ContDiffOn ℝ k (reprAngle h i) regularLabels := by
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  have hc : Continuous (fun y : ℝ × Atlas.X => m y.2) :=
    (smooth_m 0).continuous.comp continuous_snd
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · obtain ⟨U,hsU,hU⟩ := exists_chart (sq_pos_of_pos h.positive) (amplitude n) q hq.2
    let V := fun y : ℝ × Atlas.X => (y.1-π/2,U y.2)
    have hV : ContDiffAt ℝ k V (t,x) :=
      (contDiffAt_fst.sub contDiffAt_const).prodMk ((hsU k).comp (t,x) contDiffAt_snd)
    have hz : (V (t,x)).2.1 ≠ 0 := by
      change (U q.val).1 ≠ 0
      rw [(hU q hq.2).1]
      exact h.chart.avoids _ hq
    have ht : |(V (t,x)).1| < 2 := by
      change |t-π/2| < 2
      exact abs_lt.mpr (by constructor <;> linarith [hx.1.1,hx.1.2,Real.pi_lt_four])
    have hs := (arg_smooth hz ht i u d.δ (order n/2) k).comp (t,x) hV
    refine hs.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    have he : ∀ᶠ y in 𝓝 (t,x), m y.2 ∈ zone (u^2) :=
      (hc.tendsto (t,x)).eventually ((zone_open _).mem_nhds hq)
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : (U y.2).1 ∈ h.chart.W := by rw [(hU l h₂.2).1]; exact h₂
    have h₄ : h.chart.project (U y.2) = l := (hU l h₂.2).2
    have hu := shift_chart h i (y.1-π/2) h₃
    rw [h₄] at hu
    exact (onLabel_eq _ y.1 l).trans hu
  · have hn : ¬support u d.δ (m x) := fun hs => hq (support_zone h.positive h.small hs)
    have hs : IsClosed {a : ℝ | support u d.δ a} :=
      (isClosed_le continuous_const continuous_id.abs).inter
        (isClosed_le continuous_id.abs continuous_const)
    have he : ∀ᶠ y in 𝓝 (t,x), ¬support u d.δ (m y.2) :=
      (hc.tendsto (t,x)).eventually (hs.isOpen_compl.mem_nhds hn)
    refine (contDiffAt_const (c := (0:ℝ))).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : ¬support u d.δ (d.b.clairaut l) := by rw [h.level]; exact h₂
    exact (onLabel_eq _ y.1 l).trans (argument_zero h.positive h.small h₃ _ _ _)

def pair (t : ℝ) (x : Atlas.X) : Atlas.X :=
  let z := project (t+π/2,x)
  ![reprAngle h .minus z,reprAngle h .plus z,0,0]

theorem pair_eq (t : ℝ) (q : Label) :
    pair h t q.val = ![shift h .minus t q,shift h .plus t q,0,0] := by
  simp only [pair,project_eq,reprAngle,onLabel_eq,add_sub_cancel_right]

theorem pair_zero : pair h 0 = fun _ => (0:Atlas.X) := by
  funext x i
  fin_cases i <;> simp [pair,reprAngle,project,onLabel,shift,initial]

theorem smooth_pair (j : ℕ) (q : Label) :
    ContDiffAt ℝ j (Function.uncurry (pair h)) (0,q.val) := by
  let p := (0+π/2,q.val)
  have ht : regular p.1 := by
    change 0 < 0 + π/2 ∧ 0+π/2 < π
    constructor <;> linarith [Real.pi_pos]
  have hp : 0 < square p.2 := by
    rw [show square p.2 = 1 from q.property]; norm_num
  have hh (i : Side) : ContDiffAt ℝ j
      (fun z : ℝ × Atlas.X => reprAngle h i (project (z.1+π/2,z.2))) (0,q.val) := by
    have hs := ((smooth_repr h i j _ (project_mem ht hp)).comp p
      (project_smooth j p hp).contDiffWithinAt
      (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hp)
    exact hs.comp (0,q.val) (f := fun z : ℝ × Atlas.X => (z.1+π/2,z.2)) (by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp only [Function.uncurry,pair] <;>
    first | exact hh .minus | exact hh .plus | exact contDiffAt_const

def Small (k : ℕ) (ε t : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ q : Label, ‖iteratedFDeriv ℝ i (pair h t) q.val‖ < ε

theorem eventually_small {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Small h k ε t := by
  have hi (i : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q : Label,
      ‖iteratedFDeriv ℝ i (pair h t) q.val‖ < ε := by
    apply eventually_all_labels
    intro q
    rw [← nhds_prod_eq]
    have hd := (smooth_spatial (fun j => smooth_pair h j q) i 0).continuousAt
    have hc := hd.comp (x := ((0:ℝ),q)) (f := fun z : ℝ × Label => (z.1,z.2.val))
      (by fun_prop)
    refine hc.norm.eventually (gt_mem_nhds (show ‖iteratedFDeriv ℝ i (pair h 0) q.val‖ < ε from ?_))
    change ‖iteratedFDeriv ℝ i (pair h 0) q.val‖ < ε
    rw [pair_zero]
    cases i <;> simp [he]
  have hb := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (k+1)))).mpr
    (fun i _ => hi i)
  filter_upwards [hb] with t ht
  exact fun i hle => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

theorem selected {ρ ε : ℝ} (n k : ℕ) (B R : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (hd : u < ρ/2) (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q t) :
    ∃ t, ∃ ht : 0 < t, t < min 1 ε ∧ Small (initialSetup n hu hρ hs hd) k ε t ∧
    ∃ X : Plan n u ρ B (smallChoice t ht), R < X.L ∧ Q (1/X.L) ∧
      Close X.G k ε (1/X.L) ∧ Close X.G k ε (-(1/X.L)) := by
  let h := initialSetup n hu hρ hs hd
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), Small h k ε t :=
    (eventually_small h he k).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < min 1 ε :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (lt_min zero_lt_one he))] with t ht hu
      exact ⟨ht,hu⟩
  obtain ⟨t,⟨ht,ht'⟩,hs'⟩ := (hl.and hsmall).exists
  let p := smallChoice t ht
  let f := (h.isotopy p).G
  have hc := close_gluing h p k he
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hz : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → Q s ∧ Close f k ε s ∧ Close f k ε (-s) := by
    filter_upwards [hQ,hc,hn.eventually hc] with s h₁ h₂ h₃
    exact fun hp => ⟨h₁ hp,h₂,h₃⟩
  obtain ⟨X,hL,hT,_⟩ := Plan.exists_plan n p B R hu hρ hs hd he hz
  exact ⟨t,ht,ht',hs',X,hL,hT⟩

end Twisted.Schedule.Spin.Normal

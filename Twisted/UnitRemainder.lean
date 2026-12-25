import Twisted.FrameNormalization
import Twisted.CompactTaylor

/-!
# Uniform remainder from bounded orthonormal frames

The Taylor cover is required only on the unit frames of the background
over the four closed coordinate balls. Covariance is used at the single
metric parameter under test. Thus no smooth dependence of the selected
chart or normalized frame on that parameter is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Twisted.Motion

def ChartCovariance : Prop :=
  ∀ (m h : Atlas.Tensor), Atlas.IsMetric m h → ∀ f : Atlas.Frame,
    ∃ f' : Atlas.Frame, f'.point ∈ Metric.closedBall (0:Atlas.X) 1 ∧
      Atlas.SamePoint f'.chart f'.point f.chart f.point ∧
      Atlas.sec m h f' = Atlas.sec m h f

def UnitCover (d : Data) (k : Atlas.Tensor) (a : FieldOnCylinder) (L B : ℝ) : Prop :=
  ∃ ρ δ C : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < C ∧ ∀ c x (hx : x ∈ Atlas.unitFrames d.g c),
    let f := Atlas.unitFrame d.g c x hx
    let K := familySectional d k
    Far (fun s => K s f) ρ δ C ∨ Core (fun s => K s f) ρ L C ∨
      ∃ (p : GraphPath d f) (g : ℝ),
        ScalarGraph p K (a p.t p.q) g (d.b.lin k p.t p.q) ρ B C

variable {d : Data} {k inv : Atlas.Tensor} {a : FieldOnCylinder} {L B : ℝ}

/-- Apply the compact Taylor theorem with just the chart-indexed unit
frames. The two compact parameter spaces can be unrelated. -/
theorem UnitCover.of_compact {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {R : ℝ} (A : CompactLines P R) (G : CompactLines Y R) (hR : 0 < R)
    (fixed : ∀ c x (hx : x ∈ Atlas.unitFrames d.g c),
      A.Represents (fun s => familySectional d k s (Atlas.unitFrame d.g c x hx)))
    (localCover : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R/2 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ c x (hx : x ∈ Atlas.unitFrames d.g c),
        let f := Atlas.unitFrame d.g c x hx
        δ ≤ familySectional d k 0 f ∨
          NearJets G d f (familySectional d k) a (d.b.lin k) ρ L B) :
    UnitCover d k a L B := by
  let I := Σ c : Atlas.Chart, {x : Atlas.Triple // x ∈ Atlas.unitFrames d.g c}
  let frame (i : I) := Atlas.unitFrame d.g i.1 i.2.val i.2.property
  have hfix : ∀ i, A.Represents (fun s => familySectional d k s (frame i)) :=
    fun i => fixed i.1 i.2.val i.2.property
  have hnear : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R/2 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ familySectional d k 0 (frame i) ∨
        NearJets G d (frame i) (familySectional d k) a (d.b.lin k) ρ L B := by
    intro ρ hρ hr
    obtain ⟨δ,hδ,hcov⟩ := localCover ρ hρ hr
    exact ⟨δ,hδ,fun i => hcov i.1 i.2.val i.2.property⟩
  obtain ⟨ρ,δ,C,hρ,hδ,hC,_,_,hcov⟩ := compactTaylorCover A G hR d frame
    (familySectional d k) a (d.b.lin k) L B hfix hnear
  exact ⟨ρ,δ,C,hρ,hδ,hC,fun c x hx => hcov ⟨c,⟨x,hx⟩⟩⟩

/-- Chart covariance and Gram-Schmidt transfer the value of the tested
sectional curvature to one of the bounded unit frames. -/
theorem ChartCovariance.unitRepresentative (cov : ChartCovariance)
    (hg : Atlas.IsMetric d.g inv) (hh : Atlas.Variation d.h₁) (hk : Atlas.Variation k)
    {s : ℝ} (hm : Atlas.IsMetric (Atlas.family d.g d.h₁ k s)
      (Atlas.inverseField (Atlas.family d.g d.h₁ k s))) (f : Atlas.Frame) :
    ∃ c x, ∃ hx : x ∈ Atlas.unitFrames d.g c,
      Atlas.SamePoint c x.1 f.chart f.point ∧
      familySectional d k s (Atlas.unitFrame d.g c x hx) = familySectional d k s f := by
  obtain ⟨f',hp,hpt,he⟩ := cov _ _ hm f
  obtain ⟨x,hx,hp',hline⟩ := hg.normalize_frame_family f' hp
  refine ⟨f'.chart,x,hx,?_,?_⟩
  · rw [hp']
    exact hpt
  · exact (congrFun (hline d.h₁ k hh hk) s).symm.trans he

/-- Convert the scalar graph estimate at a bounded frame into the
existential moving-plane estimate at any frame of the same point and
sectional curvature. The minimum is attained in the encoded tilt model. -/
private theorem scalarGraph_transfer {f u : Atlas.Frame} {p : GraphPath d u}
    {ρ C s g : ℝ}
    (h : ScalarGraph p (familySectional d k) (a p.t p.q) g (d.b.lin k p.t p.q) ρ B C)
    (hpt : Atlas.SamePoint u.chart u.point f.chart f.point)
    (he : familySectional d k s u = familySectional d k s f)
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hs : 0 < s) (hr : s < ρ) :
    ∃ t q ξ₁ ξ₂ η₁ η₂, regular t ∧
      Atlas.SamePoint (d.b.chart t q) (d.b.point t q) f.chart f.point ∧
      s^2 * ((scalarJet (a t q) (d.Q t q)).eval ξ₁ ξ₂ η₁ η₂ + d.b.lin k t q) -
        C * (B+1)^3 * s^3 ≤ familySectional d k s f := by
  obtain ⟨p',_,_,hon⟩ := h.onGraph
  have hest := hon.estimate (by norm_num) hB hC hs hr
  let j := scalarJet (a p.t p.q) (d.Q p.t p.q)
  obtain ⟨ξ₁,ξ₂,η₁,η₂,heq⟩ := (Radial.tilt_minimum 0 0 j.first j.second).2
  have hmin : j.eval ξ₁ ξ₂ η₁ η₂ = j.minimum := by
    unfold TiltJet.eval TiltJet.minimum
    rw [heq]
  refine ⟨p.t,p.q,ξ₁,ξ₂,η₁,η₂,p.regularity,p.point.trans hpt,?_⟩
  change s^2 * (j.eval ξ₁ ξ₂ η₁ η₂ + d.b.lin k p.t p.q) -
    C * (B+1)^3 * s^3 ≤ familySectional d k s f
  rw [hmin,← he]
  exact hest

/-- The common interval is intersected with the open metric interval
and the scalar smallness conditions for the far and core estimates. -/
theorem UnitCover.remainder (cover : UnitCover d k a L B) (cov : ChartCovariance)
    (hg : Atlas.IsMetric d.g inv) (hh : Atlas.Variation d.h₁) (hk : Atlas.Variation k)
    (ha : ∀ t q, regular t → d.Q t q ≤ a t q) (hL : 0 < L) (hB : 1 ≤ B) :
    Nonempty (Remainder d k) := by
  obtain ⟨ρ,δ,C,hρ,hδ,hC,hcov⟩ := cover
  obtain ⟨r₀,hr₀,hm⟩ := hg.open_family hh hk
  have hd : 0 < C+1 := by positivity
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let r := min r₀ (min ρ (min 1 (min (δ/(C+1)) (1/(C+1)))))
  have hr : 0 < r :=
    lt_min hr₀ (lt_min hρ (lt_min zero_lt_one (lt_min (div_pos hδ hd) (div_pos zero_lt_one hd))))
  have hmetric (s : ℝ) (hs : 0 < s) (hs' : s < r) :
      Atlas.IsMetric (Atlas.family d.g d.h₁ k s)
        (Atlas.inverseField (Atlas.family d.g d.h₁ k s)) := by
    exact hm s (by rw [abs_of_pos hs]; exact (lt_min_iff.mp hs').1)
  refine ⟨{
    radius := r
    radius_pos := hr
    C := C * (B+1)^3
    C_nonneg := by positivity
    inv := fun s => Atlas.inverseField (Atlas.family d.g d.h₁ k s)
    metric := hmetric
    jet := fun t q => scalarJet (a t q) (d.Q t q)
    identify := fun t q ht => (scalarJet_minimum (ha t q ht)).symm
    moving := ?_ }⟩
  intro s hs hs' f
  have hr' := (lt_min_iff.mp hs').2
  obtain ⟨hsρ,hrest⟩ := lt_min_iff.mp hr'
  obtain ⟨hs₁,hrest'⟩ := lt_min_iff.mp hrest
  obtain ⟨hsδ,hsC⟩ := lt_min_iff.mp hrest'
  have hδ' := ((lt_div_iff₀ hd).mp hsδ).le
  have hc : C*s ≤ 1 := by linarith only [(lt_div_iff₀ hd).mp hsC,hs]
  obtain ⟨c,x,hx,hpt,he⟩ := cov.unitRepresentative hg hh hk (hmetric s hs hs') f
  rcases hcov c x hx with hfar | hcore | ⟨p,g,hgraph⟩
  · exact Or.inl ((hfar.estimate hC.le hs hsρ hs₁.le hδ').trans_eq he)
  · exact Or.inl ((hcore.estimate hL hC.le hs hsρ hc).trans_eq he)
  · exact Or.inr (scalarGraph_transfer hgraph hpt he hB hC.le hs hsρ)

end Twisted.Motion
end

import FamLeafUnique

/-! Regular coframe computations can be carried out on the cylinder.
No input is needed about perturbed sectional curvature on unknown flat
planes or about the first derivative in arbitrary tensor directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.LeafChart
open Atlas Weighted Glide Hopf Hopf.AngularCharts Filter Topology LabelExtension
open scoped ContDiff

def fixed (d : Data) (t : ℝ) (q : Label) :=
  quadraticAt d.g d.h₁ 0 (d.b.chart t q) (d.b.point t q,d.b.T t q,d.b.X t q)

structure Coefficients (d : Data) (κ C R : ℝ) (P : Probe.Domain → Probe) where
  lower : ℝ → ℝ
  pos : ∀ t, regular t → 0 < lower t
  cont : ∀ t, regular t → ContinuousAt lower t
  core : ∀ c p, p ∈ Metric.closedBall (0 : X) 1 → Atlas.w p = 0 →
    Nonempty (Coframe d.g d.h₁ κ C c p)
  axis : ∀ t, regular t → ∀ q : Label, (P (t,q.val)).fixed = fixed d t q
  bound : ∀ t, regular t → ∀ q : Label, |fixed d t q| ≤ R
  symm : ∀ t, regular t → ∀ q : Label, ∀ v w, (P (t,q.val)).B v w = (P (t,q.val)).B w v
  realize : ∀ t, regular t → ∀ q c p, SamePoint (d.b.chart t q) (d.b.point t q) c p →
    p ∈ Metric.closedBall (0 : X) 1 →
    ∃ A : Coframe d.g d.h₁ κ C c p, (∀ v, A.B v = (P (t,q.val)).B v v) ∧
      A.H = (P (t,q.val)).H ∧ lower t ≤ A.x ∧ lower t ≤ A.W₀

namespace Coefficients
variable {d : Data} {κ C R : ℝ} {P : Probe.Domain → Probe}
  (F : Coefficients d κ C R P) {A : ℝ → Label ≃ Label}
  (ang : AngularCharts d.b A) (hi : SmoothInverse A)

include F in
theorem controlled (hk : 0 < κ) (z : Probe.Domain) (hz : z ∈ regularLabels) :
    Probe.Controlled κ C R (P z) := by
  obtain ⟨t,x⟩ := z
  let q : Label := ⟨x,hz.2⟩
  have ht : regular t := hz.1
  obtain ⟨c,p,hp,hp'⟩ := bounded_representative (d.b.chart t q) (d.b.point t q)
  obtain ⟨B,hB,hH,hx,hw⟩ := F.realize t ht q c p hp hp'
  have he : B.B = fun v => (P (t,x)).B v v := funext hB
  refine ⟨?_,(congrArg abs (F.axis t ht q)).trans_le (F.bound t ht q),
    B.x,B.W₀,B.radius,B.weight,he ▸ B.blocks,hH ▸ B.rows⟩
  intro v hv
  by_contra! h
  have h' : B.B v ≤ 0 := (hB v).trans_le h
  have hl := F.pos t ht
  have hs := (B.coercive hk (F.pos t ht) hx hw v).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h')
  apply hv
  funext i
  exact pow_eq_zero (le_antisymm ((Finset.single_le_sum (f:=fun j => (v j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hs) (sq_nonneg _))

include F ang in
theorem adapted : Adapted d.g d.h₁ κ C := by
  intro c p hp
  by_cases hw : Atlas.w p = 0
  · exact F.core c p hp hw
  obtain ⟨ht,hr⟩ := ang.cover c hw
  exact ⟨(F.realize _ ht _ _ _ hr hp).choose⟩

theorem continuous {Z : Probe.Domain → Probe} (h : Probe.Regular Z) :
    ContinuousOn Z regularLabels := by
  intro x hx
  exact Probe.tendsto (fun u v => (h.matrix u v 0).continuousOn x hx)
    (fun i j => (h.row i j 0).continuousOn x hx) ((h.fixed 0).continuousOn x hx)

def localData (h : Probe.Regular P) (c : Chart) (x : Triple) (hw : Atlas.w x.1 ≠ 0)
    (ang' : AngularCharts d.b A) (hi' : SmoothInverse A) (F' : Coefficients d κ C R P) :
    Probe.Local d κ C c x := by
  let f := inverseMap A c
  have hs := (inverseMap_smooth hi' c hw).continuousAt
  have hm := w_smooth.continuous.continuousAt.eventually_ne hw
  have he : ∀ᶠ p in 𝓝 x.1, f p ∈ regularLabels := by
    filter_upwards [hm] with p hp
    unfold f
    rw [inverseMap_eq _ c hp]
    exact ⟨time_regular c hp,(inverseLabel A c p hp).property⟩
  have hh := F'.pos _ (time_regular c hw)
  have hl := (F'.cont _ (time_regular c hw)).comp (time_smooth c hw).continuousAt
  refine ⟨P ∘ f,(continuous h _ he.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hs.tendsto,he⟩),he.mono fun p hp => h.pd _ hp,
    F'.lower (time c x.1)/2,half_pos hh,?_⟩
  filter_upwards [hm,hl.eventually (lt_mem_nhds (half_lt_self hh))] with p hp hlt
  intro hb
  have hh' : F'.lower (time c x.1)/2 ≤ F'.lower (time c p) := le_of_lt hlt
  have ht := time_regular c hp
  let q := inverseLabel A c p hp
  obtain ⟨B,hB,hH,hx,hw⟩ := F'.realize _ ht q c p (ang'.cover c hp).2 hb
  simp only [Function.comp_apply,f,inverseMap_eq _ c hp]
  exact ⟨B,hB,hH,F'.symm _ ht q,hh'.trans hx,hh'.trans hw⟩

end Coefficients
end Twisted.LeafChart
end

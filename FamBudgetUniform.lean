import FamBudgetBridge
import FamBandDescent

/-! Uniform spatial C^k smallness of the contact gluing on the actual
sphere of spin labels. Derivatives are taken in the fixed radial extension
near the sphere, with no parameter-dependent change of coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Schedule.Spin
open Glide Resonant Hopf.AngularCharts LabelExtension Filter Topology Weighted
open scoped ContDiff

theorem smooth_spatial {H : ℝ → Atlas.X → Atlas.X} {p : ℝ × Atlas.X}
    (h : ∀ n : ℕ, ContDiffAt ℝ n (Function.uncurry H) p) (k n : ℕ) :
    ContDiffAt ℝ n (fun z : ℝ × Atlas.X => iteratedFDeriv ℝ k (H z.1) z.2) p := by
  induction k generalizing n with
  | zero =>
    exact (h n).continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ Atlas.X Atlas.X).symm :
        _ →L[ℝ] Atlas.X [×0]→L[ℝ] Atlas.X)
  | succ k ih =>
    let f := fun z : ℝ × Atlas.X => iteratedFDeriv ℝ k (H z.1)
    let φ := fun z : (ℝ × Atlas.X) × Atlas.X => (z.1.1,z.2)
    have hf : ContDiffAt ℝ (↑n + 1) (Function.uncurry f) (p,p.2) := by
      have he : ContDiffAt ℝ (↑n + 1) (fun z : ℝ × Atlas.X =>
          iteratedFDeriv ℝ k (H z.1) z.2) p := by simpa using ih (n+1)
      exact he.comp (p,p.2) (f := φ) (by unfold φ; fun_prop)
    have hd := ContDiffAt.fderiv (f := f) (g := Prod.snd) hf
      (contDiffAt_snd (n := (n:WithTop ℕ∞))) le_rfl
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Atlas.X) Atlas.X).symm :
        _ →L[ℝ] Atlas.X [×(k+1)]→L[ℝ] Atlas.X)

def extend (G : ℝ → Label → Label) (t : ℝ) (x : Atlas.X) : Atlas.X :=
  onSphere (fun s q => (G (s-Real.pi/2) q).val) (project (t+Real.pi/2,x))

theorem extend_eq (G : ℝ → Label → Label) (t : ℝ) (q : Label) :
    extend G t q.val = (G t q).val := by
  rw [extend,project_eq,onSphere_eq,add_sub_cancel_right]

def Close (G : ℝ → Label → Label) (k : ℕ) (ε t : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ q : Label,
    dist (iteratedFDeriv ℝ i (extend G t) q.val)
      (iteratedFDeriv ℝ i (extend G 0) q.val) < ε

theorem eventually_close {G : ℝ → Label → Label}
    (h : ∀ n : ℕ, ContDiffOn ℝ n (onSphere fun t q => (G (t-Real.pi/2) q).val) regularLabels)
    {ε : ℝ} (he : 0 < ε) (k : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), Close G k ε t := by
  have hh (n : ℕ) (q : Label) : ContDiffAt ℝ n (Function.uncurry (extend G)) (0,q.val) := by
    let p := (0+Real.pi/2,q.val)
    have ht : regular p.1 := by
      change 0 < 0 + Real.pi/2 ∧ 0+Real.pi/2 < Real.pi
      constructor <;> linarith [Real.pi_pos]
    have hp : 0 < square p.2 := by
      rw [show square p.2 = 1 from q.property]; norm_num
    have hs := ((h n _ (project_mem ht hp)).comp p (project_smooth n p hp).contDiffWithinAt
      (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hp)
    exact hs.comp (0,q.val) (f := fun z : ℝ × Atlas.X => (z.1 + Real.pi/2,z.2)) (by fun_prop)
  have hi (i : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q : Label,
      dist (iteratedFDeriv ℝ i (extend G t) q.val)
        (iteratedFDeriv ℝ i (extend G 0) q.val) < ε := by
    apply eventually_all_labels
    intro q
    rw [← nhds_prod_eq]
    have hd := (smooth_spatial (fun n => hh n q) i 0).continuousAt
    have h₁ := hd.comp (x := ((0:ℝ),q)) (f := fun z : ℝ × Label => (z.1,z.2.val))
      (by fun_prop)
    have h₂ := hd.comp (x := ((0:ℝ),q)) (f := fun z : ℝ × Label => ((0:ℝ),z.2.val))
      (by fun_prop)
    exact (h₁.dist h₂).eventually (gt_mem_nhds (by simp [he]))
  have hb := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (k+1)))).mpr
    (fun i _ => hi i)
  filter_upwards [hb] with t ht
  exact fun i hle => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

variable {n : ℕ} {u ρ B : ℝ} {p : Choice}

theorem close_gluing {d : Data} (h : Setup n d u) (p : Choice)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), Close (h.isotopy p).G k ε t := by
  apply eventually_close _ he k
  intro j
  let c := h.chart
  exact smooth_descent (P := amplitude n) (sq_pos_of_pos h.positive) c rfl rfl h.level
    (c.contact_generator p (frequency_pos n) (c.flow p (frequency_pos n)))
    (contDiff_id.sub contDiff_const) j

variable {Q : ℕ → ℝ → Prop}

/-- At the nth index both gluing directions can be made close to the
identity in every spatial derivative through order n + 4. -/
def Series.control (X : Series u ρ B Q) : Prop :=
  ∀ n, Close (X.x n).G (n+4) (tolerance n) (1/(X.x n).L) ∧
    Close (X.x n).G (n+4) (tolerance n) (-(1/(X.x n).L))

theorem controlled_series (B : ℝ) (hu : 0 < u) (hρ : 0 < ρ)
    (hs : ρ < 1/4) (h : u < ρ/2)
    (hQ : ∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) :
    ∃ X : Series u ρ B Q, X.control := by
  let V := fun n => ((initialSetup n hu hρ hs h).isotopy (angles n)).G
  let W := fun n t => Close (V n) (n+4) (tolerance n) t
  have hw (n) : ∀ᶠ t in 𝓝 (0:ℝ), W n t :=
    close_gluing (initialSetup n hu hρ hs h) (angles n) (n+4) (tol_pos n)
  let T := fun n t => Q n t ∧ W n t ∧ W n (-t)
  have hT (n) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → T n t := by
    have ht : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [hQ n,hw n,ht.eventually (hw n)] with t hq hv hz
    exact fun h' => ⟨hq h',hv,hz⟩
  obtain ⟨Y⟩ := series_exists B hu hρ hs h hT
  exact ⟨⟨Y.x,Y.large,Y.near,fun n => (Y.admissible n).1⟩,fun n => (Y.admissible n).2⟩

theorem Series.converges (X : Series u ρ B Q) (hc : X.control)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Close (X.x n).G k ε (1/(X.x n).L) ∧
      Close (X.x n).G k ε (-(1/(X.x n).L)) := by
  filter_upwards [eventually_ge_atTop k,tol_limit.eventually (gt_mem_nhds he)] with n hn ht
  exact ⟨fun i hi q => lt_trans ((hc n).1 i (by omega) q) ht,
    fun i hi q => lt_trans ((hc n).2 i (by omega) q) ht⟩

theorem standard_of_controlled_matching
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1/4 →
      ∃ (u κ C R : ℝ) (Q : ℕ → ℝ → Prop), 0 < u ∧ u < ρ/2 ∧
      (∀ n, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Q n t) ∧
      ∀ X : Series u ρ (R + ceilingLoss κ C) Q, X.control →
        ∃ (D : ℕ → Data) (f : Sequence (u^2) κ C R D),
          ∃ᶠ n in atTop, Nonempty (Fits f n (X.x n))) :
    Atlas.StandardTarget := by
  obtain ⟨ρ,hρ,hs,_,hbase⟩ := Geo.one_band
  obtain ⟨u,κ,C,R,Q,hu,hd,hQ,hm⟩ := h ρ hρ hs
  obtain ⟨X,hc⟩ := controlled_series (R + ceilingLoss κ C) hu hρ hs hd hQ
  obtain ⟨D,f,hf⟩ := hm X hc
  exact hbase ρ hρ le_rfl (assembled X f hf)

end Twisted.Schedule.Spin

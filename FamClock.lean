import Twisted

/-! A global smooth parametric time change. The parameter may include the
deformation size, so smoothness holds through the round limit. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Twisted.Glide
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def elapsed (f : ℝ × E → ℝ) (u : ℝ) (x : E) := ∫ s in (0:ℝ)..u, f (s,x)

theorem elapsed_smooth {f : ℝ × E → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × E => elapsed f p.1 p.2) := by
  let F := fun p : ℝ × ℝ × E => f (p.1 * p.2.1,p.2.2) * p.2.1
  have hF (k : ℕ) : ContDiff ℝ k F :=
    ((h k).comp ((contDiff_fst.mul contDiff_snd.fst).prodMk contDiff_snd.snd)).mul contDiff_snd.fst
  convert smooth_label_integral 0 1 n hF using 1
  funext p
  have hc : Continuous (fun s => f (s,p.2)) :=
    (h 0).continuous.comp (Continuous.prodMk_left p.2)
  simpa [F,elapsed,Function.comp_def] using
    (intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
      (f:=fun s : ℝ => s*p.1) (f':=fun _ => p.1)
      (fun s _ => by simpa using (hasDerivAt_id' s).mul_const p.1)
      continuousOn_const hc).symm

theorem elapsed_deriv {f : ℝ × E → ℝ} (h : Continuous f) (u : ℝ) (x : E) :
    HasDerivAt (fun s => elapsed f s x) (f (u,x)) u := by
  have hc : Continuous (fun s => f (s,x)) := h.comp (Continuous.prodMk_left x)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

structure Clock (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  rate : ℝ × V → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n rate
  lower : ∀ p, 1 ≤ rate p

namespace Clock
variable (c : Clock E)
def time := elapsed c.rate

@[simp] theorem zero (x : E) : c.time 0 x = 0 := by simp [time, elapsed]

theorem derivTime (u : ℝ) (x : E) :
    HasDerivAt (fun s => c.time s x) (c.rate (u,x)) u :=
  elapsed_deriv (c.smooth 0).continuous u x

theorem increasing (x : E) : StrictMono (fun u => c.time u x) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(c.derivTime t x).deriv]
  exact lt_of_lt_of_le zero_lt_one (c.lower _)

theorem onto (t : ℝ) (x : E) : ∃ u, c.time u x = t := by
  have h (s : ℝ) := (c.derivTime s x).sub (hasDerivAt_id' s)
  have hm : Monotone (fun s => c.time s x - s) := by
    apply monotone_of_deriv_nonneg (fun s => (h s).differentiableAt)
    intro s
    rw [(h s).deriv]
    exact sub_nonneg.mpr (c.lower _)
  have hc : Continuous (fun s => c.time s x) := continuous_iff_continuousAt.mpr
    fun s => (c.derivTime s x).continuousAt
  rcases le_total 0 t with h0 | h0
  · obtain ⟨u,_,hu⟩ := intermediate_value_Icc h0 hc.continuousOn (show
      t ∈ Icc (c.time 0 x) (c.time t x) from
      ⟨by simpa using h0, by simpa [sub_nonneg] using hm h0⟩)
    exact ⟨u,hu⟩
  · obtain ⟨u,_,hu⟩ := intermediate_value_Icc h0 hc.continuousOn (show
      t ∈ Icc (c.time t x) (c.time 0 x) from
      ⟨by simpa [sub_nonpos] using hm h0, by simpa using h0⟩)
    exact ⟨u,hu⟩

def read (t : ℝ) (x : E) : ℝ := (c.onto t x).choose

@[simp] theorem time_read (t : ℝ) (x : E) : c.time (c.read t x) x = t :=
  (c.onto t x).choose_spec

@[simp] theorem read_time (u : ℝ) (x : E) : c.read (c.time u x) x = u :=
  (c.increasing x).injective (c.time_read _ _)

@[simp] theorem read_zero (x : E) : c.read 0 x = 0 := by simpa using c.read_time 0 x

def map (p : ℝ × E) := (c.time p.1 p.2,p.2)
def inv (p : ℝ × E) := (c.read p.1 p.2,p.2)
theorem map_smooth (n : ℕ) : ContDiff ℝ n c.map :=
  (elapsed_smooth c.smooth n).prodMk contDiff_snd

theorem left_inv (p : ℝ × E) : c.inv (c.map p) = p := by simp [inv,map]
theorem right_inv (p : ℝ × E) : c.map (c.inv p) = p := by simp [inv,map]

theorem nonsingular (p : ℝ × E) :
    ∃ L : (ℝ × E) ≃L[ℝ] (ℝ × E), HasFDerivAt c.map (L : (ℝ × E) →L[ℝ] (ℝ × E)) p := by
  have hf := ((c.map_smooth 1).differentiable (by simp) p).hasFDerivAt
  let D := fderiv ℝ c.map p
  have hs : (ContinuousLinearMap.snd ℝ ℝ E).comp D = ContinuousLinearMap.snd ℝ ℝ E :=
    hf.snd.unique hasFDerivAt_snd
  have ht : D (1,0) = (c.rate p,0) :=
    ((show HasFDerivAt c.map D (p.1,p.2) from hf).comp_hasDerivAt (l := c.map) (l' := D) (f := fun r => (r,p.2)) p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).unique
      ((c.derivTime p.1 p.2).prodMk (hasDerivAt_const p.1 p.2))
  have hi : LinearMap.ker D.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨r,x⟩ h
    change D (r,x) = 0 at h
    have hx : (D (r,x)).2 = x := DFunLike.congr_fun hs (r,x)
    rw [h] at hx
    change (0 : E) = x at hx
    subst x
    rw [show (r,(0:E)) = r • ((1:ℝ),(0:E)) by simp, map_smul, ht] at h
    have hr : r * c.rate p = 0 := congrArg Prod.fst h
    have hh := (mul_eq_zero.mp hr).resolve_right (ne_of_gt (lt_of_lt_of_le zero_lt_one (c.lower _)))
    simp [hh]
  have hu := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp hi)
  exact ⟨ContinuousLinearEquiv.ofBijective D hi (LinearMap.range_eq_top.mpr hu), hf⟩

theorem inv_smooth (n : ℕ) : ContDiff ℝ n c.inv := by
  rw [contDiff_iff_contDiffAt]
  intro y
  suffices ∀ p, ContDiffAt ℝ (↑(n+1:ℕ)) c.inv (c.map p) by
    exact ((c.right_inv y) ▸ this (c.inv y) : ContDiffAt ℝ (↑(n+1:ℕ)) c.inv y).of_le
      (by exact_mod_cast Nat.le_succ n)
  intro p
  obtain ⟨D,hD⟩ := c.nonsingular p
  have h := (c.map_smooth (n+1)).contDiffAt (x:=p)
  have hn : (1 : WithTop ℕ∞) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  apply (h.to_localInverse hD hn).congr_of_eventuallyEq
  filter_upwards [(h.hasStrictFDerivAt' hD hn).eventually_right_inverse] with z hz
  exact (congrArg c.inv hz).symm.trans (c.left_inv _)

theorem read_smooth (n : ℕ) : ContDiff ℝ n (fun p : ℝ × E => c.read p.1 p.2) :=
  (c.inv_smooth n).fst

end Clock
end Twisted.Glide
end

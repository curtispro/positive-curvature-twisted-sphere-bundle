import FamSchur
import FamTransfer

/-! Compute the minimized coefficient from the fixed plane, transverse
quadratic form and first row. Both the uniform bound and the limiting
argument allow the weights at the cores to go to zero. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open ScaledBlocks LabelExtension Filter Topology

structure Probe where
  B : Quadratic
  H : Six → Six → ℝ
  fixed : ℝ

namespace Probe

def evals (p : Probe) : (Vec → Vec → ℝ) × (Six → Six → ℝ) × ℝ :=
  (fun u v => p.B u v,p.H,p.fixed)

instance : TopologicalSpace Probe := TopologicalSpace.induced evals inferInstance

def definite (p : Probe) := ∀ v : Vec, v ≠ 0 → 0 < p.B v v
def value (p : Probe) := p.fixed - schurLoss p.B (mixedRow p.H)
theorem exact_value (p : Probe) (hp : p.definite) (hs : ∀ u v, p.B u v = p.B v u) :
    IsLeast {r : ℝ | ∃ v : Vec, v 3 = 0 ∧ r = p.fixed+p.B v v+2*mixedRow p.H v}
      p.value := minimized p.fixed hs hp p.H

theorem continuous_value : ContinuousOn value {p | p.definite} := by
  have hc : Continuous evals := continuous_induced_dom
  have hB (u v : Vec) : Continuous (fun p : Probe => p.B u v) :=
    (continuous_apply v).comp ((continuous_apply u).comp hc.fst)
  have hH (i j : Six) : Continuous (fun p : Probe => p.H i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc.snd.fst)
  have hL (v : Vec) : Continuous (fun p : Probe => mixedRow p.H v) := by
    simp only [mixedRow_apply]
    exact continuous_finset_sum _ fun i _ =>
      (((hH 5 i.castSucc).add (hH i.castSucc 5)).div_const 2).mul continuous_const
  exact hc.snd.snd.continuousOn.sub
    (schurLoss_continuousOn (B:=Probe.B) (l:=fun p => mixedRow p.H)
      (fun u v => (hB u v).continuousOn) (fun v => (hL v).continuousOn) (fun _ hx => hx))

theorem tendsto {I : Type*} {l : Filter I} {P : I → Probe} {p : Probe}
    (hB : ∀ u v, Tendsto (fun i => (P i).B u v) l (𝓝 (p.B u v)))
    (hH : ∀ j k, Tendsto (fun i => (P i).H j k) l (𝓝 (p.H j k)))
    (hf : Tendsto (fun i => (P i).fixed) l (𝓝 p.fixed)) :
    Tendsto P l (𝓝 p) := by
  rw [nhds_induced, tendsto_comap_iff]
  exact (tendsto_pi_nhds.mpr (fun u => tendsto_pi_nhds.mpr (hB u))).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (hH j))).prodMk_nhds hf)

theorem value_limit {I : Type*} {l : Filter I} {P : I → Probe} {p : Probe}
    (hp : p.definite) (hP : ∀ᶠ i in l, (P i).definite) (ht : Tendsto P l (𝓝 p)) :
    Tendsto (fun i => (P i).value) l (𝓝 p.value) :=
  (continuous_value p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hP⟩)


structure Controlled (κ C R : ℝ) (p : Probe) : Prop where
  pd : p.definite
  fixed : |p.fixed| ≤ R
  estimates : ∃ x w, (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ w ∧ w ≤ 2) ∧
      Model κ x w (fun v => p.B v v) ∧ Rows C x w p.H

theorem Controlled.bound {p : Probe} {κ C R : ℝ} (hp : Controlled κ C R p)
    (hk : 0 < κ) (hc : 0 ≤ C) : |p.value| ≤ R + ceilingLoss κ C := by
  obtain ⟨x,w,hx,hw,hB,hH⟩ := hp.estimates
  refine (abs_sub _ _).trans (add_le_add hp.fixed ?_)
  rw [abs_of_nonneg (schurLoss_nonneg _ hp.pd)]
  exact weighted_loss hk hc hx.1 hx.2 hw.1 hw.2 hB hH hp.pd

abbrev Domain := ℝ × Atlas.X
def source (P : Domain → Probe) (t : ℝ) (q : Label) := (P (t,q.val)).value

structure Regular (P : Domain → Probe) : Prop where
  pd : ∀ x ∈ regularLabels, (P x).definite
  matrix : ∀ u v, ∀ n : ℕ, ContDiffOn ℝ n (fun x => (P x).B u v) regularLabels
  row : ∀ i j, ∀ n : ℕ, ContDiffOn ℝ n (fun x => (P x).H i j) regularLabels
  fixed : ∀ n : ℕ, ContDiffOn ℝ n (fun x => (P x).fixed) regularLabels

variable {P : Domain → Probe}

theorem Regular.smooth (h : Regular P) (n : ℕ) :
    ContDiffOn ℝ n (fun x => (P x).value) regularLabels := by
  have hl (v : Vec) : ContDiffOn ℝ n (fun x => mixedRow (P x).H v) regularLabels := by
    simp only [mixedRow_apply]
    exact ContDiffOn.sum (fun i _ =>
      (((h.row 5 i.castSucc n).add (h.row i.castSucc 5 n)).div_const 2).mul contDiffOn_const)
  exact (h.fixed n).sub (schurLoss_contDiffOn (B:=fun x => (P x).B)
    (l:=fun x => mixedRow (P x).H) (fun u v => h.matrix u v n) hl h.pd)

theorem Regular.on_sphere (h : Regular P) (n : ℕ) :
    ContDiffOn ℝ n (onLabel (source P)) regularLabels := by
  apply (h.smooth n).congr
  intro x hx
  exact onLabel_eq (source P) x.1 ⟨x.2,hx.2⟩

theorem Regular.open_radial (h : Regular P) {κ C R : ℝ} (hk : 0 < κ) (hc : 0 ≤ C)
    (hb : ∀ x ∈ regularLabels, Controlled κ C R (P x)) :
    OpenRadial (source P) (R + ceilingLoss κ C) where
  bound t ht q := (hb (t,q.val) ⟨ht,q.property⟩).bound hk hc
  radial q := (h.smooth 0).continuousOn.comp
    (f:=fun t : ℝ => (t,q.val)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,q.property⟩)
  transverse t ht := (h.smooth 0).continuousOn.comp_continuous
    (f:=fun q : Label => (t,q.val)) (continuous_const.prodMk continuous_subtype_val)
    (fun q => ⟨ht,q.property⟩)
end Probe
end Twisted.Weighted
end

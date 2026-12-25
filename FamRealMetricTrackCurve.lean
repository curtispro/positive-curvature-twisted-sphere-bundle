import FamRealMetricTrackAxes

/-! The three scalar reads (numerator, first derivative, fixed quadratic
coefficient) are continuous functions of the two packets and four columns
wherever the limiting background is invertible. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Schedule Spin LabelExtension Filter Topology Geo Geo.Koszul
open Metric10.CoreRow (lead tail)
open scoped ContDiff
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace clsNorm clsSpace argNorm argSpace

def calcPair (x : Args × ℝ) := pairing (x.1.1.1 + x.2 • x.1.1.2)
  x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.1.2.2.2

theorem calc_smooth {x : Args} (hd : (Matrix.of x.1.1.1).det ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k calcPair (x,0) := by
  have h₁ : ContDiffAt ℝ k (@Prod.fst Args ℝ) (x,0) := contDiffAt_fst
  have h₂ : ContDiffAt ℝ k (@Prod.snd Args ℝ) (x,0) := contDiffAt_snd
  exact pairing_smooth (h₁.fst.fst.add (h₂.smul h₁.fst.snd))
    h₁.snd.fst.fst h₁.snd.fst.snd h₁.snd.snd.fst h₁.snd.snd.snd
    (by simpa only [zero_smul,add_zero] using hd)

theorem calc_limit {ι : Type*} {l : Filter ι} {A : ι → Args} {x : Args}
    (h : Tendsto A l (𝓝 x)) (hd : (Matrix.of x.1.1.1).det ≠ 0) :
    Tendsto (fun i => calcPair (A i,0)) l (𝓝 (calcPair (x,0))) ∧
    Tendsto (fun i => deriv (fun s => calcPair (A i,s)) 0) l
      (𝓝 (deriv (fun s => calcPair (x,s)) 0)) ∧
    Tendsto (fun i => deriv (deriv (fun s => calcPair (A i,s))) 0 / 2) l
      (𝓝 (deriv (deriv (fun s => calcPair (x,s))) 0 / 2)) :=
  ⟨(calc_smooth hd 0).continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds),
    (first_smooth (k:=0) (calc_smooth hd _)).continuousAt.tendsto.comp h,
    (second_smooth (k:=0) (calc_smooth hd _)).continuousAt.tendsto.comp h⟩

def inv (p : Pt) (a : PointVec) := invColumn (roundCoframe p.1.val) a

def ref (p : Pt) (a b c d : PointVec) : Args :=
  ((read p.1.2 p.2 back,read p.1.2 p.2 (variation (physical First9.width) normalBlock)),
    (inv p a,inv p b),inv p c,inv p d)

def refPair (p : Pt) (a b c d : PointVec) (s : ℝ) := calcPair (ref p a b c d,s)

def refSix (p : Pt) (s : ℝ) : Actual.Mat6 := fun i j =>
  refPair p (Atlas.e (lead i)) (Atlas.e (tail i)) (Atlas.e (lead j)) (Atlas.e (tail j)) s

def refFixed (p : Pt) :=
  deriv (deriv (refPair p ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1])) 0 / 2

def refH (p : Pt) (i j : Weighted.Six) := deriv (fun s => refSix p s i j) 0

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (p : Pt)

def moving (a b c d : PointVec) (z : ℕ × Pt) : Args :=
  let v := fun a => liftAxis Y ε r z.1 a (loc z.2)
  ((read z.2.1.2 z.2.2 (metricField Y he hr z.1),read z.2.1.2 z.2.2 (firstField e z.1)),
    (v a,v b),v c,v d)

theorem calc_eq (a b c d : PointVec) (z : ℕ × Pt) (s : ℝ) :
    mixedPair e he hr z.1 a b c d (loc z.2,s) = calcPair (moving e he hr a b c d z,s) := by
  rw [mixedPair,loc,deformation_read e he hr z.1 z.2.1.2 z.2.2]
  rfl

include hr₀ in
theorem moving_limit (a b c d : PointVec) :
    Tendsto (moving e he hr a b c d) (atTop ×ˢ 𝓝 p) (𝓝 (ref p a b c d)) := by
  have h := inverse_limit Y he hr hr₀ p
  exact (((background_limit Y he hr hr₀ p).packet).prodMk_nhds
    (first_limit p e).packet).prodMk_nhds
    (((h a).prodMk_nhds (h b)).prodMk_nhds ((h c).prodMk_nhds (h d)))

include hr₀ in
theorem mixed_limit (a b c d : PointVec) :
    Tendsto (fun z : ℕ × Pt => mixedPair e he hr z.1 a b c d (loc z.2,0))
      (atTop ×ˢ 𝓝 p) (𝓝 (refPair p a b c d 0)) ∧
    Tendsto (fun z : ℕ × Pt => deriv (fun s => mixedPair e he hr z.1 a b c d (loc z.2,s)) 0)
      (atTop ×ˢ 𝓝 p) (𝓝 (deriv (refPair p a b c d) 0)) ∧
    Tendsto (fun z : ℕ × Pt => deriv (deriv (fun s =>
      mixedPair e he hr z.1 a b c d (loc z.2,s))) 0 / 2) (atTop ×ˢ 𝓝 p)
      (𝓝 (deriv (deriv (refPair p a b c d)) 0 / 2)) := by
  simp only [calc_eq]
  exact calc_limit (moving_limit e he hr hr₀ p a b c d)
    (Matrix.det_ne_zero_of_right_inverse (inverse0_spec p.1.2 p.2))

include hr₀ in
theorem six_data :
    Tendsto (fun z : ℕ × Pt => Actual.six e he hr z.1 (loc z.2) 0)
      (atTop ×ˢ 𝓝 p) (𝓝 (refSix p 0)) ∧
    Tendsto (fun z : ℕ × Pt => (Actual.probe e he hr z.1 (loc z.2)).H)
      (atTop ×ˢ 𝓝 p) (𝓝 (refH p)) ∧
    Tendsto (fun z : ℕ × Pt => (Actual.probe e he hr z.1 (loc z.2)).fixed)
      (atTop ×ˢ 𝓝 p) (𝓝 (refFixed p)) := by
  have h (i j : Weighted.Six) := mixed_limit e he hr hr₀ p (Atlas.e (lead i)) (Atlas.e (tail i))
    (Atlas.e (lead j)) (Atlas.e (tail j))
  exact ⟨tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).1,
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).2.1,
    (mixed_limit e he hr hr₀ p ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1]).2.2⟩

end Twisted.Pass.Band
end

import FamPolarRowsJet
/- Joint regularity of the derivative in all compact jet parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

variable {a : ℝ} (ha : 0 < a) (c : Chart)
include ha

lemma mat_smooth (i j : I4) :
    ContDiff ℝ 2 (fun q : ℝ × Z => mat (gjet a c q.2) (hjet a c q.2) q.1 i j) := by
  have h (f : Z → J) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ 2 (fun q : ℝ × Z => (f q.2).1 i j) :=
    (contDiff_infty.mp ((contDiff_pi.mp (contDiff_pi.mp hf.fst i) j).comp contDiff_snd) 2)
  exact (h _ (g_smooth ha c)).add (contDiff_fst.mul (h _ (h_smooth ha c)))

lemma gamma_smooth (i j k : I4) :
    ContDiff ℝ 2 (fun q : ℝ × Z => gamma (gjet a c q.2) (hjet a c q.2) q.1 i j k) := by
  have h (f : Z → J) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ 2 (fun q : ℝ × Z => Γ (f q.2).2 i j k) := by
    have hd (r s t : I4) : ContDiff ℝ ∞ (fun q : ℝ × Z => (f q.2).2 r s t) :=
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hf.snd r) s) t).comp contDiff_snd
    exact contDiff_infty.mp ((((hd j k i).add (hd i k j)).sub (hd i j k)).div_const 2) 2
  exact (h _ (g_smooth ha c)).add (contDiff_fst.mul (h _ (h_smooth ha c)))

variable {t : T} (hx : Atlas.w t.1.2 = 0)
include hx

lemma paired_smooth (i j k l : I4) :
    ContDiffAt ℝ 2 (fun q : ℝ × Z =>
      paired (gjet a c q.2) (hjet a c q.2) q.1 i j k l) (0,0,t) := by
  let A (q : ℝ × Z) := mat (gjet a c q.2) (hjet a c q.2) q.1
  have h (r s : I4) : ContDiffAt ℝ 2 (fun q => (A q)⁻¹ r s) (0,0,t) :=
    inverse_contDiffAt (M:=A) (n:=2) (x:=(0,0,t)) (fun i j => (mat_smooth ha c i j).contDiffAt)
      (determinant (t:=t) ha c hx) r s
  unfold paired
  exact ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ =>
    (((gamma_smooth ha c i j r).contDiffAt).mul (h r s)).mul
      (gamma_smooth ha c k l s).contDiffAt

lemma model_smooth : ContDiffAt ℝ 1 (model a c) (0,t) := by
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro j
  apply contDiffAt_pi.mpr; intro k
  apply contDiffAt_pi.mpr; intro l
  let f := fun q : ℝ × Z => entry (gjet a c q.2) (hjet a c q.2) (hdd a c q.2) q.1 i j k l
  apply partial_smooth (f:=f)
  have h (i j k l : I4) : ContDiff ℝ 2 (fun q : ℝ × Z => hdd a c q.2 i j k l) :=
    contDiff_infty.mp ((dd_smooth ha c i j k l).comp contDiff_snd) 2
  have hl := ((((h j k i l).add (h i l j k)).sub (h j l i k)).sub (h i k j l)).div_const 2
  exact (((contDiff_fst.mul hl).contDiffAt).add
    (paired_smooth (t:=t) ha c hx i l j k)).sub (paired_smooth (t:=t) ha c hx i k j l)

end Twisted.Metric10.PolarRows
end

import FamPolarRowsVertical
/- Estimates for normalized affine directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreBack (scale scale_pos scale_smooth)
def pairAt (g : M) (v w : X) := ∑ i, ∑ j, g i j * v i * w j

def observed (g : M) (L₀ : ℝ) (v : X) : ℝ × X :=
  ((pairAt g v v)⁻¹,fun k => pairAt g (Atlas.e k) v / L₀)

def observation (a : ℝ) (c : Chart) (q : ℝ × T × X) : ℝ × X :=
  observed (gjet a c (q.1,q.2.1)).1 (scale c q.2.1.1.2) q.2.2

lemma pair_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M} {v w : E → X} (hf : ContDiff ℝ 1 f)
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun q => pairAt (f q) (v q) (w q)) := by
  unfold pairAt
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (((contDiff_pi.mp (contDiff_pi.mp hf i) j).mul (contDiff_pi.mp hv i)).mul (contDiff_pi.mp hw j))

variable {a : ℝ} (ha : 0 < a) (c : Chart)
include ha

lemma conn_core {x : X} (hx : Atlas.w x=0) (p : ℝ) :
    conn a p c x = CoreBack.pol a p c x := by
  have he (v : X) : connLength a p c v x = CoreBack.tr a p c v x := by
    have hc : ContDiff ℝ ∞ (connLength a p c v) :=
      (CoreRow.connLength_joint ha c v).comp (f:=fun y : X => (p,y)) (contDiff_const.prodMk contDiff_id)
    exact (CoreBack.taylor ha p c v hx hc).eq
  funext i j
  have h : frameMix (Atlas.e i) (Atlas.e j) 1 1 = Atlas.e i + Atlas.e j := by ext; simp [frameMix]
  simp only [conn,CoreBack.pol,he,h]

lemma pair_positive {x : X} (hx : Atlas.w x=0) (p : ℝ) {v : X} (hv : v ≠ 0) :
    0 < pairAt (conn a p c x) v v := by
  have h := (conn_pos ha c hx p).2 v hv
  convert h using 1
  simp only [pairAt,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = v i * (conn a p c x i j * v j)
  ring

lemma normal_read {x : X} (hx : Atlas.w x=0) (p : ℝ) (v : X) {k : I4} (hk : 2 ≤ k.val) :
    pairAt (conn a p c x) (Atlas.e k) v / scale c x = v k := by
  have he (j : I4) : conn a p c x k j = if k=j then scale c x else 0 := by
    rw [conn_core ha c hx,CoreBack.pol_at a p c hx]
    simp [core,CoreBack.baseZ_zero c x hk,RoundAtlas.extended,hx,CoreBack.scale_eq,fiberScale_eq,
      show ¬k<2 by intro hy;exact hk.not_gt hy]
  simp [pairAt,Atlas.e,mul_ite,he,ite_mul]
  field_simp [(scale_pos c x).ne']

lemma observe_smooth {t : T} {v : X} (hx : Atlas.w t.1.2=0) (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (observation a c) (0,t,v) := by
  let g := fun q : ℝ × T × X => (gjet a c (q.1,q.2.1)).1
  let V := fun q : ℝ × T × X => q.2.2
  have hg : ContDiff ℝ 1 g := (contDiff_infty.mp (g_smooth ha c) 1).fst.comp
    (contDiff_fst.prodMk contDiff_snd.fst)
  have hu : ContDiff ℝ 1 V := contDiff_snd.snd
  have hl : ContDiff ℝ 1 (fun q : ℝ × T × X => scale c q.2.1.1.2) :=
    (contDiff_infty.mp (scale_smooth c) 1).comp contDiff_snd.fst.fst.snd
  have hp : pairAt (g (0,t,v)) (V (0,t,v)) (V (0,t,v)) ≠ 0 := by
    simpa [g,V,gjet,path,jet] using (pair_positive ha c hx t.1.1 hv).ne'
  exact ((pair_smooth hg hu hu).contDiffAt.inv hp).prodMk
    (contDiffAt_pi.mpr fun i => ((pair_smooth hg (contDiff_const (c:=Atlas.e i)) hu).contDiffAt.div
      hl.contDiffAt (scale_pos c _).ne'))

end Twisted.Metric10.PolarRows
end

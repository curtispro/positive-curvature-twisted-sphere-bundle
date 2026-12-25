import FamPolarRowsCompact
/- Smooth parameterized jets. The error variables describe precisely
the first jet of the flattening correction divided by the radius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
open scoped ContDiff ComplexConjugate

open CoreRow (Param Four tang joint_partial)

abbrev T := Param × X × J
abbrev Z := ℝ × T

def path (z : Z) : Param := (z.2.1.1,z.2.1.2 + z.1 • z.2.2.1)

def gjet (a : ℝ) (c : Chart) (z : Z) : J :=
  jet (conn a (path z).1) c (path z).2 + z.1 • z.2.2.2
def hjet (a : ℝ) (c : Chart) (z : Z) : J := jet (tang a (path z).1) c (path z).2
def hdd (a : ℝ) (c : Chart) (z : Z) : Four := ddg (tang a (path z).1) c (path z).2

def model (a : ℝ) (c : Chart) (z : Z) : Four :=
  fun i j k l => deriv (fun s => entry (gjet a c z) (hjet a c z) (hdd a c z) s i j k l) 0

lemma path_smooth : ContDiff ℝ ∞ path := by unfold path; fun_prop

lemma jet_joint {f : ℝ → Atlas.Tensor} {c : Chart}
    (hf : ∀ i j, ContDiff ℝ ∞ (fun t : Param => f t.1 c t.2 i j)) :
    ContDiff ℝ ∞ (fun t : Param => jet (f t.1) c t.2) := by
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hf i j
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
    joint_partial (f:=fun p x => f p c x i j) (hf i j) k

variable {a : ℝ} (ha : 0 < a) (c : Chart)
include ha

lemma g_smooth : ContDiff ℝ ∞ (gjet a c) :=
  ((jet_joint (f:=conn a) (CoreRow.conn_joint ha c)).comp path_smooth).add
    (contDiff_fst.smul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

lemma h_smooth : ContDiff ℝ ∞ (hjet a c) :=
  (jet_joint (f:=tang a) (CoreRow.tang_joint ha c)).comp path_smooth

lemma dd_smooth (i j k l : I4) :
    ContDiff ℝ ∞ (fun z => hdd a c z i j k l) :=
  (joint_partial (f:=fun p x => dg (tang a p) c x i j k)
    (joint_partial (f:=fun p x => tang a p c x i j) (CoreRow.tang_joint ha c i j) k) l).comp path_smooth

lemma conn_pos {x : X} (hx : Atlas.w x=0) (p : ℝ) :
    (matrixAt (conn a p) c x).PosDef := by
  have he (v : X) : connLength a p c v x = CoreBack.tr a p c v x := by
    have hc : ContDiff ℝ ∞ (connLength a p c v) :=
      (CoreRow.connLength_joint ha c v).comp (f:=fun y : X => (p,y)) (contDiff_const.prodMk contDiff_id)
    exact (CoreBack.taylor ha p c v hx hc).eq
  have hm : matrixAt (conn a p) c x = matrixAt (CoreBack.pol a p) c x := by
    ext i j
    have h : frameMix (Atlas.e i) (Atlas.e j) 1 1 = Atlas.e i + Atlas.e j := by ext; simp [frameMix]
    simp only [matrixAt,Matrix.of_apply,conn,CoreBack.pol,he,h]
  rw [hm]
  exact CoreBack.pos _ _ c hx

lemma determinant {t : T} (hx : Atlas.w t.1.2=0) :
    (mat (gjet a c (0,t)) (hjet a c (0,t)) 0).det ≠ 0 := by
  have h : mat (gjet a c (0,t)) (hjet a c (0,t)) 0 = matrixAt (conn a t.1.1) c t.1.2 := by
    ext i j
    simp [mat,matrixAt,gjet,path,jet]
  rw [h]
  exact (conn_pos ha c hx _).det_pos.ne'


end Twisted.Metric10.PolarRows
end

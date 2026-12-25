import GeoLevi
import GeoDirections

/-! Differentiation of the raised connection symbols on the actual
cylinder trajectories. Values outside the cylinder do not affect these jets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Geo.Koszul
open Kernel9 Filter Topology
open scoped ContDiff Classical

def pathLabel (q : Label) (i : Idx) (s : ℝ) : Label :=
  ![q,Hopf.spin s q,End8.spinI s q,Gauge9.spinJ s q] i

theorem pathLabel_val (t : ℝ) (q : Label) (i : Idx) (s : ℝ) :
    (pathLabel q i s).val = (framePath t q i s).2 := by
  fin_cases i <;> rfl

@[simp] theorem pathLabel_zero (q : Label) (i : Idx) : pathLabel q i 0 = q := by
  apply Subtype.ext
  rw [pathLabel_val 0,framePath_zero]

private theorem path_smooth (t : ℝ) (q : Label) (i : Idx) :
    ContDiff ℝ 1 (framePath t q i) := by
  fin_cases i
  · change ContDiff ℝ 1 (fun s => (t+s,q.val))
    fun_prop
  · change ContDiff ℝ 1 (fun s => (t,Hopf.rotate s q.val))
    unfold Hopf.rotate
    fun_prop
  · change ContDiff ℝ 1 (fun s => (t,End8.rotateI s q.val))
    unfold End8.rotateI
    fun_prop
  · change ContDiff ℝ 1 (fun s => (t,Gauge9.rotateJ s q.val))
    unfold Gauge9.rotateJ
    fun_prop

def pathEntry (t : ℝ) (q : Label) (i : Idx) (u : R) (s : ℝ) : ℝ :=
  if hr : regular (framePath t q i s).1 then atR hr (pathLabel q i s) u else 0

def raisedPath (t : ℝ) (q : Label) (g : Form) (i j l : Idx) (s : ℝ) : PointVec :=
  if hr : regular (framePath t q i s).1 then raised hr (pathLabel q i s) g j l else 0

variable {t : ℝ} (ht : regular t) (q : Label)
include ht

theorem path_regular (i : Idx) : ∀ᶠ s in 𝓝 (0:ℝ), regular (framePath t q i s).1 := by
  have h : regular (framePath t q i 0).1 := by rw [framePath_zero]; exact ht
  exact (path_smooth t q i).continuous.continuousAt.fst.eventually (Ioo_mem_nhds h.1 h.2)

theorem pathEntry_zero (i : Idx) (u : R) :
    pathEntry t q i u 0 = atR ht q u := by
  simp [pathEntry,ht]

theorem pathEntry_jet (i : Idx) (u : R) :
    ContDiffAt ℝ 1 (pathEntry t q i u) 0 ∧
    HasDerivAt (pathEntry t q i u) (atR ht q (dir i u)) 0 := by
  obtain ⟨f,hf,rfl⟩ := exists_liftR u
  obtain ⟨F,hF,he⟩ := hf
  have hu : pathEntry t q i (liftR (f := f) ⟨F,hF,he⟩) =ᶠ[𝓝 0] F ∘ framePath t q i := by
    filter_upwards [path_regular ht q i] with s hs
    rw [pathEntry,dif_pos hs,atR_lift,← he _ _ hs,pathLabel_val t,Function.comp_apply]
  have hc : ContDiffAt ℝ 1 F (framePath t q i 0) := by
    rw [framePath_zero]
    exact contDiffAt_infty.mp (hF (t,q.val) ht) 1
  refine ⟨(hc.comp 0 (path_smooth t q i).contDiffAt).congr_of_eventuallyEq hu,?_⟩
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (framePath_hasDerivAt t q i)
  rw [framePath_zero,frameVelocity_dir ht q i (f:=f) ⟨F,hF,he⟩
    ((hF (t,q.val) ht).differentiableAt (by simp)) he] at hd
  exact hd.congr_of_eventuallyEq hu

theorem raisedDir_framePath {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    HasDerivAt (fun s => raisedPath t q g i j l s k) (raisedDir ht q g i j l k) 0 := by
  let A := fun s => Matrix.of fun a b => pathEntry t q i (g a b) s
  let v := fun s a => pathEntry t q i (first g j l a) s
  have hA : A 0 = atMat ht q g := by
    ext a b
    exact pathEntry_zero ht q i (g a b)
  have H := raisedDir_derivative ht q hd i j l (x:=0) (A:=A) (v:=v) hA
    (fun a => pathEntry_zero ht q i (first g j l a))
    (fun a b => (pathEntry_jet ht q i (g a b)).1)
    (fun a b => (pathEntry_jet ht q i (g a b)).2)
    (fun a => (pathEntry_jet ht q i (first g j l a)).2) k
  apply H.congr_of_eventuallyEq
  filter_upwards [path_regular ht q i] with s hs
  simp only [raisedPath,dif_pos hs,raised,atMat,A,v,pathEntry]

theorem raisedDir_framePath_vec {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l : Idx) :
    HasDerivAt (raisedPath t q g i j l) (raisedDir ht q g i j l) 0 :=
  hasDerivAt_pi.mpr (raisedDir_framePath ht q hd i j l)

theorem raisedDir_eq_deriv {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    raisedDir ht q g i j l k = deriv (fun s => raisedPath t q g i j l s k) 0 :=
  (raisedDir_framePath ht q hd i j l k).deriv.symm

end Twisted.Geo.Koszul
end

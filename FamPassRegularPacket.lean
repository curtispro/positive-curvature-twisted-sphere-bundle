import FamPassDefiniteFrame
import FamRealMetricAxes

/-! Smooth ambient representatives of both metric packets. The representatives
need agree with the fields only on the open cylinder of unit labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology
open scoped ContDiff
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

theorem smooth_representative (f : R) :
    ∃ F : Domain → ℝ, (∀ x, regular x.1 → ContDiffAt ℝ ∞ F x) ∧ Represents F f := by
  obtain ⟨u,hu,rfl⟩ := exists_liftR f
  obtain ⟨F,hF,he⟩ := hu
  exact ⟨F,hF,fun t ht q => he t q ht⟩

def extendR (f : R) := Classical.choose (smooth_representative f)

theorem extendR_smooth (f : R) {x : Domain} (hx : regular x.1) :
    ContDiffAt ℝ ∞ (extendR f) x := (Classical.choose_spec (smooth_representative f)).1 x hx

theorem extendR_eq (f : R) {t : ℝ} (ht : regular t) (q : Label) :
    extendR f (t,q.val) = atR ht q f :=
  (Classical.choose_spec (smooth_representative f)).2 t ht q

def extendPacket (g : Form) (x : Domain) : Packet :=
  (fun i j => extendR (g i j) x,fun i j k => extendR (gamma g i j k) x,
    fun i j k l => extendR (linear g i j k l) x)

theorem extendPacket_smooth (g : Form) {x : Domain} (hx : regular x.1) :
    ContDiffAt ℝ ∞ (extendPacket g) x := by
  unfold extendPacket
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => extendR_smooth _ hx
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mpr fun k => extendR_smooth _ hx
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => extendR_smooth _ hx

theorem extendPacket_eq (g : Form) {t : ℝ} (ht : regular t) (q : Label) :
    extendPacket g (t,q.val) = read ht q g := by
  simp only [extendPacket,read,extendR_eq _ ht]

def pairing (m : Packet) (x y u v : PointVec) :=
  wedgeEval x y (fun i j => wedgeEval u v (curv m i j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {m : E → Packet} {x y u v : E → PointVec} {k : ℕ}

theorem pairing_smooth (hm : ContDiffAt ℝ k m z) (hx : ContDiffAt ℝ k x z)
    (hy : ContDiffAt ℝ k y z) (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z)
    (hd : (Matrix.of (m z).1).det ≠ 0) :
    ContDiffAt ℝ k (fun w => pairing (m w) (x w) (y w) (u w) (v w)) z := by
  have hc := curv_smooth hm hd
  refine wedge_smooth hx hy (A:=fun w i j => wedgeEval (u w) (v w) (curv (m w) i j))
    (fun i j => wedge_smooth hu hv (A:=fun w => curv (m w) i j) ?_)
  intro i j
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp hc _) _) i) j

theorem first_smooth {F : E × ℝ → ℝ} (h : ContDiffAt ℝ (↑(k+1 : ℕ)) F (z,0)) :
    ContDiffAt ℝ k (fun x => deriv (fun s => F (x,s)) 0) z :=
  (Atlas.final_deriv_contDiffAt (m:=k) (n:=k+1) h le_rfl).comp z
    (f:=fun x => (x,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)

theorem second_smooth {F : E × ℝ → ℝ} (h : ContDiffAt ℝ (↑(k+2 : ℕ)) F (z,0)) :
    ContDiffAt ℝ k (fun x => deriv (deriv (fun s => F (x,s))) 0 / 2) z := by
  have h₁ := Atlas.final_deriv_contDiffAt (m:=k+1) (n:=k+2) h le_rfl
  have h₂ := Atlas.final_deriv_contDiffAt (m:=k) (n:=k+1) h₁ le_rfl
  exact (h₂.comp z (f:=fun x => (x,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)).div_const _

end Twisted.Pass
end

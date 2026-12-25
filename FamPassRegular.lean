import FamPassRegularColumns

/-! Mixed curvature pairings and parameter derivatives of the chosen
packets in the actual, globally normalized orthonormal frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2200
namespace Twisted.Pass
open Geo Geo.Koszul Schedule Spin Glide Weighted LabelExtension Filter Topology
open scoped ContDiff
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)

def deformation (w : Domain × ℝ) : Packet :=
  extendPacket (metricField Y he hr n) w.1 + w.2 • extendPacket (firstField e n) w.1

theorem deformation_read (s : ℝ) :
    deformation e he hr n ((t,q.val),s) =
      read ht q (metricField Y he hr n) + s • read ht q (firstField e n) := by
  simp only [deformation,extendPacket_eq _ ht]

include ht in
theorem deformation_smooth : ContDiffAt ℝ ∞ (deformation e he hr n) ((t,q.val),0) := by
  have h (g : Form) : ContDiffAt ℝ ∞ (fun x : Domain × ℝ => extendPacket g x.1)
      ((t,q.val),0) := (extendPacket_smooth g (x:=(t,q.val)) ht).comp
        (f:=Prod.fst) ((t,q.val),0) contDiffAt_fst
  exact (h _).add (contDiffAt_snd.smul (h _))

include ht in
theorem deformation_invertible :
    (Matrix.of (deformation e he hr n ((t,q.val),0)).1).det ≠ 0 := by
  rw [deformation_read e he hr n ht q,zero_smul,add_zero]
  exact packet_invertible e he hr n ht q

def mixedPair (a b c d : PointVec) (w : Domain × ℝ) :=
  pairing (deformation e he hr n w)
    (liftAxis Y ε r n a w.1) (liftAxis Y ε r n b w.1)
    (liftAxis Y ε r n c w.1) (liftAxis Y ε r n d w.1)

include ht ho in
theorem mixedPair_smooth (a b c d : PointVec) (k : ℕ) :
    ContDiffAt ℝ k (mixedPair e he hr n a b c d) ((t,q.val),0) := by
  have h (v : PointVec) : ContDiffAt ℝ k (fun x : Domain × ℝ => liftAxis Y ε r n v x.1)
      ((t,q.val),0) := (contDiffAt_infty.mp (liftAxis_smooth e he hr n ht q ho v) k).comp
        (f:=Prod.fst) ((t,q.val),0) contDiffAt_fst
  exact pairing_smooth (contDiffAt_infty.mp (deformation_smooth e he hr n ht q) k)
    (h a) (h b) (h c) (h d) (deformation_invertible e he hr n ht q)

def zeroPair (a b c d : PointVec) (z : Domain) := mixedPair e he hr n a b c d (z,0)

def firstPair (a b c d : PointVec) (z : Domain) :=
  deriv (fun s => mixedPair e he hr n a b c d (z,s)) 0

def fixedProbe (z : Domain) :=
  deriv (deriv (fun s => mixedPair e he hr n ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] (z,s))) 0 / 2

variable (hO : Oriented Y n)

include hO in
theorem zeroPair_smooth (a b c d : PointVec) (k : ℕ) :
    ContDiffOn ℝ k (zeroPair e he hr n a b c d) regularLabels := by
  intro z hz
  let q : Label := ⟨z.2,hz.2⟩
  have h := mixedPair_smooth e he hr n hz.1 q (hO _ q) a b c d k
  exact (h.comp (f:=fun x => (x,(0:ℝ))) z (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt

include hO in
theorem firstPair_smooth (a b c d : PointVec) (k : ℕ) :
    ContDiffOn ℝ k (firstPair e he hr n a b c d) regularLabels := by
  intro z hz
  let q : Label := ⟨z.2,hz.2⟩
  have h := mixedPair_smooth e he hr n hz.1 q (hO _ q) a b c d (k+1)
  exact (first_smooth (k:=k) h).contDiffWithinAt

include hO in
theorem fixedProbe_smooth (k : ℕ) :
    ContDiffOn ℝ k (fixedProbe e he hr n) regularLabels := by
  intro z hz
  let q : Label := ⟨z.2,hz.2⟩
  have h := mixedPair_smooth e he hr n hz.1 q (hO _ q)
    ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] (k+2)
  exact (second_smooth (k:=k) h).contDiffWithinAt

theorem fixedProbe_eventual :
    ∀ᶠ n in atTop, ∀ k : ℕ, ContDiffOn ℝ k (fixedProbe e he hr n) regularLabels := by
  filter_upwards [oriented_eventual Y] with n h
  exact fixedProbe_smooth e he hr n h

end Twisted.Pass
end

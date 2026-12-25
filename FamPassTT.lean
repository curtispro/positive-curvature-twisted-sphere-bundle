import FamPassTrace

/-! The actual selected first variation restricted to the flat distribution.
The TT and TX limits use the chosen chart at every finite index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Kernel9
open scoped ContDiff

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem rightMap_smooth (Y : Adaptive u ρ B Q) (n k : ℕ) :
    ContDiff ℝ k (rightMap Y n) :=
  ((flow_smooth (sq_pos_of_pos Y.hu) k).comp
    (f := fun x : Atlas.X => (Real.pi/4,amplitude n,x))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).comp
    (contact_smooth Y n _ k)

theorem radial_smooth_all (Y : Adaptive u ρ B Q) (n k : ℕ) :
    ContDiff ℝ k (radial Y n) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact (radial_smooth (sq_pos_of_pos Y.hu) ((G.leftSmooth k).comp contDiff_snd)
    ((G.rightSmooth k).comp contDiff_snd) ((rightMap_smooth Y n k).comp contDiff_snd)).comp
    (contDiff_const.prodMk contDiff_id)

def ttField (n : ℕ) : FieldOnCylinder :=
  (e.chart n).pull (e.first n) (e.chart n).T (e.chart n).T

theorem tt_reg (n : ℕ) : RegularField (ttField e n) :=
  ⟨radial Y n,fun _ _ => (contDiff_infty.mpr (radial_smooth_all Y n)).contDiffAt,
    fun _ q ht => (first_TT e n ht q).symm⟩

def txField (n : ℕ) : FieldOnCylinder :=
  (e.chart n).pull (e.first n) (e.chart n).T (e.chart n).X

theorem first_TX (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) :
    txField e n t q = 0 := by
  have ha := sq_pos_of_pos Y.hu
  have he := ((Y.x n).tiltData (Adaptive.Active.bound Y n)).first_entries ha (e.diffeo n).1
    (e.diffeo n).2 (returns ha (Glide.large n))
    ((Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
  exact (Mix.augmented ha (amplitude n) (e.diffeo n).1 (e.diffeo n).2 he).tx t q ht

theorem tx_reg (n : ℕ) : RegularField (txField e n) :=
  ⟨fun _ => 0,fun _ _ => contDiffAt_const,fun _ q ht => (first_TX e n ht q).symm⟩

variable {t : ℝ} (ht : regular t) (q : Label)

theorem TT_limit : ScalarJet ht q (fun n => liftR (tt_reg e n)) (physical First9.width).h := by
  apply scalar_of_moves (G:=radial Y) (g:=radialBase (sq_pos_of_pos Y.hu))
  · exact fun n _ h q => (first_TT e n h q).symm
  · exact fun t _ q => radialBase_eq _ t q
  · intro i r
    exact radial_moves Y tendsto_fst (moving_tangent (t:=t) q i r) (fun z => ⟨z.2,rfl⟩)

theorem TX_limit : ScalarJet ht q (fun n => liftR (tx_reg e n)) 0 := by
  apply scalar_of_moves (G:=fun _ _ => 0) (g:=fun _ => 0)
  · exact fun n _ h q => (first_TX e n h q).symm
  · intro t h q
    exact (map_zero (atR h q)).symm
  · exact fun i r => moves_fixed (moving_tangent (t:=t) q i r) contDiff_const

end Twisted.Pass
end

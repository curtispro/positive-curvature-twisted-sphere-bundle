import FamPassTT

/-! The XX entry of the chosen first variation, with the actual finite
contact map and normal rotations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Kernel9 Return7.Jets
open scoped ContDiff

def Fm := Classical.choose End8.minus_smooth
def Fp := Classical.choose End8.plus_smooth

def evalXX (w : Domain × Atlas.X × ℝ × ℝ) : ℝ :=
  bMinus w.1.1 * (Real.cos w.2.2.1 * Fm w.1.2 -
    Real.sin w.2.2.1 * Fm (Return7.Family.quarter w.1.2)) +
  bPlus w.1.1 * (Real.cos w.2.2.2 * Fp w.2.1 -
    Real.sin w.2.2.2 * Fp (Return7.Family.quarter w.2.1))

theorem evalXX_smooth (k : ℕ) : ContDiff ℝ k evalXX := by
  have hq := Return7.Family.quarter_smooth k
  have hm : ContDiff ℝ k Fm := contDiff_infty.mp (Classical.choose_spec End8.minus_smooth).1 k
  have hp : ContDiff ℝ k Fp := contDiff_infty.mp (Classical.choose_spec End8.plus_smooth).1 k
  have hb := contDiff_infty.mp bMinus_smooth k
  have hc := contDiff_infty.mp bPlus_smooth k
  unfold evalXX
  fun_prop

theorem evalXX_eq (t : ℝ) (q p : Label) (l r : Atlas.X → ℝ) :
    evalXX ((t,q.val),p.val,l q.val,r p.val) =
      bMinus t * Return7.tilted (fun x => l x.val) End8.minus q +
      bPlus t * Return7.tilted (fun x => r x.val) End8.plus p := by
  unfold evalXX Return7.tilted
  rw [show Fm q.val = _ from (Classical.choose_spec End8.minus_smooth).2 q,
    show Fp p.val = _ from (Classical.choose_spec End8.plus_smooth).2 p,
    show Fm (Return7.Family.quarter q.val) = _ from
      (Classical.choose_spec End8.minus_smooth).2 (End8.spinI (Real.pi/2) q),
    show Fp (Return7.Family.quarter p.val) = _ from
      (Classical.choose_spec End8.plus_smooth).2 (End8.spinI (Real.pi/2) p)]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def XX (n : ℕ) (w : Domain) :=
  evalXX (w, rightMap Y n w.2, (Y.x n).normShift .minus (Y.τ n) w.2,
    (Y.x n).normShift .plus (Y.τ n) (rightMap Y n w.2))

def baseXX (a : ℝ) (w : Domain) := evalXX (w, rightBase a w.2, 0, 0)

theorem baseXX_eq (a t : ℝ) (q : Label) :
    baseXX a (t,q.val) = kXX End8.minus First9.Fp t q := by
  rw [baseXX,rightBase_eq,evalXX_eq _ _ _ (fun _ => 0) (fun _ => 0)]
  simp [kXX,Return7.tilted,First9.Fp]

theorem XX_smooth (n k : ℕ) : ContDiff ℝ k (XX Y n) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hy := (rightMap_smooth Y n k).comp (contDiff_snd (E:=ℝ))
  exact (evalXX_smooth k).comp (contDiff_id.prodMk (hy.prodMk
    (((G.leftSmooth k).comp contDiff_snd).prodMk ((G.rightSmooth k).comp hy))))

variable {I : Type*} {l : Filter I} {N : I → ℕ} (hN : Tendsto N l atTop)

include hN in
theorem XX_moves {z : I → J Domain} {p : J Domain}
    (hz : Tendsto z l (𝓝 p)) (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val) :
    Moves l z p (fun i => XX Y (N i)) (baseXX (u^2)) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  have hy := (right_moves Y hN hx.tends hs).comp hx
  have hs' : ∀ i, ∃ q : Label, (jet (rightMap Y (N i) ∘ Prod.snd) (z i)).1.1 = q.val := by
    intro i
    obtain ⟨q,hq⟩ := hs i
    refine ⟨(Y.x (N i)).glue 2 q,?_⟩
    change rightMap Y (N i) (z i).1.1.2 = _
    rw [hq,rightMap_eq]
  have hl := (shift_moves Y hN hx.tends hs .minus).comp hx
  have hr := (shift_moves Y hN hy.tends hs' .plus).comp hy
  have hw := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
  exact (hw.prod (hy.prod (hl.prod hr))).map (evalXX_smooth 2)

variable {Y} (e : Y.Active)

def xxField (n : ℕ) : FieldOnCylinder :=
  (e.chart n).pull (e.first n) (e.chart n).X (e.chart n).X

theorem first_XX (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) :
    xxField e n t q = XX Y n (t,q.val) := by
  have ha := sq_pos_of_pos Y.hu
  have he := ((Y.x n).tiltData (Adaptive.Active.bound Y n)).first_entries ha (e.diffeo n).1
    (e.diffeo n).2 (returns ha (Glide.large n))
    ((Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
  have h := (Mix.augmented ha (amplitude n) (e.diffeo n).1 (e.diffeo n).2 he).xx t q ht
  refine h.trans ?_
  rw [XX,rightMap_eq,evalXX_eq _ _ _ ((Y.x n).normShift .minus (Y.τ n))
    ((Y.x n).normShift .plus (Y.τ n))]
  rfl

theorem xx_reg (n : ℕ) : RegularField (xxField e n) :=
  ⟨XX Y n,fun _ _ => (contDiff_infty.mpr (XX_smooth Y n)).contDiffAt,
    fun _ q ht => (first_XX e n ht q).symm⟩

variable {t : ℝ} (ht : regular t) (q : Label)

theorem XX_limit : ScalarJet ht q (fun n => liftR (xx_reg e n)) (physical First9.width).k := by
  apply scalar_of_moves (G:=XX Y) (g:=baseXX (u^2))
  · exact fun n _ h q => (first_XX e n h q).symm
  · exact fun t _ q => baseXX_eq _ t q
  · intro i r
    exact XX_moves Y tendsto_fst (moving_tangent (t:=t) q i r) (fun z => ⟨z.2,rfl⟩)

theorem tangent_limits :
    ScalarJet ht q (fun n => liftR (tt_reg e n)) (physical First9.width).h ∧
    ScalarJet ht q (fun n => liftR (tx_reg e n)) 0 ∧
    ScalarJet ht q (fun n => liftR (xx_reg e n)) (physical First9.width).k :=
  ⟨TT_limit e ht q, TX_limit e ht q, XX_limit e ht q⟩

end Twisted.Pass
end

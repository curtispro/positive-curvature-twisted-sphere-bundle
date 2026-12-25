import FamReturnQuarter
import FamPassAdaptive

/-! The TT entry of the actual chosen first variation, including the
contact shift and both normal angles. The quarter translation is part of
the right map, also in the limiting extension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def rightMap (n : ℕ) := translateQuarter (u^2) (amplitude n) ∘ contact Y n (1/(Y.x n).L)
def rightBase (a : ℝ) := translateQuarter a 0 ∘ projection

theorem rightMap_eq (n : ℕ) (q : Label) :
    rightMap Y n q.val = ((Y.x n).glue 2 q).val := by
  rw [rightMap,Function.comp_apply,contact_eq,(Y.x n).glue_right le_rfl]
  exact ambient_val _ _ _ _

theorem rightBase_eq (a : ℝ) (q : Label) :
    rightBase a q.val = (First9.P q).val := by
  rw [rightBase,Function.comp_apply,projection_eq,translateQuarter_zero]

def radial (n : ℕ) :=
  spatialRadial (sq_pos_of_pos Y.hu) (amplitude n)
    ((Y.x n).normShift .minus (Y.τ n)) ((Y.x n).normShift .plus (Y.τ n)) (rightMap Y n)

def radialBase {a : ℝ} (ha : 0 < a) :=
  spatialRadial ha 0 (fun _ => 0) (fun _ => 0) (rightBase a)

theorem radialBase_eq {a : ℝ} (ha : 0 < a) (t : ℝ) (q : Label) :
    radialBase ha (t,q.val) = Kernel9.kTT End8.minus First9.Fp t q :=
  spatial_round_P ha (rightBase_eq a) t q

variable {Y} (e : Y.Active)

theorem first_TT (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) :
    (e.chart n).pull (e.first n) (e.chart n).T (e.chart n).T t q = radial Y n (t,q.val) := by
  have ha := sq_pos_of_pos Y.hu
  have he := ((Y.x n).tiltData (Adaptive.Active.bound Y n)).first_entries ha (e.diffeo n).1
    (e.diffeo n).2 (returns ha (Glide.large n))
    ((Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
  have h := (Mix.augmented ha (amplitude n) (e.diffeo n).1 (e.diffeo n).2 he).tt t q ht
  refine h.trans ?_
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact (radial_eval ha (returns ha (Glide.large n))
    (l := fun q => G.l q.val) (r := fun q => G.r q.val)
    (Q:=G.Q) (α := fun x => G.l x.2) (β := fun x => G.r x.2) (P:=fun x => rightMap Y n x.2)
    G.leftInv (fun _ => rfl) G.rightInv (fun _ => rfl)
    G.commutes (rightMap_eq Y n) t q).symm

variable (Y)
variable {I : Type*} {l : Filter I} {N : I → ℕ}
  (hN : Tendsto N l atTop)

include hN in
theorem right_moves {z : I → J Atlas.X} {p : J Atlas.X}
    (hz : Tendsto z l (𝓝 p)) (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val) :
    Moves l z p (fun i => rightMap Y (N i)) (rightBase (u^2)) := by
  have h : ContDiff ℝ 2 (fun z : Return7.E => translateQuarter (u^2) z.1 z.2) :=
    (flow_smooth (sq_pos_of_pos Y.hu) 2).comp
      (f := fun z => (Real.pi/4,z)) (contDiff_const.prodMk contDiff_id)
  have hG := contact_moves Y hN hz hs
  exact ((moves_const (decays.comp hN)).prod hG).map h

include hN in
theorem radial_moves {z : I → J Return7.E} {p : J Return7.E}
    (hz : Tendsto z l (𝓝 p)) (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val) :
    Moves l z p (fun i => radial Y (N i)) (radialBase (sq_pos_of_pos Y.hu)) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Return7.E → Atlas.X) from contDiff_snd)
  have hy := (right_moves Y hN hx.tends hs).comp hx
  have hs' : ∀ i, ∃ q : Label, (jet (rightMap Y (N i) ∘ Prod.snd) (z i)).1.1 = q.val := by
    intro i
    obtain ⟨q,hq⟩ := hs i
    refine ⟨(Y.x (N i)).glue 2 q,?_⟩
    change rightMap Y (N i) (z i).1.1.2 = _
    rw [hq,rightMap_eq]
  have hl := (shift_moves Y hN hx.tends hs .minus).comp hx
  have hr := (shift_moves Y hN hy.tends hs' .plus).comp hy
  have hw := moves_fixed hz (show ContDiff ℝ 2 (id : Return7.E → Return7.E) from contDiff_id)
  exact ((moves_const (decays.comp hN)).prod (hw.prod (hy.prod (hl.prod hr)))).map
    (evalRadial_smooth (sq_pos_of_pos Y.hu))

end Twisted.Pass
end

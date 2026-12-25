import Twisted.Overlap
import Twisted.Linearization
import Twisted.Trim

/-!
# The elementary lifts of Section 13

On the regular cylinder, dt and α are the metric duals of T and X.
The pullback of each rank-one tensor is computed directly in coordinates.
This is pointwise algebra. Smoothness across charts and at the two cores
remains a condition on the geometric construction.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted

namespace Atlas

/-- The coordinate row of the covector g(u, ·). -/
def dualRow (g : Tensor) (c : Chart) (p u : X) : X :=
  fun j => ∑ i, g c p i j * u i

theorem dualRow_contract (g : Tensor) (c : Chart) (p u v : X) :
    (∑ j, dualRow g c p u j * v j) = eval g c p u v := by
  unfold dualRow eval
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem eval_rank_one (g k : Tensor) (c : Chart) (p w x y : X) (a : ℝ)
    (hk : ∀ i j, k c p i j = a * dualRow g c p w i * dualRow g c p w j) :
    eval k c p x y = a * eval g c p w x * eval g c p w y := by
  rw [← dualRow_contract g c p w x, ← dualRow_contract g c p w y]
  unfold eval
  rw [Finset.mul_sum _ _ a, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hk]
  ring

theorem eval_diagonal_sum (g : Tensor) (c : Chart) (p u v : X) :
    eval g c p (u+v) (u+v) =
      eval g c p u u + eval g c p u v + eval g c p v u + eval g c p v v := by
  unfold eval
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

end Atlas

/-- Polarizing the known squared lengths gives all four pairings. -/
theorem Background.Model.flat_gram {d : Data} (m : Background.Model d)
    (t : ℝ) (q : Label) (ht : regular t) :
    d.b.pull d.g d.b.T d.b.T t q = 1 ∧ d.b.pull d.g d.b.X d.b.X t q = 1 ∧
    d.b.pull d.g d.b.T d.b.X t q = 0 ∧ d.b.pull d.g d.b.X d.b.T t q = 0 := by
  have h₁ := Background.model_flat_pair m t q 1 0 ht
  have h₂ := Background.model_flat_pair m t q 0 1 ht
  have h₃ := Background.model_flat_pair m t q 1 1 ht
  norm_num [one_smul, zero_smul] at h₁ h₂ h₃
  rw [Atlas.eval_diagonal_sum, h₁, h₂,
    m.initial.eval_symm _ _ (d.b.X t q) (d.b.T t q)] at h₃
  unfold Cylinder.pull
  refine ⟨h₁, h₂, by linarith only [h₃], ?_⟩
  rw [m.initial.eval_symm]
  linarith only [h₃]

/-- The two second derivatives of the band tensor used in equation (1). -/
structure BandRegularity (d : Data) : Prop where
  radial : ∀ t, regular t → ∀ q, TwiceAt (fun y =>
      d.b.pull d.kBand d.b.X d.b.X y q) t
  time : ∀ t, regular t → ∀ q, TwiceAt (fun s =>
      d.b.pull d.kBand d.b.T d.b.T t (d.b.φ s q)) 0

/-- Elementary lift formulas at regular points. No smooth extension of an
arbitrary scalar is assumed. Only the fields used in the construction
must produce a smooth family. -/
structure LiftComponents (d : Data) (l : Lift) : Prop where
  radial : ∀ t, regular t → ∀ q i j,
    l.radial d.F d.g (d.b.chart t q) (d.b.point t q) i j =
      d.F t * d.g (d.b.chart t q) (d.b.point t q) i j
  dtSq : ∀ f t, regular t → ∀ q i j,
    l.dtSq f (d.b.chart t q) (d.b.point t q) i j =
      f t q * Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.T t q) i *
        Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.T t q) j
  alphaSq : ∀ f t, regular t → ∀ q i j,
    l.alphaSq f (d.b.chart t q) (d.b.point t q) i j =
      f t q * Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.X t q) i *
        Atlas.dualRow d.g (d.b.chart t q) (d.b.point t q) (d.b.X t q) j
  band : BandRegularity d
  conformal : ∀ t, regular t → TwiceAt d.F t

namespace LiftComponents

theorem pull_radial {d : Data} {l : Lift} (h : LiftComponents d l)
    (u v : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
    d.b.pull (l.radial d.F d.g) u v t q = d.F t * d.b.pull d.g u v t q := by
  unfold Cylinder.pull Atlas.eval
  simp only [Finset.mul_sum, h.radial t ht q, mul_assoc]

theorem eval_second (d : Data) (l : Lift) (T : ℝ) (B : FieldOnCylinder)
    (c : Atlas.Chart) (p u v : Atlas.X) :
    Atlas.eval (second d l T B) c p u v =
      d.scale * Atlas.eval d.kBand c p u v + 2 * Atlas.eval (l.radial d.F d.g) c p u v +
      Atlas.eval (l.dtSq (timeCorrection d T)) c p u v +
      Atlas.eval (l.alphaSq (d.radialPrimitive T B)) c p u v := by
  simp only [Atlas.eval, second, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem pull_second {d : Data} {l : Lift} (h : LiftComponents d l)
    (T : ℝ) (B : FieldOnCylinder) (u v : ℝ → Label → Atlas.X)
    (t : ℝ) (q : Label) (ht : regular t) :
    d.b.pull (second d l T B) u v t q =
      d.scale * d.b.pull d.kBand u v t q + 2 * (d.F t * d.b.pull d.g u v t q) +
      timeCorrection d T t q * d.b.pull d.g d.b.T u t q * d.b.pull d.g d.b.T v t q +
      d.radialPrimitive T B t q * d.b.pull d.g d.b.X u t q * d.b.pull d.g d.b.X v t q := by
  rw [← h.pull_radial u v t q ht]
  unfold Cylinder.pull
  rw [eval_second, Atlas.eval_rank_one _ _ _ _ _ _ _ _ (h.dtSq (timeCorrection d T) t ht q),
    Atlas.eval_rank_one _ _ _ _ _ _ _ _ (h.alphaSq (d.radialPrimitive T B) t ht q)]

theorem components {d : Data} {l : Lift} (h : LiftComponents d l)
    (m : Background.Model d) : ComponentData d l := by
  refine ⟨?_, ?_, ?_, h.band.radial, h.band.time, h.conformal⟩
  all_goals
    intro T _ b t ht q
    obtain ⟨htt, hxx, htx, hxt⟩ := m.flat_gram t q ht
    rw [h.pull_second _ _ _ _ t q ht]
    simp only [htt, hxx, htx, hxt, mul_one, mul_zero, add_zero]

end LiftComponents

/-- Regular inverse coordinates in a given chart, including the chart
vectors of the two distinguished fields. The cores are represented by
`none`. The equal conformal endpoint values let us use F(0) on both. -/
structure OrbitPoint where
  t : ℝ
  q : Label
  T : Atlas.X
  X : Atlas.X

def OrbitPoint.move (L : Atlas.X →L[ℝ] Atlas.X) (a : OrbitPoint) : OrbitPoint :=
  ⟨a.t, a.q, L a.T, L a.X⟩

structure OrbitCoordinates (b : Cylinder) where
  read : Atlas.Chart → Atlas.X → Option OrbitPoint
  recover : ∀ t q, regular t → read (b.chart t q) (b.point t q) =
    some ⟨t, q, b.T t q, b.X t q⟩
  base : ∀ a v p, Atlas.z p ≠ 0 →
    read (!a, v) (Atlas.changeBase v p) =
      (read (a, v) p).map (OrbitPoint.move (fderiv ℝ (Atlas.changeBase v) p))
  fiber : ∀ a v p, Atlas.w p ≠ 0 →
    read (a, !v) (Atlas.changeFiber p) =
      (read (a, v) p).map (OrbitPoint.move (fderiv ℝ Atlas.changeFiber p))

/-- A chart only has to encode one regular label for each point of the
cylinder. Transport of the two distinguished vectors will follow from
the derivative cocycle for the four charts. -/
def Cylinder.RegularInjective (b : Cylinder) : Prop :=
  ∀ {s t : ℝ} {p q : Label}, regular s → regular t →
    Atlas.SamePoint (b.chart s p) (b.point s p) (b.chart t q) (b.point t q) →
      s = t ∧ p = q

namespace OrbitCoordinates
open Atlas

def liesOver (b : Cylinder) (c : Chart) (p : X) (a : ℝ × Label) : Prop :=
  regular a.1 ∧ SamePoint (b.chart a.1 a.2) (b.point a.1 a.2) c p

def inChart (b : Cylinder) (c : Chart) (a : ℝ × Label) : OrbitPoint :=
  OrbitPoint.move (fderiv ℝ (chartChange (b.chart a.1 a.2) c) (b.point a.1 a.2))
    ⟨a.1, a.2, b.T a.1 a.2, b.X a.1 a.2⟩

def readAt (b : Cylinder) (c : Chart) (p : X) : Option OrbitPoint := by
  classical
  exact if h : ∃ a, liesOver b c p a then some (inChart b c (Classical.choose h)) else none

theorem readAt_known {b : Cylinder} (hi : b.RegularInjective)
    {c : Chart} {p : X} {a : ℝ × Label} (ha : liesOver b c p a) :
    readAt b c p = some (inChart b c a) := by
  have hex : ∃ x, liesOver b c p x := ⟨a, ha⟩
  have hx := Classical.choose_spec hex
  have hu := hi hx.1 ha.1 (hx.2.trans ha.2.symm)
  have he : Classical.choose hex = a := Prod.ext hu.1 hu.2
  rw [readAt, dif_pos hex, he]

theorem readAt_change {b : Cylinder} (hi : b.RegularInjective)
    {c d : Chart} {p q : X} (h : SamePoint c p d q) :
    readAt b d q = (readAt b c p).map (OrbitPoint.move (fderiv ℝ (chartChange c d) p)) := by
  by_cases hex : ∃ a, liesOver b c p a
  · obtain ⟨a, ha⟩ := hex
    have hb : liesOver b d q a := ⟨ha.1, ha.2.trans h⟩
    obtain ⟨hc, hp⟩ := samePoint_iff_change.mp ha.2
    have hd := (samePoint_iff_change.mp hb.2).1
    have hcomp := chartChange_derivative_cocycle hc hd
    rw [hp] at hcomp
    rw [readAt_known hi ha, readAt_known hi hb, Option.map_some]
    unfold inChart
    rw [← hcomp]
    rfl
  · have he : ¬∃ a, liesOver b d q a := by
      rintro ⟨a, ha⟩
      exact hex ⟨a, ha.1, ha.2.trans h.symm⟩
    rw [readAt, dif_neg he, readAt, dif_neg hex]
    rfl

/-- A concrete choice of inverse coordinates, defined without a choice
of chart representative beyond the data of the cylinder itself. -/
def of_injective {b : Cylinder} (hi : b.RegularInjective) : OrbitCoordinates b where
  read := readAt b
  recover := by
    intro t q ht
    have ha : liesOver b (b.chart t q) (b.point t q) (t,q) :=
      ⟨ht, SamePoint.refl _ _⟩
    rw [readAt_known hi ha]
    simp only [inChart, chartChange_refl, fderiv_id, OrbitPoint.move]
    rfl
  base := by
    intro a v p hp
    have he : chartChange (a,v) (!a,v) = changeBase v := by
      funext x
      cases a <;> simp [chartChange, acrossBase, acrossFiber]
    rw [readAt_change hi (SamePoint.base a v p hp), he]
  fiber := by
    intro a v p hp
    have he : chartChange (a,v) (a,!v) = changeFiber := by
      funext x
      cases v <;> simp [chartChange, acrossBase, acrossFiber]
    rw [readAt_change hi (SamePoint.fiber a v p hp), he]

def radialTime {b : Cylinder} (r : OrbitCoordinates b) (c : Chart) (p : X) : ℝ :=
  match r.read c p with
  | none => 0
  | some a => a.t

/-- Scalar times the square of the metric dual, zero on the cores. -/
def square {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor) (U : OrbitPoint → X)
    (f : FieldOnCylinder) : Tensor := fun c p i j =>
  match r.read c p with
  | none => 0
  | some a => f a.t a.q * dualRow g c p (U a) i * dualRow g c p (U a) j

def lift {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor) : Lift where
  radial F k c p i j := F (r.radialTime c p) * k c p i j
  dtSq := r.square g OrbitPoint.T
  alphaSq := r.square g OrbitPoint.X

theorem formulas {d : Data} (r : OrbitCoordinates d.b) (hb : BandRegularity d)
    (hf : ConformalData d.F) : LiftComponents d (r.lift d.g) := by
  refine ⟨?_, ?_, ?_, hb, fun t _ => ⟨Filter.Eventually.of_forall hf.diff, hf.diff' t⟩⟩
  · intro t ht q i j
    simp only [lift, radialTime, r.recover t q ht]
  · intro f t ht q i j
    simp only [lift, square, r.recover t q ht]
  · intro f t ht q i j
    simp only [lift, square, r.recover t q ht]

theorem square_eval {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor)
    (U : OrbitPoint → X) (f : FieldOnCylinder) (c : Chart) (p u v : X) :
    eval (r.square g U f) c p u v =
    match r.read c p with
    | none => 0
    | some a => f a.t a.q * eval g c p (U a) u * eval g c p (U a) v := by
  cases h : r.read c p with
  | none => simp [eval, square, h]
  | some a =>
    exact eval_rank_one g (r.square g U f) c p (U a) u v (f a.t a.q)
      (by intro i j; simp only [square, h])

theorem square_compatible {b : Cylinder} (r : OrbitCoordinates b) {g : Tensor}
    (hg : Compatible g) (U : OrbitPoint → X)
    (hu : ∀ L a, U (OrbitPoint.move L a) = L (U a))
    (f : FieldOnCylinder) : Compatible (r.square g U f) := by
  constructor
  · intro a v p hp x y
    rw [r.square_eval, r.square_eval, r.base a v p hp]
    cases r.read (a, v) p with
    | none => rfl
    | some w =>
      simp only [Option.map_some, hu, hg.1 a v p hp]
      rfl
  · intro a v p hp x y
    rw [r.square_eval, r.square_eval, r.fiber a v p hp]
    cases r.read (a, v) p with
    | none => rfl
    | some w =>
      simp only [Option.map_some, hu, hg.2 a v p hp]
      rfl

theorem radial_eval {b : Cylinder} (r : OrbitCoordinates b) (g k : Tensor)
    (F : ℝ → ℝ) (c : Chart) (p x y : X) :
    eval ((r.lift g).radial F k) c p x y = F (r.radialTime c p) * eval k c p x y := by
  simp only [eval, lift, Finset.mul_sum, mul_assoc]

theorem radial_compatible {b : Cylinder} (r : OrbitCoordinates b) (g : Tensor)
    {k : Tensor} (hk : Compatible k) (F : ℝ → ℝ) :
    Compatible ((r.lift g).radial F k) := by
  constructor
  · intro a v p hp x y
    rw [r.radial_eval, r.radial_eval, hk.1 a v p hp]
    unfold radialTime
    rw [r.base a v p hp]
    cases r.read (a, v) p <;> rfl
  · intro a v p hp x y
    rw [r.radial_eval, r.radial_eval, hk.2 a v p hp]
    unfold radialTime
    rw [r.fiber a v p hp]
    cases r.read (a, v) p <;> rfl

/-- Compatibility of the whole order-two tensor on all chart overlaps,
including at the cores. Smoothness there is a separate analytic issue. -/
theorem second_compatible {d : Data} (r : OrbitCoordinates d.b)
    (hg : Compatible d.g) (hk : Compatible d.kBand) (T : ℝ) (B : FieldOnCylinder) :
    Compatible (second d (r.lift d.g) T B) := by
  have hr := r.radial_compatible d.g hg d.F
  have ht : Compatible ((r.lift d.g).dtSq (timeCorrection d T)) :=
    r.square_compatible hg OrbitPoint.T (fun _ _ => rfl) _
  have hx : Compatible ((r.lift d.g).alphaSq (d.radialPrimitive T B)) :=
    r.square_compatible hg OrbitPoint.X (fun _ _ => rfl) _
  constructor
  · intro a v p hp x y
    rw [LiftComponents.eval_second, LiftComponents.eval_second,
      hk.1 a v p hp x y, hr.1 a v p hp x y, ht.1 a v p hp x y, hx.1 a v p hp x y]
  · intro a v p hp x y
    rw [LiftComponents.eval_second, LiftComponents.eval_second,
      hk.2 a v p hp x y, hr.2 a v p hp x y, ht.2 a v p hp x y, hx.2 a v p hp x y]

end OrbitCoordinates

/-- Fix the lift directly from the regular cylinder, transporting its
inverse labels by the atlas cocycle. -/
def Data.canonicalLift (d : Data) (hi : d.b.RegularInjective) : Lift :=
  (OrbitCoordinates.of_injective hi).lift d.g

theorem Data.canonical_components (d : Data) (hi : d.b.RegularInjective)
    (hb : BandRegularity d) (hf : ConformalData d.F) (m : Background.Model d) :
    ComponentData d (d.canonicalLift hi) :=
  ((OrbitCoordinates.of_injective hi).formulas hb hf).components m

theorem Data.canonical_compatible (d : Data) (hi : d.b.RegularInjective)
    (m : Background.Model d) (hk : Atlas.Compatible d.kBand)
    (T : ℝ) (B : FieldOnCylinder) :
    Atlas.Compatible (second d (d.canonicalLift hi) T B) :=
  (OrbitCoordinates.of_injective hi).second_compatible m.initial.transition hk T B

end Twisted
end

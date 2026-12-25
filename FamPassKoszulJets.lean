import FamPassKoszulLaw

/-! The actual derivatives at s = 0 of the ambient four-tensor.
No estimate on derivatives of inverse entries is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology

def radial (g k : Tensor) (a : Chart) (E : Fields) (p : X) (i j : I4) (s : ℝ) :=
  PacketChart.R4 (family g k 0 s) (inverseField (family g k 0 s)) a p
    (E 0 p) (E i p) (E 0 p) (E j p)

structure Polar (g k : Tensor) (a : Chart) (E : Fields) (B : Brackets) (p : X)
    (F b x P Q R : X → ℝ) : Prop where
  metric : IsMetric g (inverseField g)
  variation : Variation k
  lengths : Reads g a E (diag (Radial.lengths F b)) p
  horizontal : Reads k a E (horiz x P Q R) p
  law : Law E B p b x P Q R
  angular : F p ≠ 0
  transverse : b p ≠ 0

namespace Polar
variable {E : Fields} {B : Brackets} {p : X} {F b x P Q R : X → ℝ}
    {g k : Tensor} {a : Chart} (L : Polar g k a E B p F b x P Q R)
local notation "D" => (dir (Y:=ℝ) E 0)
local notation "r" => (radial g k a E p)
include L

theorem formulas :
    ∀ᶠ s in 𝓝 (0:ℝ),
      r 2 2 s = a44 (b p) (D b p) (D (D b) p) (x p) (P p) (Q p) (R p) s ∧
      r 2 3 s = a45 (b p) (D b p) (x p) (P p) (Q p) (R p) s ∧
      r 3 2 s = a45 (b p) (D b p) (x p) (P p) (Q p) (R p) s ∧
      r 3 3 s = a55 (b p) (x p) (P p) (Q p) (R p) s := by
  filter_upwards [Leaf.nearby L.metric L.variation,det_ne (x p) (P p) (Q p) (R p) L.transverse]
    with s hs hD
  let u := fun y => b y+s*(x y*P y)
  let v := fun y => s*(x y*Q y)
  let w := fun y => 1+s*(x y*R y)
  change u p*w p-v p^2 ≠ 0 at hD
  have hd := det_block (b:=u) (d:=w) (c:=v) L.angular hD
  have hr (i j : I4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :=
    (full_curvature hs L.law.frame (reads_pencil L.lengths L.horizontal s) hd 0 i 0 j).trans
      (full_block (b:=u) (d:=w) (c:=v) L.angular hD E L.law.normal i j hi hj)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := L.law.jets F s
  change D (block F u v w 2 2) p = _ at h₁
  change D (block F u v w 2 3) p = _ at h₂
  change D (block F u v w 3 2) p = _ at h₃
  change D (block F u v w 3 3) p = _ at h₄
  change D (D (block F u v w 2 2)) p = _ at h₅
  change D (D (block F u v w 2 3)) p = _ at h₆
  change D (D (block F u v w 3 2)) p = _ at h₇
  change D (D (block F u v w 3 3)) p = _ at h₈
  have h2 : (2:I4) = 2 ∨ (2:I4) = 3 := .inl rfl
  have h3 : (3:I4) = 2 ∨ (3:I4) = 3 := .inr rfl
  unfold radial
  rw [hr 2 2 h2 h2,hr 2 3 h2 h3,hr 3 2 h3 h2,hr 3 3 h3 h3,h₅,h₆,h₇,h₈,h₁,h₂,h₃,h₄]
  simp only [a44,a45,a55,u,v,w,neg_zero,zero_div,zero_add,quotient]
  refine ⟨trivial,trivial,?_,trivial⟩
  ring

theorem derivatives :
    deriv (r 2 2) 0 = (2*(D b p/b p)*P p - x p*(D b p/b p)^2*P p)/4 ∧
    deriv (r 2 3) 0 = (D b p/b p)*Q p/4 ∧
    deriv (r 3 2) 0 = (D b p/b p)*Q p/4 ∧
    deriv (r 3 3) 0 = 0 ∧
    deriv (deriv (r 3 3)) 0 / 2 = ((Q p)^2/b p+(R p)^2)/4 := by
  have h₁ := L.formulas.mono fun _ h => h.1
  have h₂ := L.formulas.mono fun _ h => h.2.1
  have h₃ := L.formulas.mono fun _ h => h.2.2.1
  have h₄ := L.formulas.mono fun _ h => h.2.2.2
  exact ⟨(a44_deriv _ _ _ _ _ _ L.transverse).congr_of_eventuallyEq h₁ |>.deriv,
    (a45_deriv _ _ _ _ _ L.transverse).congr_of_eventuallyEq h₂ |>.deriv,
    (a45_deriv _ _ _ _ _ L.transverse).congr_of_eventuallyEq h₃ |>.deriv,
    (a55_deriv _ _ _ _ L.transverse).congr_of_eventuallyEq h₄ |>.deriv,
    (congrArg (fun u : ℝ => u / 2) (EventuallyEq.deriv_eq (EventuallyEq.deriv h₄))).trans
      (a55_second _ _ _ _ L.transverse)⟩

end Polar
end Twisted.Atlas.Moving.Radial
end


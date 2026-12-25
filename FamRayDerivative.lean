import FamRaySymbol
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Twisted.Inward
open Atlas Atlas.Moving Filter Topology
open Metric10.CoreRow (lead tail)
open scoped ContDiff

namespace Point

structure Jet (a : Point) (E : Fields) (C : Brackets) (G : Lengths) (x : X) : Prop where
  val : ∀ i, G i x = a.g i
  one : ∀ i j, Scalar E i x (G j) (a.dg i j)
  two : ∀ i j k, Scalar E i x (dir E j (G k)) (a.ddg i j k)
  bracket : ∀ i j k, C i j k x = a.B i j k
  rate : ∀ i j k l, Scalar E i x (C j k l) (a.dB i j k l)

variable {a : Point} {E : Fields} {C : Brackets} {G : Lengths} {x : X}
    (h : Jet a E C G x)
include h

theorem Jet.first (i j k : I4) :
    dir E i (diag G j k) x = if j = k then a.dg i j else 0 := by
  unfold diag
  by_cases h' : j = k
  · simpa only [h',if_true] using (h.one i j).eq
  simp [h',dir]

theorem Jet.second (r i j k : I4) :
    Scalar E r x (dir E i (diag G j k)) (if j = k then a.ddg r i j else 0) := by
  unfold diag
  by_cases h' : j = k
  · simpa only [h',if_true] using h.two r i j
  simp only [h',if_false]
  simp only [show dir E i (fun _ => (0:ℝ)) = fun _ => 0 by funext y; simp [dir]]
  exact ⟨differentiableAt_const _, by simp [dir]⟩

theorem Jet.prod (r i j k : I4) :
    Scalar E r x (fun y => C i j k y * G k y) (a.dProd r i j k) := by
  have u := h.rate r i j k
  have v := h.one r k
  refine ⟨u.diff.fun_mul v.diff,?_⟩
  rw [dProd,← h.val,← h.bracket,← u.eq,← v.eq]
  unfold dir
  rw [fderiv_fun_mul u.diff v.diff]
  simp [mul_comm,add_comm]

theorem Jet.symbol (i j k : I4) : gamma E C G i j k x = a.sym i j k := by
  simp only [gamma,sym,h.first,h.val,h.bracket]

theorem Jet.dsymbol (r i j k : I4) :
    dir E r (gamma E C G i j k) x = a.dsym r i j k :=
  ((((((h.second r i j k).add (h.second r j i k)).sub (h.second r k i j)).sub
    (h.prod r j k i)).add (h.prod r k i j)).add (h.prod r i j k)).half.eq

theorem Jet.formula_eq (i j k l : I4) : formula E C G i j k l x = a.cov i j k l := by
  simp only [formula,cov,h.dsymbol,h.symbol,h.bracket,h.val]

theorem Jet.component {g g' : Atlas.Tensor} {c : Chart} (hg : IsMetric g g')
    (hf : LocalFrame E C x) (hr : Reads g c E (diag G) x) (hF : 0 < a.F) (hb : 0 < a.b)
    (i j k l : I4) :
    PacketChart.R4 g g' c x (E i x) (E j x) (E k x) (E l x) = a.cov i j k l := by
  have hn (t : I4) : G t x ≠ 0 := by
    rw [h.val]
    fin_cases t <;> simp [Point.g,hF.ne',hb.ne']
  rw [Moving.curvature hg hf hr hn,h.formula_eq]

end Point
end Twisted.Inward
end

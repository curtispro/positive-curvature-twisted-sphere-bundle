import FamRaySymbol
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000
namespace Twisted.Inward
open Atlas Atlas.Moving Filter Topology
open Metric10.CoreRow (lead tail)
open scoped ContDiff

namespace Point
variable (a : Point) (h : 0 < a.F) (hb : 0 < a.b)

include h hb in
theorem upper (i j : Fin 5) (hij : i ≤ j) :
    a.shifted i j = a.table i j := by
  fin_cases i <;> fin_cases j <;> try (simp only [Fin.le_def] at hij; norm_num at hij; done)
  all_goals
    simp [shifted,raw,cov,lead,tail,Fin.sum_univ_four,dsym,dProd,dB,sym,B,g,dg,ddg,bracket,
      table,grid]
  all_goals field_simp <;> ring

end Point
end Twisted.Inward
end

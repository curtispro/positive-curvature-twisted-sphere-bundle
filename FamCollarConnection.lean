import FamCollarMetric

/-! Twice the lower connection, evaluated from the cylinder Koszul rule. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.FamCollar
open Geo Geo.Koszul
variable (u v : Radius)

theorem conn_00 : gamma (metric u v) 0 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_01 : gamma (metric u v) 0 1 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_10 : gamma (metric u v) 1 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_11 : gamma (metric u v) 1 1 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_02 : gamma (metric u v) 0 2 = ![0,0,D (coeff u),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_03 : gamma (metric u v) 0 3 = ![0,0,0,D (coeff v)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_12 : gamma (metric u v) 1 2 = ![0,0,0,2*((coeff u)+(coeff v)-1)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]
  apply extR; intro t ht q; simp; ring

theorem conn_13 : gamma (metric u v) 1 3 = ![0,0,-2*((coeff u)+(coeff v)-1),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]
  apply extR; intro t ht q; simp; ring

theorem conn_20 : gamma (metric u v) 2 0 = ![0,0,D (coeff u),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_21 : gamma (metric u v) 2 1 = ![0,0,0,2*((coeff u)-(coeff v)-1)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]
  apply extR; intro t ht q; simp; ring

theorem conn_22 : gamma (metric u v) 2 2 = ![-D (coeff u),0,0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_23 : gamma (metric u v) 2 3 = ![0,2*((coeff v)-(coeff u)+1),0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]
  apply extR; intro t ht q; simp; ring

theorem conn_30 : gamma (metric u v) 3 0 = ![0,0,0,D (coeff v)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

theorem conn_31 : gamma (metric u v) 3 1 = ![0,0,2*((coeff u)-(coeff v)+1),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]
  apply extR; intro t ht q; simp; ring

theorem conn_32 : gamma (metric u v) 3 2 = ![0,2*((coeff v)-(coeff u)-1),0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]
  apply extR; intro t ht q; simp; ring

theorem conn_33 : gamma (metric u v) 3 3 = ![-D (coeff v),0,0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,metric]

end Twisted.FamCollar
end

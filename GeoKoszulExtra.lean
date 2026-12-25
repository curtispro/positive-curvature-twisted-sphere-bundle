import GeoKoszul

/-! Twice the background connection of the first kind along I and J. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Geo.Koszul
open PolarCalculation

theorem gamma_back_20 : gamma back 2 0 = ![0,0,D a,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_21 : gamma back 2 1 = ![0,0,0,2*(a-b-1)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; ring

theorem gamma_back_22 : gamma back 2 2 = ![-D a,0,0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_23 : gamma back 2 3 = ![0,2*(b-a+1),0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; ring

theorem gamma_back_30 : gamma back 3 0 = ![0,0,0,D b] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_31 : gamma back 3 1 = ![0,0,2*(a-b+1),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; ring

theorem gamma_back_32 : gamma back 3 2 = ![0,2*(b-a-1),0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp [show atR ht q 2 = 2 by rfl]; ring

theorem gamma_back_33 : gamma back 3 3 = ![-D b,0,0,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

end Twisted.Geo.Koszul
end

import GeoKoszul

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology
@[simp] theorem at_two {t : ℝ} (ht : regular t) (q : Label) : atR ht q 2 = 2 := rfl
@[simp] theorem at_four {t : ℝ} (ht : regular t) (q : Label) : atR ht q 4 = 4 := rfl


theorem gamma_back_00 : gamma back 0 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_01 : gamma back 0 1 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_10 : gamma back 1 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_11 : gamma back 1 1 = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_02 : gamma back 0 2 = ![0,0,D a,0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_03 : gamma back 0 3 = ![0,0,0,D b] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]

theorem gamma_back_12 : gamma back 1 2 = ![0,0,0,2*(a+b-1)] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp; ring

theorem gamma_back_13 : gamma back 1 3 = ![0,0,-2*(a+b-1),0] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,back]
  apply extR; intro t ht q; simp; ring


theorem gamma_raw_00 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 0 0 = ![D z.h,-U z.h,aa z,ab z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,aa,ab] <;>
    apply extR <;> intro t ht q <;> norm_num <;> ring

theorem gamma_raw_01 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 0 1 = ![U z.h,D z.k,ba z,bb z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,ba,bb]

theorem gamma_raw_10 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 1 0 = ![U z.h,D z.k,ba z,bb z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,ba,bb] <;> abel

theorem gamma_raw_11 (z : Slice) (n : Fin 3 → R) :
    gamma (variation z n) 1 1 = ![-D z.k,U z.k,ca z,cb z] := by
  funext i
  fin_cases i <;> simp [gamma,dir,bracket,variation,ca,cb] <;>
    apply extR <;> intro t ht q <;> norm_num <;> ring



variable {t : ℝ} (ht : regular t) (q : Label)

/-- Twice the connection difference contribution before raising indices. -/
def linear (g : Form) (i j k l : Idx) : R :=
  dir i (gamma g j l k) - dir j (gamma g i l k) -
    bracket (fun m => gamma g m l k) i j

/-- C(i,j,k,l)=⟨R(i,j) l,k⟩. With lower symbols, the derivatives of
    the inverse cancel by metric compatibility. -/
def curvature (g : Form) (i j k l : Idx) : ℝ :=
  atR ht q (linear g i j k l) / 2 +
    (pair ht q g (gamma g i l) (gamma g j k) -
     pair ht q g (gamma g j l) (gamma g i k)) / 4

def tk (g : Form) (k l : Idx) : ℝ := curvature ht q g 0 1 k l

theorem tk_eq (g : Form) (k l : Idx) :
    tk ht q g k l = atR ht q (D (gamma g 1 l k) - U (gamma g 0 l k)) / 2 +
      (pair ht q g (gamma g 0 l) (gamma g 1 k) -
       pair ht q g (gamma g 1 l) (gamma g 0 k)) / 4 := by
  simp [tk,curvature,linear,dir,bracket]


end Twisted.Geo.Koszul
end

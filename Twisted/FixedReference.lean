import Twisted.Cylinder
import Twisted.Radial

/-!
# Fixed round reference data for Sections 6 and 8

Use quaternion components ordered (1,i,j,k). The round Clairaut function
is the k component of q k q⁻¹. The power coefficients are in ascending
order. checks/replay.py compares them to two algebraic derivations.
The interval inequalities and the passage from geometry to these integrals
are mathematical obligations, independent of that coefficient replay.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted

def roundClairaut (q : Label) : ℝ :=
  q.val 0 ^ 2 - q.val 1 ^ 2 - q.val 2 ^ 2 + q.val 3 ^ 2

def special (q : Label) : Prop :=
  roundClairaut q = 0 ∨ roundClairaut q = 1 ∨ roundClairaut q = -1

theorem round_levels_realized :
    (∃ q, roundClairaut q = 0) ∧ (∃ q, roundClairaut q = 1) ∧
    (∃ q, roundClairaut q = -1) := by
  refine ⟨⟨⟨![(1:ℝ)/2, 1/2, 1/2, 1/2], ?_⟩, ?_⟩,
          ⟨⟨![1,0,0,0], ?_⟩, ?_⟩, ⟨⟨![0,1,0,0], ?_⟩, ?_⟩⟩
  · norm_num [Fin.sum_univ_succ]
  · change (1 / 2 : ℝ)^2 - (1 / 2)^2 - (1 / 2)^2 + (1 / 2)^2 = 0
    norm_num
  · norm_num [Fin.sum_univ_succ]
  · change (1 : ℝ)^2 - 0^2 - 0^2 + 0^2 = 1
    norm_num
  · norm_num [Fin.sum_univ_succ]
  · change (0 : ℝ)^2 - 1^2 - 0^2 + 0^2 = -1
    norm_num

namespace Radial

def numCoeffs : List ℤ := [
  267776, 2495488, -695026688, 34226887680,
  -1002744807136, 20379330077504, -309127525719344, 3674625844164864,
  -35463736205561356, 285344256143270376, -1953368978823340066, 11558402625508803112,
  -59859958998416066920, 274054794906728693776, -1118142641267988288954, 4092135148853547817536,
  -13505107254444189538472, 40365342103528125422784, -109644328967257110531312, 271410538218935302303936,
  -613562780516948201949784, 1268747763707236710185360, -2402446582190172579080768, 4168447183697249592203872,
  -6628704965696546867278880, 9658844098599778461838528, -12888081978286086646958496, 15730904765073246659958528,
  -17537077008244162362138560, 17820409597979676963878272, -16463123374383706876319264, 13782935019390248874997120,
  -10415579055265077318504320, 7070114416978096811522560, -4285310589745554216786560, 2302287976853942546176000,
  -1086385929807884194134400, 445073291326719826310400, -155960972204134513286400, 45826944252356215296000,
  -10985942550905461440000, 2064194744629737600000, -285191895689424000000, 25771628995200000000,
  -1143188640000000000 ]

def denCoeffs : List ℤ := [
  12800, -307200, 4083200, -38016000,
  269424800, -1517059200, 6973629200, -26672916000,
  86067132800, -236656243200, 558459179600, -1136275605600,
  1998516438400, -3040454467200, 3996044363200, -4522462076800,
  4383174524800, -3608288972800, 2493396369600, -1422202268800,
  653458483200, -233079513600, 60750432000, -10330560000,
  864000000 ]

def horner (coeffs : List ℤ) (x : ℝ) : ℝ :=
  coeffs.foldr (fun (a : ℤ) (y : ℝ) => (a : ℝ) + x * y) 0

def referenceDensity (x : ℝ) : ℝ := horner numCoeffs x / horner denCoeffs x

def referenceCell (j : ℕ) : ℝ :=
  ∫ x in ((j : ℝ) / 128)..(((j : ℝ) + 1) / 128), referenceDensity x

def referenceCells : List ℝ := (List.range 128).map referenceCell

def referenceJ : ℝ := -4 * (-(18 : ℝ) / 5) + referenceCells.sum

/-- This proposition concerns the specified real integrals. -/
def IntegralBounds : Prop := List.Forall₂ CellBound roundedBounds referenceCells

theorem reference_gain (h : IntegralBounds) : (111 : ℝ) / 100 < referenceJ :=
  rounded_gain_lower referenceCells referenceJ h rfl

end Radial
end Twisted
end

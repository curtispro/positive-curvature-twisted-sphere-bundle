import FamPassKoszul
import FamLeafLinear

/-! The polar radial block in a moving frame. Only the brackets with the
radial direction and the radial components of the other brackets enter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving.Radial
open Filter Topology
open scoped ContDiff

def Normal (B : Brackets) (y : X) :=
  ∀ i j : I4, B 0 i j y = 0 ∧ B i 0 j y = 0 ∧ B i j 0 y = 0

def block (F b c d : X → ℝ) : Entries :=
  ![![fun _ => 1,0,0,0],![0,F,0,0],![0,0,b,c],![0,0,c,d]]

def lengths (F b : X → ℝ) : Lengths := ![fun _ => 1,F,b,fun _ => 1]

def horiz (x P Q R : X → ℝ) : Entries :=
  ![![0,0,0,0],![0,0,0,0],![0,0,fun y => x y*P y,fun y => x y*Q y],
    ![0,0,fun y => x y*Q y,fun y => x y*R y]]

def pencil (F b x P Q R : X → ℝ) (s : ℝ) :=
  block F (fun y => b y+s*(x y*P y)) (fun y => s*(x y*Q y)) (fun y => 1+s*(x y*R y))

variable {E : Fields} {B : Brackets} {p : X} {F b c d x P Q R : X → ℝ}
    {g k : Tensor} {a : Chart}

theorem reads_pencil (hg : Reads g a E (diag (lengths F b)) p)
    (hk : Reads k a E (horiz x P Q R) p) (s : ℝ) :
    Reads (family g k 0 s) a E (pencil F b x P Q R s) p := by
  filter_upwards [hg,hk] with y hy hz i j
  have he : eval 0 a y (E i y) (E j y) = 0 := by simp [eval]
  rw [eval_family,hy,hz,he]
  fin_cases i <;> fin_cases j <;> simp [pencil,block,horiz,diag,lengths]

theorem row_zero (F b c d : X → ℝ) (i : I4) :
    block F b c d 0 i = (fun _ => if i = 0 then 1 else 0) := by
  fin_cases i <;> rfl

theorem col_zero (F b c d : X → ℝ) (i : I4) :
    block F b c d i 0 = (fun _ => if i = 0 then 1 else 0) := by
  fin_cases i <;> rfl

theorem sym (F b c d : X → ℝ) (i j : I4) :
    block F b c d i j = block F b c d j i := by fin_cases i <;> fin_cases j <;> rfl

variable (E : Fields) (h : Normal B p) (F b c d : X → ℝ)
local notation "M" => (block F b c d)
include h in
theorem sym_zero (i j : I4) :
    lower E B M i j 0 p = -dir E 0 (M i j) p / 2 := by
  simp only [lower,col_zero,row_zero,(h _ _).1,(h _ _).2.1,zero_mul,Finset.sum_const_zero]
  simp [dir,(h _ _).2.2]

include h in
theorem zero_sym (i j : I4) :
    lower E B M 0 i j p = dir E 0 (M i j) p / 2 := by
  simp only [lower,row_zero,(h _ _).1,(h _ _).2.1,zero_mul,Finset.sum_const_zero]
  simp [dir,(h _ _).2.2]

include h in
theorem sym_mid (i j : I4) :
    lower E B M i 0 j p = dir E 0 (M i j) p / 2 := by
  simp only [lower,col_zero,row_zero,(h _ _).1,(h _ _).2.1,zero_mul,Finset.sum_const_zero]
  simp [dir,(h _ _).2.2]

include h in
theorem zero_zero (i : I4) : lower E B M 0 0 i p = 0 := by
  rw [zero_sym E h,row_zero]
  simp [dir]

theorem dir_half {f : X → ℝ} (w : I4) :
    dir E w (fun y => -f y / 2) p = -dir E w f p / 2 := by
  unfold dir
  simp only [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,← smul_eq_mul]
  change fderiv ℝ ((2:ℝ)⁻¹ • -f) p (E w p) = _
  rw [fderiv_const_smul_of_field,Pi.smul_apply,fderiv_neg]
  rfl

theorem formula_zero (hn : ∀ᶠ y in 𝓝 p, Normal B y) (i j : I4) :
    fullFormula E B M 0 i 0 j p =
      -dir E 0 (dir E 0 (M i j)) p / 2 + pair E B M 0 j i 0 p := by
  have h₁ : lower E B M i j 0 =ᶠ[𝓝 p] fun y => -dir E 0 (M i j) y / 2 :=
    hn.mono fun _ hy => sym_zero E hy F b c d i j
  have h₂ : lower E B M 0 j 0 =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hn] with y hy
    rw [zero_sym E hy,col_zero]
    simp [dir]
  have he {f t : X → ℝ} (i : I4) (h : f =ᶠ[𝓝 p] t) :
      dir E i f p = dir E i t p := by unfold dir;rw [h.fderiv_eq]
  have hh : pair E B M i j 0 0 p = 0 := by simp [pair,zero_zero E hn.self_of_nhds]
  rw [fullFormula,he 0 h₁,dir_half,he i h₂,hh]
  simp [dir,(hn.self_of_nhds _ _).1]

end Twisted.Atlas.Moving.Radial
end


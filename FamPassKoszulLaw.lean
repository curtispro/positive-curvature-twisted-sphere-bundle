import FamPassKoszulRates

/-! The radial calculation uses three horizontal coefficients P,Q,R.
The physical horizontal variation is x times the symmetric matrix
with rows (P,Q), (Q,R). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Moving
open Filter Topology

namespace Scalar
variable {E : Fields} {i : I4} {p : X} {f g : X → ℝ} {r s : ℝ}

theorem mul (hf : Scalar E i p f r) (hg : Scalar E i p g s) :
    Scalar E i p (fun y => f y * g y) (r*g p+f p*s) := by
  refine ⟨hf.diff.mul hg.diff,?_⟩
  rw [← hf.eq,← hg.eq]
  unfold dir
  rw [fderiv_fun_mul hf.diff hg.diff]
  simp
  ring

theorem const_mul (hf : Scalar E i p f r) (u : ℝ) :
    Scalar E i p (fun y => u * f y) (u*r) := by
  have h : Scalar E i p (fun _ => u) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  simpa using h.mul hf

theorem const_add (hf : Scalar E i p f r) (u : ℝ) :
    Scalar E i p (fun y => u + f y) r := by
  have h : Scalar E i p (fun _ => u) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  simpa using h.add hf

end Scalar

namespace Radial
variable {E : Fields} {B : Brackets} {p : X} {F b x P Q R : X → ℝ}
  {g k : Tensor} {a : Chart}

structure Law (E : Fields) (B : Brackets) (p : X) (b x P Q R : X → ℝ) : Prop where
  frame : LocalFrame E B p
  normal : ∀ᶠ y in 𝓝 p, Normal B y
  depth : ∀ᶠ y in 𝓝 p, Scalar E 0 y x 1
  horizP : ∀ᶠ y in 𝓝 p, Scalar E 0 y P 0
  horizQ : ∀ᶠ y in 𝓝 p, Scalar E 0 y Q 0
  horizR : ∀ᶠ y in 𝓝 p, Scalar E 0 y R 0
  regular : ContDiffAt ℝ 2 b p

theorem dir_eq {f g : X → ℝ} (i : I4) (he : f =ᶠ[𝓝 p] g) :
    dir E i f p = dir E i g p := by unfold dir; rw [he.fderiv_eq]

theorem rate (hx : Scalar E 0 p x 1) (hP : Scalar E 0 p P 0) (s : ℝ) :
    Scalar E 0 p (fun y => s*(x y*P y)) (s*P p) := by simpa using (hx.mul hP).const_mul s

theorem second_rate (hP : Scalar E 0 p P 0) {f : X → ℝ} {s : ℝ}
    (he : dir E 0 f =ᶠ[𝓝 p] fun y => s*P y) :
    dir E 0 (dir E 0 f) p = 0 := by
  rw [dir_eq _ he,(hP.const_mul s).eq,mul_zero]

namespace Law
variable (L : Law E B p b x P Q R)
include L

theorem jets (F : X → ℝ) (s : ℝ) :
    let m := pencil F b x P Q R s
    let D := dir (Y:=ℝ) E 0
    D (m 2 2) p = D b p+s*P p ∧ D (m 2 3) p = s*Q p ∧
      D (m 3 2) p = s*Q p ∧ D (m 3 3) p = s*R p ∧
      D (D (m 2 2)) p = D (D b) p ∧ D (D (m 2 3)) p = 0 ∧
      D (D (m 3 2)) p = 0 ∧ D (D (m 3 3)) p = 0 := by
  have hb : ∀ᶠ y in 𝓝 p, Scalar E 0 y b (dir E 0 b y) :=
    (L.regular.eventually (by norm_num)).mono fun _ h => ⟨h.differentiableAt (by norm_num),rfl⟩
  have h₂ : dir E 0 (fun y => b y+s*(x y*P y)) =ᶠ[𝓝 p] fun y => dir E 0 b y+s*P y := by
    filter_upwards [hb,L.depth,L.horizP] with y hy hx hP
    exact (hy.add (rate hx hP s)).eq
  have h₃ : dir E 0 (fun y => s*(x y*Q y)) =ᶠ[𝓝 p] fun y => s*Q y := by
    filter_upwards [L.depth,L.horizQ] with y hx hQ
    exact (rate hx hQ s).eq
  have h₄ : dir E 0 (fun y => 1+s*(x y*R y)) =ᶠ[𝓝 p] fun y => s*R y := by
    filter_upwards [L.depth,L.horizR] with y hx hR
    exact ((rate hx hR s).const_add 1).eq
  have hd : Scalar E 0 p (dir E 0 b) (dir E 0 (dir E 0 b) p) :=
    ⟨((L.regular.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply
      (L.frame.diff 0),rfl⟩
  have h₅ := (hd.add (L.horizP.self_of_nhds.const_mul s)).eq
  rw [mul_zero,add_zero] at h₅
  exact ⟨h₂.self_of_nhds,h₃.self_of_nhds,h₃.self_of_nhds,h₄.self_of_nhds,
    (dir_eq 0 h₂).trans h₅,second_rate L.horizQ.self_of_nhds h₃,
    second_rate L.horizQ.self_of_nhds h₃,second_rate L.horizR.self_of_nhds h₄⟩

end Law
end Radial
end Twisted.Atlas.Moving
end


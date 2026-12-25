import FamRealMetricWedge

/-! A moving frame on an open subset of one affine chart. Only its
two derivatives at the point and local bracket and metric identities
are needed. The frame need not come from a coordinate chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

namespace Twisted.Atlas.Moving
open Filter Topology
open scoped ContDiff

abbrev Fields := I4 → X → X
abbrev Brackets := I4 → I4 → I4 → X → ℝ
abbrev Entries := I4 → I4 → X → ℝ
abbrev Lengths := I4 → X → ℝ

def dir {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (E : Fields) (i : I4) (f : X → Y) (x : X) : Y := fderiv ℝ f x (E i x)

def HasBrackets (E : Fields) (B : Brackets) (x : X) : Prop :=
  ∀ i j, dir E i (E j) x - dir E j (E i) x = ∑ r, B i j r x • E r x

structure LocalFrame (E : Fields) (B : Brackets) (x : X) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 2 (E i) x
  bracket : ∀ᶠ y in 𝓝 x, HasBrackets E B y

def Reads (g : Tensor) (c : Chart) (E : Fields) (M : Entries) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ i j, eval g c y (E i y) (E j y) = M i j y

def diag (G : Lengths) : Entries := fun i j y => if i = j then G i y else 0

def lower (E : Fields) (B : Brackets) (M : Entries) (i j k : I4) (y : X) :=
  (dir E i (M j k) y + dir E j (M i k) y - dir E k (M i j) y -
    (∑ r, B j k r y * M i r y) + (∑ r, B k i r y * M j r y) +
    (∑ r, B i j r y * M k r y)) / 2

def gamma (E : Fields) (B : Brackets) (G : Lengths) (i j k : I4) (y : X) :=
  (dir E i (diag G j k) y + dir E j (diag G i k) y - dir E k (diag G i j) y -
    B j k i y * G i y + B k i j y * G j y + B i j k y * G k y) / 2

theorem lower_diag (E : Fields) (B : Brackets) (G : Lengths) :
    lower E B (diag G) = gamma E B G := by
  funext i j k y
  simp [lower,gamma,diag,mul_ite]

def matrix (M : Entries) (x : X) : Matrix I4 I4 ℝ := Matrix.of fun i j => M i j x

def pair (E : Fields) (B : Brackets) (M : Entries) (i j k l : I4) (x : X) :=
  ∑ r, ∑ s, (matrix M x)⁻¹ r s * lower E B M i j s x * lower E B M k l r x

def fullFormula (E : Fields) (B : Brackets) (M : Entries) (i j k l : I4) (x : X) :=
  dir E i (lower E B M j l k) x - dir E j (lower E B M i l k) x -
    (∑ r, B i j r x * lower E B M r l k x) -
    pair E B M j l i k x + pair E B M i l j k x

def formula (E : Fields) (B : Brackets) (G : Lengths) (i j k l : I4) (x : X) :=
  dir E i (gamma E B G j l k) x - dir E j (gamma E B G i l k) x -
    (∑ r, B i j r x * gamma E B G r l k x) -
    (∑ r, gamma E B G j l r x * gamma E B G i k r x / G r x) +
    (∑ r, gamma E B G i l r x * gamma E B G j k r x / G r x)

variable {E : Fields} {B : Brackets} {x : X} {g h : Tensor} {c : Chart} {M : Entries}

theorem LocalFrame.near (H : LocalFrame E B x) : ∀ᶠ y in 𝓝 x, LocalFrame E B y :=
  ((eventually_all.mpr (fun i => (H.smooth i).eventually (by norm_num))).and
    H.bracket.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩

theorem LocalFrame.diff (H : LocalFrame E B x) (i : I4) : DifferentiableAt ℝ (E i) x :=
  (H.smooth i).differentiableAt (by norm_num)

theorem LocalFrame.dir_diff (H : LocalFrame E B x) (i j : I4) :
    DifferentiableAt ℝ (dir E i (E j)) x :=
  (((H.smooth j).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl).clm_apply (H.diff i)

theorem LocalFrame.lie (H : LocalFrame E B x) (i j k : I4) :
    dir E i (dir E j (E k)) x - dir E j (dir E i (E k)) x =
      ∑ r, B i j r x • dir E r (E k) x := by
  have h := ((H.smooth k).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have hd (a b : I4) :
      dir E a (dir E b (E k)) x =
        fderiv ℝ (fderiv ℝ (E k)) x (E a x) (E b x) + fderiv ℝ (E k) x (dir E a (E b) x) := by
    unfold dir
    rw [fderiv_clm_apply h (H.diff b)]
    simp [add_comm]
  rw [hd,hd,(H.smooth k).isSymmSndFDerivAt (by norm_num) (E i x) (E j x),
    add_sub_add_left_eq_sub,← map_sub,H.bracket.self_of_nhds i j,map_sum]
  simp [dir]

def symb (g : Tensor) (c : Chart) (E : Fields) (i j k : I4) (x : X) :=
  mixedGamma g c x (E i x) (E j x) (E k x) +
    coordinateForm g c x (dir E i (E j) x) (E k x)

def cov (g h : Tensor) (c : Chart) (E : Fields) (i j : I4) (x : X) :=
  gammaVec g h c x (E i x) (E j x) + dir E i (E j) x

theorem cov_pair (hg : IsMetric g h) (c : Chart) (E : Fields) (x : X) (i j k : I4) :
    coordinateForm g c x (E k x) (cov g h c E i j x) = symb g c E i j k x := by
  rw [cov,map_add,gammaVec_pair hg,form_symm hg _ _ (E k x),symb]

end Twisted.Atlas.Moving
end


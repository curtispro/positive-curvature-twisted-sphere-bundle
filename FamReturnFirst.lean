import FamReturnTangent

/-! An explicit smooth first variation for the actual deformed cylinder.
    Its three flat components are computed before invoking the kernel
    identity. The later mixed gauge additions are separate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace Twisted.Glide
open End8 Atlas Hopf.AngularCharts Kernel9 Filter Topology Return7
open scoped ContDiff

variable {a p d : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A) (G : Gluing a p)
    (h : Return (flow a p) (τ a p) (δ a p) d)
local notation "B" => Glide.cylinder ha p hf hi
local notation "O" => coords ha p hf hi

def Gluing.Fm (q : Label) := tilted (fun x => G.l x.val) minus q
def Gluing.Fp (q : Label) := tilted (fun x => G.r x.val) plus (G.Q q)

def Gluing.solL : Solution (flow a p) G.Fm :=
  h.leftSolution (α := fun q => G.l q.val) G.leftInv

def Gluing.solR : Solution (flow a p) G.Fp :=
  h.rightSolution (β := fun q => G.r q.val) G.rightInv G.Q G.commutes

include ha in
theorem Gluing.solL_smooth : SmoothLabel (G.solL h).u :=
  left_smooth_label ha h (α := fun q => G.l q.val) G.leftInv ⟨G.l,G.leftSmooth,fun _ => rfl⟩

include ha in
theorem Gluing.solR_smooth : SmoothLabel (G.solR h).u :=
  right_smooth_label ha h (β := fun q => G.r q.val) G.rightInv
    ⟨G.r,G.rightSmooth,fun _ => rfl⟩ G.commutes ⟨G.R,G.mapSmooth,G.restrict⟩

def Gluing.first : Atlas.Tensor :=
  fill (O) radialSq (Lift.tangential a p) (G.solL h) (G.solR h)

theorem Gluing.first_variation : Variation (G.first ha hf hi h) := by
  have hv := radialSq_variation ha p hf hi
    (correction_smooth (G.solL_smooth ha h) (G.solR_smooth ha h))
    (correction_support (G.solL h) (G.solR h))
  have hk := Lift.variation ha p
  exact ⟨fun c i j n => (hk.smooth c i j n).add (hv.smooth c i j n),
    fun c x i j => congrArg₂ (· + ·) (hk.symmetry c x i j) (hv.symmetry c x i j),
    compatible_add hk.transition hv.transition⟩

theorem Gluing.first_germ (c : Chart) (x : Atlas.X) (hx : Atlas.w x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ i j, G.first ha hf hi h c y i j = Lift.tangential a p c y i j :=
  fill_germ (O) (core_charts ha p hf hi) radialSq (Lift.tangential a p)
    (G.solL h) (G.solR h) c x ((angular ha p hf hi).radialCharts.none.mpr hx)

theorem Gluing.first_entries (he : Ends A G) :
    Return7.Entries (B) (G.first ha hf hi h) (G.solL h) (G.solR h) :=
  fill_entries (O) _ _ (radialSq_dual ha p hf hi) (tangent_data ha hf hi G he)

theorem Gluing.first_kernel (he : Ends A G) (t : ℝ) (q : Label) (ht : regular t) :
    (B).lin (G.first ha hf hi h) t q = 0 :=
  (G.first_entries ha hf hi h he).kernel t q ht

theorem Gluing.first_radial (he : Ends A G) (t : ℝ) (q : Label) (ht : regular t) :
    (B).pull (G.first ha hf hi h) (B).T (B).T t q =
      spatialRadial ha p G.l G.r G.R (t,q.val) := by
  rw [(G.first_entries ha hf hi h he).tt t q ht]
  exact (radial_eval ha h (l := fun q => G.l q.val) (r := fun q => G.r q.val)
    (α := fun x => G.l x.2) (β := fun x => G.r x.2) (P := fun x => G.R x.2)
    G.leftInv (fun _ => rfl) G.rightInv (fun _ => rfl) G.commutes G.restrict t q).symm

/-- Smooth ambient extension of a fixed-time angular label map. The
    inverse coordinate charts only require smoothness on the spin sphere. -/
def labelExt (A : ℝ → Label ≃ Label) (t : ℝ) (x : Atlas.X) : Atlas.X :=
  LabelExtension.shell (LabelExtension.square x) • forwardValue A (LabelExtension.project (t,x))

theorem labelExt_eq (A : ℝ → Label ≃ Label) (t : ℝ) (q : Label) :
    labelExt A t q.val = (A t q).val := by
  rw [labelExt,LabelExtension.project_eq,show LabelExtension.square q.val = 1 from q.property,
    LabelExtension.shell_one,one_smul,forwardValue,onSphere_eq]

open LabelExtension
include hf in
theorem labelExt_smooth {t : ℝ} (ht : regular t) (n : ℕ) :
    ContDiff ℝ n (labelExt A t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hu : ContDiff ℝ n (fun y : Atlas.X => (t,y)) := contDiff_const.prodMk contDiff_id
  by_cases hx : 0 < square x
  · have he : ContDiffAt ℝ n (forwardValue A ∘ project) (t,x) :=
      ((hf n _ (project_mem (p := (t,x)) ht hx)).comp (t,x)
        (project_smooth n (t,x) hx).contDiffWithinAt
        (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hx)
    exact (shell.contDiff.comp (square_smooth n)).contDiffAt.smul (he.comp x hu.contDiffAt)
  · apply (contDiffAt_const (c := (0:Atlas.X))).congr_of_eventuallyEq
    filter_upwards [(hu.continuous.tendsto x).eventually (shell_vanish (p := (t,x)) hx)] with y hy
    exact (congrArg (fun s : ℝ => s • forwardValue A (project (t,y))) hy).trans (zero_smul _ _)

end Twisted.Glide

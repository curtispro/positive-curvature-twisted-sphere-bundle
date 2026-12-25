import FamReturnGlide
import FamCocycle

/-! The low modes require no resonant-orbit analysis. Compactness gives
    one neighborhood of p=0 valid for every label, including the equator
    and meridians. The explicit cylinder entries then solve the kernel PDE. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Twisted.Return7
open Kernel9 Filter Topology
open scoped ContDiff

variable {φ : SpinFlow} {f g : Label → ℝ}

theorem correction_support (A : Solution φ f) (B : Solution φ g) :
    InteriorSupport (correction A B) := by
  refine ⟨1/4,by norm_num,?_⟩
  intro t q ht
  rcases ht with ht|ht
  · obtain ⟨_,_,hl,hr⟩ := left_profiles ht
    simp [correction,hl,hr]
  · obtain ⟨_,_,hl,hr⟩ := right_profiles (t := t) (by linarith)
    simp [correction,hl,hr]

theorem correction_smooth {A : Solution φ f} {B : Solution φ g}
    (hm : SmoothLabel A.u) (hp : SmoothLabel B.u) : SmoothField (correction A B) := by
  obtain ⟨u,hu,eu⟩ := hm
  obtain ⟨v,hv,ev⟩ := hp
  refine ⟨fun z => -secondD bMinus z.1 * u z.2 - secondD bPlus z.1 * v z.2,?_,?_⟩
  · intro n
    have hl := contDiff_infty.mp (secondD_smooth bMinus_smooth) n
    have hr := contDiff_infty.mp (secondD_smooth bPlus_smooth) n
    exact (((hl.comp contDiff_fst).neg).mul ((hu n).comp contDiff_snd)).sub
      ((hr.comp contDiff_fst).mul ((hv n).comp contDiff_snd))
  · intro t q
    simp only [eu,ev,correction]

theorem kernel_identity (A : Solution φ f) (B : Solution φ g)
    (h : ∀ q, φ 0 q = q) (t : ℝ) (q : Label) :
    secondD (fun s => kXX f g s q) t + along φ (along φ (correction A B t)) q = 0 := by
  rw [kXX_second,correction_eq A B h]
  ring

end Twisted.Return7

namespace Twisted.Glide
open Return7 End8 Kernel9 Filter Topology
open scoped ContDiff
variable {a p d : ℝ}

theorem uniform_return (ha : 0 < a) :
    ∀ᶠ r : ℝ in 𝓝 0, Return (flow a r) (τ a r) (δ a r) 5 := by
  letI : CompactSpace Label := compact_labels
  have hc : Continuous (fun z : ℝ × Label => |δ a z.1 z.2|) :=
    ((delta_smooth ha 0).continuous.comp (f := fun z : ℝ × Label => (z.1,z.2.val))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).abs
  have hb : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ (Set.univ : Set Label), |δ a r q| < 2*Real.pi/5 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro q _
    apply hc.continuousAt.eventually (gt_mem_nhds _)
    simp only [show δ a 0 q = 0 by simp [δ,deltaExt,bend,elapsed,drift],abs_zero]
    positivity
  filter_upwards [hb] with r hr
  exact ⟨start a r,flow_add ha r,fixed_continuous ha r,period a r,invariant ha r,
    fun q => (hr q (Set.mem_univ _)).le,le_rfl,turn a r⟩

def scaled (N : ℕ) : ℝ := Real.sqrt ((2*(N:ℝ)-1)⁻¹)

theorem scaled_limit : Tendsto scaled atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 2*(N:ℝ)-1) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((b+1)/2))] with N hN
    linarith
  unfold scaled
  simpa only [Real.sqrt_zero] using h.inv_tendsto_atTop.sqrt

theorem large_return (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,
      Return (flow a (scaled N)) (τ a (scaled N)) (δ a (scaled N)) 5 :=
  scaled_limit.eventually (uniform_return ha)

variable {α β : Label → ℝ} {P : Label → Label}

theorem smooth_radial_solution (ha : 0 < a)
    (h : Return (flow a p) (τ a p) (δ a p) d)
    (hα : ∀ t q, α (flow a p t q) = α q) (hsα : SmoothLabel α)
    (hβ : ∀ t q, β (flow a p t q) = β q) (hsβ : SmoothLabel β)
    (hP : ∀ t q, P (flow a p t q) = flow a p t (P q))
    (hsP : ∃ R : Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n R) ∧
      ∀ q : Label, R q.val = (P q).val) :
    ∃ V : FieldOnCylinder, SmoothField V ∧ InteriorSupport V ∧
      ∀ t q, secondD (fun s => kXX (tilted α minus) (fun r => tilted β plus (P r)) s q) t +
        along (flow a p) (along (flow a p) (V t)) q = 0 :=
  ⟨correction (h.leftSolution hα) (h.rightSolution hβ P hP),
    correction_smooth (left_smooth_label ha h hα hsα)
      (right_smooth_label ha h hβ hsβ hP hsP),correction_support _ _,
    kernel_identity _ _ (start a p)⟩

end Twisted.Glide

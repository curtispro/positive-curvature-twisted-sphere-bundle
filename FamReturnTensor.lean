import FamReturnKernel
import FamResonance

/-! Smooth tensor extension of the radial correction in arbitrary valid
    cylinder coordinates, with the exact kernel computation, and the
    concrete smooth zero-tilt solution for each integer N ≥ 3. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Twisted.Return7
open Atlas Kernel9 Filter Topology

variable {b : Cylinder} {f g : Label → ℝ} {h k : Tensor}

/-- The purely tangential lift, possibly with additional mixed gauge terms. -/
structure Tangential (b : Cylinder) (k : Tensor) (f g : Label → ℝ) : Prop where
  xx : ∀ t q, regular t → b.pull k b.X b.X t q = kXX f g t q
  tx : ∀ t q, regular t → b.pull k b.T b.X t q = 0
  tt : ∀ t q, regular t → b.pull k b.T b.T t q = 0

/-- The radial dual pairs to one with T and vanishes on the angular direction. -/
structure Dual (b : Cylinder) (h : Tensor) : Prop where
  tt : ∀ t q, regular t → b.pull h b.T b.T t q = 1
  tx : ∀ t q, regular t → b.pull h b.T b.X t q = 0

def fill (r : OrbitCoordinates b) (h k : Tensor) (A : Solution b.φ f) (B : Solution b.φ g) :=
  k + r.square h OrbitPoint.T (correction A B)

theorem square_pull (r : OrbitCoordinates b) (h : Tensor) (V : FieldOnCylinder)
    (Y Z : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
    b.pull (r.square h OrbitPoint.T V) Y Z t q =
      V t q * b.pull h b.T Y t q * b.pull h b.T Z t q := by
  unfold Cylinder.pull
  rw [r.square_eval,r.recover t q ht]

theorem fill_entries (r : OrbitCoordinates b) (A : Solution b.φ f) (B : Solution b.φ g)
    (hh : Dual b h) (hk : Tangential b k f g) : Entries b (fill r h k A B) A B := by
  have he (Y Z : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
      b.pull (fill r h k A B) Y Z t q =
      b.pull k Y Z t q + correction A B t q * b.pull h b.T Y t q * b.pull h b.T Z t q := by
    rw [← square_pull r h (correction A B) Y Z t q ht]
    exact Kernel9.eval_add _ _ _ _ _ _
  constructor
  · intro t q ht
    rw [he _ _ t q ht, hk.xx t q ht, hh.tx t q ht,mul_zero,add_zero]
  · intro t q ht
    rw [he _ _ t q ht, hk.tx t q ht, hh.tx t q ht,mul_zero,add_zero]
  · intro t q ht
    rw [he _ _ t q ht,hk.tt t q ht,hh.tt t q ht,mul_one,mul_one,zero_add]

theorem fill_variation (r : OrbitCoordinates b) (hc : r.CoreCharts) (hr : r.RegularCharts)
    {A : Solution b.φ f} {B : Solution b.φ g} (ha : SmoothLabel A.u) (hb : SmoothLabel B.u)
    (hh : Variation h) (hk : Variation k) : Variation (fill r h k A B) := by
  have hs := r.square_smooth hc hr hh OrbitPoint.T (.inl rfl)
    (correction_smooth ha hb) (correction_support A B)
  constructor
  · intro c i j n
    exact (hk.smooth c i j n).add (hs c i j n)
  · intro c p i j
    exact congrArg₂ (· + ·) (hk.symmetry c p i j) (r.square_symm _ _ _ c p i j)
  · exact Kernel9.compatible_add hk.transition
      (r.square_compatible hh.transition OrbitPoint.T (fun _ _ => rfl) _)

theorem fill_germ (r : OrbitCoordinates b) (hc : r.CoreCharts) (h k : Tensor)
    (A : Solution b.φ f) (B : Solution b.φ g) (c : Chart) (x : Atlas.X)
    (hx : r.read c x = none) :
    ∀ᶠ y in 𝓝 x, ∀ i j, fill r h k A B c y i j = k c y i j := by
  filter_upwards [r.square_zero hc h OrbitPoint.T (correction_support A B) c x hx] with y hy
  intro i j
  exact (congrArg (k c y i j + ·) (hy i j)).trans (add_zero _)

end Twisted.Return7

namespace Twisted.Glide
open Return7 Kernel9 End8 Filter Topology
variable {a : ℝ}

theorem N_return (ha : 0 < a) {N : ℕ} (hn : 3 ≤ N) :
    Return (flow a (scaled N)) (τ a (scaled N)) (δ a (scaled N)) (2*(N:ℝ)-1) := by
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  simpa only [scaled,size,one_div] using
    (returns ha (d := 2*(N:ℝ)-1) (by linarith))

theorem natural_radial (ha : 0 < a) {N : ℕ} (hn : 3 ≤ N) :
    ∃ V : FieldOnCylinder, SmoothField V ∧ InteriorSupport V ∧
      ∀ t q, secondD (fun s => kXX minus plus s q) t +
        along (flow a (scaled N)) (along (flow a (scaled N)) (V t)) q = 0 := by
  have hs : SmoothLabel (fun _ => 0) := ⟨fun _ => 0,fun _ => contDiff_const,fun _ => rfl⟩
  have hh : (tilted (fun _ => 0)) = id := by
    funext f q
    simp [tilted]
  simpa only [hh,id] using
    (smooth_radial_solution ha (N_return ha hn) (fun _ _ => rfl) hs (fun _ _ => rfl) hs
      (P := id) (fun _ _ => rfl) ⟨id,fun _ => contDiff_id,fun _ => rfl⟩)

end Twisted.Glide

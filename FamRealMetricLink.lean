import FamRealMetricDerivative

/-! The entries of the cylinder metric and their derivatives in one
    fixed chart. The correction term in the lower symbol differentiates
    the moving frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology
open scoped ContDiff

structure Link (A : ℝ → Label ≃ Label) (c : Chart) (g : Atlas.Tensor) (m : Form) : Prop where
  forward : SmoothForward A
  metric : IsMetric g (inverseField g)
  eq : ∀ t, ∀ ht : regular t, ∀ q, Patch A c t q → ∀ i j,
    coordinateForm g c (fixedMap A c (t,q.val))
      (d i (fixedMap A c) (t,q.val)) (d j (fixedMap A c) (t,q.val)) =
        atR ht q (m i j)

variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label}
  {g : Atlas.Tensor} {m : Form}

theorem link (hf : SmoothForward A) (hg : IsMetric g (inverseField g))
    (he : ∀ r, ∀ hr : regular r, ∀ y : Label, ∀ i j,
      eval g (chart (A r y)) (point (Real.tan (r/2)) (A r y))
        (Glide.push A r y (frameVelocity y i)) (Glide.push A r y (frameVelocity y j)) =
        atR hr y (m i j)) : Link A c g m := by
  refine ⟨hf,hg,?_⟩
  intro r hr y hy i j
  obtain ⟨ho,hw⟩ := samePoint_iff_change.mp (represents hr hy)
  rw [coordinateForm_eval,transition hf hr hy,transition hf hr hy,← hw,
    ← hg.transition.on_overlap ho]
  exact he r hr y i j

def lowerField (g : Atlas.Tensor) (c : Chart) (F : Domain → X) (i j k : Idx) (z : Domain) :=
  mixedGamma g c (F z) (d i F z) (d j F z) (d k F z) +
    coordinateForm g c (F z) (d i (d j F) z) (d k F z)

namespace Link
variable (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
local notation "F" => (fixedMap A c)
local notation "z" => (t,q.val)
include L ht hx

theorem entry (i j k : Idx) :
    atR ht q (dir i (m j k)) =
      firstD g c (F z) (d j F z) (d k F z) (d i F z) +
        coordinateForm g c (F z) (d i (d j F) z) (d k F z) +
        coordinateForm g c (F z) (d j F z) (d i (d k F) z) := by
  have hs := smooth L.forward ht hx
  have hd := Dmetric L.metric c i hs (d_smooth hs j) (d_smooth hs k)
  exact (jet L.forward ht hx hd.diff (fun r hr y hy => L.eq r hr y hy j k) i).trans hd.eq

theorem br (i j k : Idx) :
    atR ht q (Geo.Koszul.bracket (m i) j k) =
      coordinateForm g c (F z) (d i F z) (d j (d k F) z) -
      coordinateForm g c (F z) (d i F z) (d k (d j F) z) := by
  rw [bracket_eval,← map_sub,bracket (smooth L.forward ht hx),map_sum]
  simp only [map_smul,smul_eq_mul,L.eq _ ht _ hx,mul_comm]

theorem lower (i j k : Idx) :
    atR ht q (first m i j k) = lowerField g c F i j k z := by
  simp only [first_at,gamma,map_add,map_sub,L.entry ht hx,L.br ht hx,lowerField,mixedGamma,
    form_symm L.metric c (F z)]
  ring

theorem derivative (i j l k : Idx) :
    atR ht q (dir i (first m j l k)) =
      dChrist g c (F z) (d j F z) (d l F z) (d k F z) (d i F z) +
      mixedGamma g c (F z) (d i (d j F) z) (d l F z) (d k F z) +
      mixedGamma g c (F z) (d j F z) (d i (d l F) z) (d k F z) +
      mixedGamma g c (F z) (d j F z) (d l F z) (d i (d k F) z) +
      (firstD g c (F z) (d j (d l F) z) (d k F z) (d i F z) +
        coordinateForm g c (F z) (d i (d j (d l F)) z) (d k F z) +
        coordinateForm g c (F z) (d j (d l F) z) (d i (d k F) z)) := by
  have hs := smooth L.forward ht hx
  have hf := d_smooth hs
  have hd := (Dgamma L.metric c i hs (hf j) (hf l) (hf k)).add
    (Dmetric L.metric c i hs (d_smooth (hf l) j) (hf k))
  exact (jet L.forward ht hx hd.diff (fun _ hr _ hy => (L.lower hr hy j l k).symm) i).trans hd.eq

end Link
end Twisted.PacketChart
end

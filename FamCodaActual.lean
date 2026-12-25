import FamCodaEntries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Twisted.Actual
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension
open scoped ContDiff
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (ho : OrientedAt Y n t q)
open Atlas PacketChart Hopf.AngularCharts
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "A₀" => (six e he hr n (t,q.val) 0)

open Leaf LeafChart

include he hr ht in
theorem tangent_curvature (w : X) :
    let R := R4 g₀ (inverseField g₀) c₀ x₀
    let T := (e.chart n).T t q
    let V := (e.chart n).X t q
    R T V T w = 0 ∧ R T V V w = 0 := by
  let ha := sq_pos_of_pos Y.hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  let p := Glide.amplitude n
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hv := LeafChart.chosen_valid (p:=p) ha hf hi ht q
  have hu := hv.units ha hf hi G (ε n) (r n)
  have hd := hv.dual ha hf hi G (ε n) (r n)
  have H := hv.data ha hf hi
  have hg := e.background_metric n (he n) (hr n)
  have hF := hv.full ha hf hi
  have hp := hu.parallel hg H.smooth hF hd
  obtain ⟨z,hz⟩ := hF w
  have hh := hu.codazzi hg H.smooth hd hp z
  let Cy := Glide.cylinder ha p hf hi
  let f := mapAt (e.A n) (Cy.chart t q) (u^2) p t q
  have h₀ : f 0 = Cy.point t q := by
    have h := (Glide.angular ha p hf hi).fixedMap_rep (q:=q) ht (overlap_refl _ _)
    simpa only [f,mapAt,Function.comp_apply,coord_zero,Cy,chartChange_refl,id_eq] using h.1
  have h₁ : transD f 0 (Atlas.e 0) = Cy.T t q ∧ transD f 0 (Atlas.e 1) = Cy.X t q := by
    simpa only [label_zero,Pi.zero_apply,add_zero,chartChange_refl,fderiv_id,
      ContinuousLinearMap.id_apply] using hv.tangent ha hf hi
  have h₂ : transD f 0 z = w := hz
  unfold f Cy at h₀ h₁ h₂
  dsimp only at hh
  rw [h₀,h₁.1,h₁.2,h₂] at hh
  exact hh

end Twisted.Actual
end

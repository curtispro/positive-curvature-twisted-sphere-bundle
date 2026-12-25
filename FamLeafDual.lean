import FamLeafRank

/-! The actual deformed metric in the flow box. Its two transverse
coefficients on the leaf are constant because the flow is strict contact. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
open scoped ContDiff
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)

variable (G : Gluing a p) (ε b : ℝ)
local notation "mtr" => (Metric10.metric G A ε b)

include ha hf hi in
theorem Valid.coeff_eq {x : X} (hx : Valid A c a p t q x) (u v : X) :
    coeff mtr c F u v x = Metric10.forms G ε b (Z x)
      (fderiv ℝ Z x u) (fderiv ℝ Z x v) := by
  rw [coeff,coordinateForm_eval,Metric10.eval_regular G A ε b c (hx.nonzero ha hf hi),
    hx.recover ha hf hi,hx.velocity ha hf hi,hx.velocity ha hf hi]

include ha hf hi in
theorem Valid.units (h : Valid A c a p t q 0) : Units mtr c F := by
  filter_upwards [h.near ha hf] with x hx
  simp only [hx.coeff_eq ha hf hi G ε b,dt ha,dx ha]
  change Metric10.forms G ε b (t+x 0,(label a p q x).val) _ _ = _ ∧ _
  simp only [coord,Metric10.forms_T,Metric10.forms_X ha,alpha_field ha,and_self]

include ha hf hi in
theorem Valid.dual (h : Valid A c a p t q 0) : Dual mtr c F := by
  intro j hj
  refine ⟨0,alpha a p q.val (vec q j),?_⟩
  have hs : Tendsto (fun x : ℝ × ℝ => sheet x.1 x.2) (𝓝 0) (𝓝 0) := by
    simpa [sheet] using (show Continuous (fun x : ℝ × ℝ => sheet x.1 x.2)
      from by unfold sheet; fun_prop).tendsto 0
  filter_upwards [hs.eventually (h.near ha hf)] with x hx
  obtain ⟨v,he,hα⟩ := transverse ha p t x.1 x.2 q j hj
  rw [hx.coeff_eq ha hf hi G ε b,hx.coeff_eq ha hf hi G ε b,dt ha,dx ha,he]
  simp only [coord,label_sheet,Metric10.forms_T,Metric10.forms_X ha,hα,and_self]

include ha hf hi in
theorem Valid.tangent {x : X} (hx : Valid A c a p t q x) :
    let r := t+x 0
    let Q := label a p q x
    let L := fderiv ℝ (chartChange ((Cyl).chart r Q) c) ((Cyl).point r Q)
    transD F x (e 0) = L ((Cyl).T r Q) ∧ transD F x (e 1) = L ((Cyl).X r Q) := by
  let r := t+x 0
  let Q := label a p q x
  let L := fderiv ℝ (chartChange ((Cyl).chart r Q) c) ((Cyl).point r Q)
  have ho := (samePoint_iff_change.mp (hx.point ha hf hi))
  have hw := (angular ha p hf hi).nonzero (q:=Q) hx.1 (.refl _ _)
  have hv (v : X) : fderiv ℝ (inverseMap A c) (F x) (L v) = Glide.pull A r Q v := by
    rw [← ho.2]
    exact inverseMap_fderiv_change hi hw ho.1 v
  have hinj := (angular ha p hf hi).inverseMap_fderiv_injective hf hi c (hx.nonzero ha hf hi)
  dsimp only
  constructor <;> apply hinj <;> rw [hx.velocity ha hf hi,hv]
  · exact (dt ha p t q x).trans (readT ha p hf hi hx.1 Q).symm
  · exact (dx ha p t q x).trans (readX ha p hf hi hx.1 Q).symm

include ha hf hi in
theorem Valid.data (h : Valid A c a p t q 0) : LeafData Cyl t q c F := by
  refine ⟨contDiffAt_infty.mp (h.smooth ha hf hi) 3,?_⟩
  intro k hk
  have hs : Tendsto (fun x : ℝ × ℝ => sheet x.1 x.2) (𝓝 0) (𝓝 0) := by
    simpa [sheet] using (show Continuous (fun x : ℝ × ℝ => sheet x.1 x.2)
      from by unfold sheet; fun_prop).tendsto 0
  filter_upwards [hs.eventually (h.near ha hf)] with x hx
  have hpair := hx.tangent ha hf hi
  obtain ⟨ho,hc⟩ := samePoint_iff_change.mp (hx.point ha hf hi)
  have hh := hk.transition.on_overlap ho
  rw [hc] at hh
  have hr : sheet x.1 x.2 0 = x.1 := by simp [sheet,e]
  simp only [hr,label_sheet] at hh hpair
  simp only [coeff,coordinateForm_eval,hpair.1,hpair.2,Cylinder.pull]
  exact ⟨(hh _ _).symm,(hh _ _).symm,(hh _ _).symm⟩

end Twisted.LeafChart
end

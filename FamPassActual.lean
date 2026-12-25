import FamPassVariation

/-! Identification of both moving two-jets in the selected affine charts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Geo Geo.Koszul Hopf.AngularCharts Kernel9
open First9 (width)

section Decompose
variable {a p d : ℝ} {A : ℝ → Label ≃ Label}
  (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
  (G : Gluing a p) (h : Return7.Return (flow a p) (τ a p) (δ a p) d)
  {t : ℝ} (ht : regular t) (q : Label)
local notation "Cyl" => Glide.cylinder ha p hf hi
local notation "H" => G.first ha hf hi h + Mix.extra a p A

include ht in
theorem radial_axis (x : Atlas.X) :
    Atlas.eval radialSq ((Cyl).chart t q) ((Cyl).point t q) ((Cyl).T t q) x =
      (Glide.pull A t q x).1 := by
  have h₁ : value (fun _ _ => 1) ((Cyl).chart t q) ((Cyl).point t q) = 1 :=
    value_selected (fun _ _ => 1) ht (A t q)
  rw [radialSq,eval_pair,radial_read ha p hf hi ht,radial_read ha p hf hi ht,
    readT ha p hf hi ht,h₁,one_mul,one_mul]

include ht in
theorem first_decompose (he : Ends A G) (x y : Atlas.X) :
    Atlas.eval (H) ((Cyl).chart t q) ((Cyl).point t q) x y =
      (Atlas.eval (Lift.lift a p (profile .minus) (pole .minus))
            ((Cyl).chart t q) ((Cyl).point t q) x y +
        Atlas.eval (Lift.lift a p (profile .plus) (pole .plus))
            ((Cyl).chart t q) ((Cyl).point t q) x y) +
      (Cyl).pull (H) (Cyl).T (Cyl).T t q * (Glide.pull A t q x).1 * (Glide.pull A t q y).1 +
      Mix.value a p width (t,q.val) (Glide.pull A t q x) (Glide.pull A t q y) := by
  have hh := Mix.augmented ha p hf hi (G.first_entries ha hf hi h he)
  rw [hh.tt t q ht,eval_add,Mix.extra_eval ha p hf hi ht,Gluing.first,Return7.fill,
    eval_add,Lift.tangential,eval_add]
  have hc := Return7.square_pull (coords ha p hf hi) radialSq
    (Return7.correction (G.solL h) (G.solR h)) (fun _ _ => x) (fun _ _ => y) t q ht
  unfold Cylinder.pull at hc
  rw [radial_axis ha hf hi ht q,radial_axis ha hf hi ht q] at hc
  rw [hc]
  rfl

end Decompose

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

def InFrame (c : Cylinder) (X : ℝ → Label → Idx → Atlas.X)
    (H : Atlas.Tensor) (f : Form) := ∀ t, ∀ ht : regular t, ∀ q : Label, ∀ i j,
  Atlas.eval H (c.chart t q) (c.point t q) (X t q i) (X t q j) = atR ht q (f i j)

theorem background_read {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n) (n : ℕ) :
    InFrame (e.chart n) (axisVector e n) (e.background n (ε n) (r n)) (metricField Y he hr n) :=
  fun _ h q i j => metricField_atlas Y he hr e n h q i j _ _
    (axis_read h q e n i) (axis_read h q e n j)

theorem first_read (n : ℕ) :
    InFrame (e.chart n) (axisVector e n) (e.first n) (firstField e n) := by
  intro t ht q i j
  have ha := sq_pos_of_pos Y.hu
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have h := first_decompose ha (e.diffeo n).1 (e.diffeo n).2
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (returns ha (Glide.large n)) ht q he
      (axisVector e n t q i) (axisVector e n t q j)
  rw [axis_read ht q e n i,axis_read ht q e n j] at h
  refine h.trans ?_
  simp only [firstField,map_add,map_mul,scalar_at,read_smoothR,mixForm_eq]
  rw [← pole_read ht q e n .minus i j,← pole_read ht q e n .plus i j,
    ← frameVelocity_frame q i,← frameVelocity_frame q j]
  rfl

end Twisted.Pass
end

import FamReturnEntries

/-! For any smooth physical collar gluing satisfying the end formulas,
    the transported lift has the required entries. Both left and right
    mixed gauge terms may subsequently be added in the linear kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Twisted.Glide.Lift
open End8 Pole Atlas Hopf AngularCharts Kernel9 Filter Topology Return7

variable {a p : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "B" => Glide.cylinder ha p hf hi

theorem eval_selected (b : ℝ → ℝ) (T : Label → Pole.Tensor) {t : ℝ}
    (ht : regular t) (q : Label) (u v : Atlas.X) :
    Atlas.eval (lift a p b T) ((B).chart t q) ((B).point t q) u v =
      b t * T (A t q) axis (angular a p ((B).chart t q) ((B).point t q) u)
        (angular a p ((B).chart t q) ((B).point t q) v) := by
  have hw : Atlas.w ((B).point t q) ≠ 0 := point_nonzero (ρ_pos ht) (A t q)
  have hr := Hopf.recover ht hw (show SamePoint (chart (A t q)) (point (ρ t) (A t q))
    ((B).chart t q) ((B).point t q) from .refl _ _)
  rw [eval_lift,valueAt,dif_pos hw,hr.1,hr.2]

theorem eval_one_end (b : ℝ → ℝ) (T : Label → Pole.Tensor) (f : Label → ℝ)
    (evalT : ∀ q, T q axis axis axis = f q)
    (equivT : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    {t : ℝ} (ht : regular t) (q r : Label) (θ : ℝ)
    (h : b t ≠ 0 → (∀ᶠ s in 𝓝 t, A s q = A t q) ∧
      ∀ s, A t (flow a p s q) = spinI (-θ) (flow a p s r)) :
    (B).pull (lift a p b T) (B).X (B).X t q =
      b t * (Real.cos θ * f r - Real.sin θ * f (spinI (Real.pi/2) r)) ∧
    (B).pull (lift a p b T) (B).T (B).X t q = 0 ∧
    (B).pull (lift a p b T) (B).T (B).T t q = 0 := by
  simp only [Cylinder.pull,eval_selected ha hf hi b T ht]
  by_cases h0 : b t = 0
  · simp [h0]
  obtain ⟨h1,h2⟩ := h h0
  have h3 := h2 0
  rw [start,start] at h3
  rw [angular_X ha hf hi ht h2,angular_T ha hf hi ht q h1,h3,turn_observe evalT equivT]
  simp

end Twisted.Glide.Lift

namespace Twisted.Glide
open End8 Atlas Hopf.AngularCharts Kernel9 Filter Topology Return7
variable {a p : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A) (G : Gluing a p)

/-- On each end the angular coordinates must be the physical label.
    Both equations are required only in the support of the respective lift. -/
structure Ends (A : ℝ → Label ≃ Label) (G : Gluing a p) : Prop where
  left : ∀ t, regular t → t < 1/2 → ∀ q, A t q = spinI (-G.l q.val) q
  right : ∀ t, regular t → Real.pi-1/2 < t → ∀ q,
    A t q = spinI (-G.r (G.Q q).val) (G.Q q)

local notation "B" => Glide.cylinder ha p hf hi

theorem tangent_data (he : Ends A G) :
    Return7.Tangential (B) (Lift.tangential a p)
      (tilted (fun q => G.l q.val) minus)
      (fun q => tilted (fun y => G.r y.val) plus (G.Q q)) := by
  have hl (t : ℝ) (q : Label) (ht : regular t) :=
    Lift.eval_one_end ha hf hi bMinus tensorMinus minus tensorMinus_value
      tensorMinus_equivariant ht q q (G.l q.val) (by
        intro hn
        have ht' : t < 1/2 := lt_of_not_ge (fun h => hn (bMinus_zero h))
        constructor
        · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Iio_mem_nhds ht'] with s hs hr
          rw [he.left s hs hr,he.left t ht ht']
        · intro s
          rw [he.left t ht ht',G.leftInv])
  have hr (t : ℝ) (q : Label) (ht : regular t) :=
    Lift.eval_one_end ha hf hi bPlus tensorPlus plus tensorPlus_value
      tensorPlus_equivariant ht q (G.Q q) (G.r (G.Q q).val) (by
        intro hn
        have ht' : Real.pi-1/2 < t := lt_of_not_ge (fun h => hn (bPlus_zero h))
        constructor
        · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioi_mem_nhds ht'] with s hs hh
          rw [he.right s hs hh,he.right t ht ht']
        · intro s
          rw [he.right t ht ht',G.commutes,G.rightInv])
  have hadd (Y Z : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) :
      (B).pull (Lift.tangential a p) Y Z t q =
        (B).pull (Lift.lift a p bMinus tensorMinus) Y Z t q +
        (B).pull (Lift.lift a p bPlus tensorPlus) Y Z t q := Kernel9.eval_add _ _ _ _ _ _
  constructor
  · intro t q ht
    rw [hadd,(hl t q ht).1,(hr t q ht).1]
    rfl
  · intro t q ht
    rw [hadd,(hl t q ht).2.1,(hr t q ht).2.1,add_zero]
  · intro t q ht
    rw [hadd,(hl t q ht).2.2,(hr t q ht).2.2,add_zero]

end Twisted.Glide

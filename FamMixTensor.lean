import FamMixCalculus
import FamMixRegular
import FamMixValue

/-! The mixed correction on the physical atlas. The four interior
coefficients are fixed before changing any of the angular maps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Glide.Mix
open Atlas Hopf.AngularCharts Kernel9 Filter Topology
variable {a : ℝ} (ha : 0 < a) (p : ℝ) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A)

include ha in
theorem smooth_value (δ : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun z : Args => value a p δ z.1 z.2.1 z.2.2) valid := by
  have ht := T_smooth ha p n
  have hk := K_smooth ha p n
  have hu := I_smooth ha p n
  have hv := J_smooth ha p n
  have h₁ := (coefficient First9.ti_regular n).mul (symPair n ht hu)
  have h₂ := (coefficient First9.tj_regular n).mul (symPair n ht hv)
  have h₃ := (coefficient (ki_regular δ) n).mul (symPair n hk hu)
  have h₄ := (coefficient (kj_regular δ) n).mul (symPair n hk hv)
  simp only [value_apply]
  exact ((h₁.add h₂).add h₃).add h₄

theorem supported (a p : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t (q : Label), regular t →
      t < δ ∨ Real.pi - δ < t → value a p First9.width (t,q.val) = 0 :=
  value_germs a p First9.width_spec.1 First9.width_spec.2.1

def extra (a p : ℝ) (A : ℝ → Label ≃ Label) :=
  pullback A (value a p First9.width)

include ha hi in
theorem extra_variation : Variation (extra a p A) :=
  ⟨pullback_smooth hi (smooth_value ha p _) (supported a p),
   pullback_symmetric A (fun _ _ _ => value_symm a p _ _),
   pullback_compatible hi _⟩

local notation "B" => Glide.cylinder ha p hf hi

theorem extra_eval {t : ℝ} (ht : regular t) (q : Label) (u v : Atlas.X) :
    Atlas.eval (extra a p A) ((B).chart t q) ((B).point t q) u v =
      value a p First9.width (t,q.val) (Glide.pull A t q u) (Glide.pull A t q v) := by
  have hc := angular ha p hf hi
  have hw : Atlas.w ((B).point t q) ≠ 0 := hc.nonzero (q:=q) ht (.refl _ _)
  rw [extra,eval_pullback _ _ _ hw, hc.inverseMap_recover (q:=q) ht (.refl _ _)]
  rfl

theorem augmented {k : Tensor} {f g : Label → ℝ}
    {U : Return7.Solution (B).φ f} {V : Return7.Solution (B).φ g}
    (hk : Return7.Entries (B) k U V) :
    Return7.Entries (B) (k + extra a p A) U V := by
  constructor
  · intro t q ht
    rw [← hk.xx t q ht]
    unfold Cylinder.pull
    rw [eval_add,extra_eval ha p hf hi ht q,readX ha p hf hi ht q,
      value_XX,add_zero]
  · intro t q ht
    rw [← hk.tx t q ht]
    unfold Cylinder.pull
    rw [eval_add,extra_eval ha p hf hi ht q,readT ha p hf hi ht q,
      readX ha p hf hi ht q,value_TX,add_zero]
  · intro t q ht
    rw [← hk.tt t q ht]
    unfold Cylinder.pull
    rw [eval_add,extra_eval ha p hf hi ht q,readT ha p hf hi ht q,value_TT,add_zero]

end Twisted.Glide.Mix
end

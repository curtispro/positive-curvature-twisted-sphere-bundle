import FamReturnSequence

/-! Assembly of the Section 9 radial correction. Inputs describe only the
    uncorrected tangential lift, the collar maps, and the cylinder charts.
    The correction, its smooth extension, its fixed germ, and the linear
    kernel equation are conclusions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Twisted.Glide
open Return7 End8 Kernel9 Filter Topology
open scoped ContDiff

variable {a : ℝ} {N : ℕ} {b : Cylinder} {l r : Label → ℝ}
  {Q : Label → Label} {g k : Atlas.Tensor}

theorem assemble_kernel (ha : 0 < a) (hn : 3 ≤ N)
    (hf : b.φ = flow a (scaled N))
    (o : OrbitCoordinates b) (hc : o.CoreCharts) (ho : o.RegularCharts)
    (hg : Atlas.Variation g) (hd : Dual b g)
    (hk : Atlas.Variation k)
    (ht : Tangential b k (tilted l minus) (fun q => tilted r plus (Q q)))
    (hl : ∀ t q, l (b.φ t q) = l q) (hsl : SmoothLabel l)
    (hr : ∀ t q, r (b.φ t q) = r q) (hsr : SmoothLabel r)
    (hQ : ∀ t q, Q (b.φ t q) = b.φ t (Q q))
    (hsQ : ∃ R : Atlas.X → Atlas.X, (∀ n : ℕ, ContDiff ℝ n R) ∧
      ∀ q : Label, R q.val = (Q q).val) :
    ∃ h₁ : Atlas.Tensor, Atlas.Variation h₁ ∧
      (∀ t q, regular t → b.lin h₁ t q = 0) ∧
      (∀ c x, o.read c x = none → ∀ᶠ y in 𝓝 x, ∀ i j, h₁ c y i j = k c y i j) ∧
      (∀ t q, regular t → b.pull h₁ b.X b.X t q = b.pull k b.X b.X t q) ∧
      (∀ t q, regular t → b.pull h₁ b.T b.X t q = 0) := by
  have hs : ∃ (A : Solution b.φ (tilted l minus))
      (B : Solution b.φ (fun q => tilted r plus (Q q))), SmoothLabel A.u ∧ SmoothLabel B.u := by
    rw [hf] at hl hr hQ ⊢
    let h := N_return ha hn
    exact ⟨h.leftSolution hl,h.rightSolution hr Q hQ,
      left_smooth_label ha h hl hsl,right_smooth_label ha h hr hsr hQ hsQ⟩
  obtain ⟨A,B,hA,hB⟩ := hs
  have he := fill_entries o A B hd ht
  exact ⟨fill o g k A B,fill_variation o hc ho hA hB hg hk,he.kernel,
    fill_germ o hc g k A B,fun t q h => (he.xx t q h).trans (ht.xx t q h).symm,he.tx⟩

/-- In the absence of a final angle or pullback the radial field itself
    is completely explicit, and the result holds separately at every N ≥ 3. -/
theorem explicit_radial (ha : 0 < a) (hn : 3 ≤ N) :
    let V := fun t (q : Label) =>
      spatialRadial ha (scaled N) (fun _ => 0) (fun _ => 0) id (t,q.val)
    SmoothField V ∧ InteriorSupport V ∧
      ∀ t q, secondD (fun s => kXX minus plus s q) t +
        along (flow a (scaled N)) (along (flow a (scaled N)) (V t)) q = 0 := by
  let V := spatialRadial ha (scaled N) (fun _ => 0) (fun _ => 0) id
  have hs (j : ℕ) : ContDiff ℝ j V := by
    have h2 : ContDiff ℝ j (radialFamily ha (fun _ => 0) (fun _ => 0) Prod.snd) :=
      radial_smooth ha contDiff_const contDiff_const contDiff_snd
    exact h2.comp (f := fun z : E => (scaled N,z)) (contDiff_const.prodMk contDiff_id)
  refine ⟨⟨V,hs,fun _ _ => rfl⟩,⟨1/4,by norm_num,?_⟩,?_⟩
  · intro t q ht
    apply radial_support
    rcases ht with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro t q
    have hh : (tilted (fun _ => 0)) = id := by funext f u; simp [tilted]
    simpa only [hh,id,spatialRadial] using
      (radial_kernel (l := fun _ => 0) (r := fun _ => 0) (Q := id)
        (α := fun _ => 0) (β := fun _ => 0) (P := Prod.snd) ha hn
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) t q)

end Twisted.Glide

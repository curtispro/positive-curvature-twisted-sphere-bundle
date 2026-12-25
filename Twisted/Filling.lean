import Twisted.Bumps
import Twisted.UniformBand

/-!
# A positive filling with both prescribed moments

The functions and constants here do not depend on the plane or on the
perturbation parameter. The only smoothness required of the two averages
is the existence of smooth extensions in the ambient label coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted
namespace Fill

def solve (η x y : ℝ) : ℝ := ((1-η)*x-η*y)/(1-2*η)

theorem solve_eq {η : ℝ} (hη : η < 1/2) (x y : ℝ) :
    solve η x y * (1-η) + solve η y x * η = x := by
  have hd : 1-2*η ≠ 0 := by linarith only [hη]
  unfold solve
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
  ring

theorem solve_pos {η x y m M : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    (h : η * (m+M) < m) (hx : m ≤ x) (hy : y ≤ M) : 0 < solve η x y := by
  refine div_pos ?_ (by linarith only [hη'])
  have hl := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-η by linarith only [hη'])
  have hr := mul_le_mul_of_nonneg_left hy hη.le
  linarith only [hl, hr, h]

theorem choose_eta {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ η * (m+M) < m := by
  have hs := add_pos hm hM
  refine ⟨(m/2)/(m+M), div_pos (half_pos hm) hs, ?_, ?_⟩
  · exact (div_lt_iff₀ hs).mpr (by linarith only [hM])
  · rw [div_mul_cancel₀ _ hs.ne']
    exact half_lt_self hm

/-- The interpolation operator on pairs of real moments. -/
def mix {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (x y t : ℝ) := solve η x y * p.f t + solve η y x * q.f t

theorem mix_mass {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (hη : η < 1/2) (x y : ℝ) (i : Side) :
    radialMass i (mix p q x y) = (match i with | .minus => x | .plus => y) := by
  unfold mix
  rw [mass_linear i (p.smooth 0).continuous (q.smooth 0).continuous]
  cases i with
  | minus =>
    rw [p.left, q.left, sub_sub_cancel]
    exact solve_eq hη x y
  | plus =>
    rw [p.right, q.right, add_comm]
    exact solve_eq hη y x

theorem mix_cont {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (x y : ℝ) : Continuous (mix p q x y) :=
  (continuous_const.mul (p.smooth 0).continuous).add
    (continuous_const.mul (q.smooth 0).continuous)

theorem mix_smooth {η : ℝ} (p : InteriorBump η) (q : InteriorBump (1-η))
    (x y : ℝ) (n : ℕ) : ContDiff ℝ n (mix p q x y) :=
  (contDiff_const.mul (p.smooth n)).add (contDiff_const.mul (q.smooth n))

theorem dual_exists :
    ∃ β : Side → ℝ → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (β i)) ∧
      (∀ i j, radialMass i (β j) = if i = j then (1 : ℝ) else 0) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ t, t < a ∨ Real.pi-a < t → ∀ i, β i t = 0) := by
  let p := bumpAt (1/4) (by norm_num) (by norm_num)
  let q := bumpAt (1-1/4) (by norm_num) (by norm_num)
  let β : Side → ℝ → ℝ
    | .minus => mix p q 1 0
    | .plus => mix p q 0 1
  refine ⟨β, ?_, ?_, ?_⟩
  · intro i n
    cases i with
    | minus => exact mix_smooth p q 1 0 n
    | plus => exact mix_smooth p q 0 1 n
  · intro i j
    cases i <;> cases j <;> simp [β, mix_mass p q (by norm_num : (1:ℝ)/4 < 1/2)]
  · obtain ⟨u, hu, hp⟩ := p.vanish
    obtain ⟨v, hv, hq⟩ := q.vanish
    refine ⟨min u v, lt_min hu hv, ?_⟩
    intro t ht i
    have hvn : (t < u ∨ Real.pi-u < t) ∧ (t < v ∨ Real.pi-v < t) := by
      rcases ht with h | h
      · exact ⟨Or.inl (h.trans_le (min_le_left _ _)), Or.inl (h.trans_le (min_le_right _ _))⟩
      · exact ⟨Or.inr ((sub_le_sub_left (min_le_left u v) Real.pi).trans_lt h),
          Or.inr ((sub_le_sub_left (min_le_right u v) Real.pi).trans_lt h)⟩
    cases i <;> simp [β, mix, hp t hvn.1, hq t hvn.2]

/-- The choice is fixed independently of the geometric data. -/
def beta : Side → ℝ → ℝ := Classical.choose dual_exists

theorem beta_smooth (i : Side) (n : ℕ) : ContDiff ℝ n (beta i) :=
  (Classical.choose_spec dual_exists).1 i n

theorem beta_dual (i j : Side) : radialMass i (beta j) =
    if i = j then (1:ℝ) else 0 := (Classical.choose_spec dual_exists).2.1 i j

theorem beta_support : ∃ a : ℝ, 0 < a ∧
    ∀ t, t < a ∨ Real.pi-a < t → ∀ i, beta i t = 0 :=
  (Classical.choose_spec dual_exists).2.2

end Fill

def RegularAverages (d : Data) (T : ℝ) : Prop :=
  ∃ A : Side → Atlas.X → ℝ, (∀ i (n : ℕ), ContDiff ℝ n (A i)) ∧
    ∀ i (q : Label), A i q.val = d.avg T i q

theorem RegularAverages.upper {d : Data} {T : ℝ} (h : RegularAverages d T) :
    ∃ M : ℝ, 0 < M ∧ ∀ i q, d.avg T i q ≤ M := by
  letI : CompactSpace Label := compact_labels
  obtain ⟨A, hA, hr⟩ := h
  have hu (i : Side) : ∃ m : ℝ, ∀ q : Label, d.avg T i q ≤ m := by
    have hc : Continuous (fun q : Label => A i q.val) :=
      (hA i 0).continuous.comp continuous_subtype_val
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hc.continuousOn
    refine ⟨C, ?_⟩
    intro q
    exact hC ⟨q, Set.mem_univ q, hr i q⟩
  obtain ⟨a, ha⟩ := hu .minus
  obtain ⟨b, hb⟩ := hu .plus
  refine ⟨max 1 (max a b), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro i q
  cases i with
  | minus => exact ((ha q).trans (le_max_left _ _)).trans (le_max_right _ _)
  | plus => exact ((hb q).trans (le_max_right _ _)).trans (le_max_right _ _)

structure CutoffData (d : Data) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n d.cut
  nonneg : ∀ t, regular t → 0 ≤ d.cut t
  vanish : ∃ a : ℝ, 0 < a ∧ ∀ t, t < a ∨ Real.pi-a < t → d.cut t = 0

namespace Fill
theorem small_scale (c : Side → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, |s * c i| < a / 2 := by
  let M := |c .minus| + |c .plus| + 1
  have hp : 0 < M := by unfold M; positivity
  let s := (a/2) / M
  have hs : 0 < s := div_pos (half_pos ha) hp
  refine ⟨s, hs, ?_⟩
  intro i
  have hc : |c i| < M := by
    cases i <;> unfold M <;> linarith only [abs_nonneg (c .minus), abs_nonneg (c .plus)]
  rw [abs_mul, abs_of_pos hs]
  exact (mul_lt_mul_of_pos_left hc hs).trans_eq (div_mul_cancel₀ _ hp.ne')

theorem widen {t a b : ℝ} (h : t < a ∨ Real.pi - a < t) (hab : a ≤ b) :
    t < b ∨ Real.pi - b < t :=
  h.imp (fun e => e.trans_le hab) (fun e => (sub_le_sub_left hab Real.pi).trans_lt e)

theorem solve_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η : ℝ) {x y : X → ℝ} {n : ℕ} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun z => solve η (x z) (y z)) :=
  ((contDiff_const.mul hx).sub (contDiff_const.mul hy)).div_const _


theorem exists_filling {d : Data} {T : ℝ}
    (hcut : CutoffData d) (hdual : DualBumps d) (hav : RegularAverages d T)
    (hpos : ∃ a : ℝ, 0 < a ∧ ∀ i q, a ≤ d.avg T i q) :
    Nonempty (Filling d T) := by
  obtain ⟨a, ha, hlo⟩ := hpos
  obtain ⟨M, hM, hhi⟩ := hav.upper
  obtain ⟨A, hA, hAe⟩ := hav
  let c := fun i => radialMass i d.cut
  obtain ⟨s, hs, hc⟩ := small_scale c ha
  let R : Side → Atlas.X → ℝ := fun i z => A i z - s * c i
  have hR (i : Side) (n : ℕ) : ContDiff ℝ n (R i) := (hA i n).sub contDiff_const
  have hr (i : Side) (q : Label) :
      a/2 ≤ R i q.val ∧ R i q.val ≤ M + a/2 := by
    dsimp only [R]
    rw [hAe]
    obtain ⟨hm,hp⟩ := abs_lt.mp (hc i)
    constructor <;> linarith only [hlo i q, hhi i q, hm, hp]
  obtain ⟨η, hη, hη', hsmall⟩ := choose_eta (half_pos ha) (add_pos hM (half_pos ha))
  let p := bumpAt η hη (by linarith only [hη'])
  let w := bumpAt (1-η) (by linarith only [hη']) (by linarith only [hη])
  let F : ℝ × Atlas.X → ℝ := fun z =>
    s * d.cut z.1 + mix p w (R .minus z.2) (R .plus z.2) z.1
  let B : FieldOnCylinder := fun t q => F (t, q.val)
  have hb (t : ℝ) (q : Label) : s * d.cut t ≤ B t q := by
    have hx := hr .minus q
    have hy := hr .plus q
    have h₁ := solve_pos hη hη' hsmall hx.1 hy.2
    have h₂ := solve_pos hη hη' hsmall hy.1 hx.2
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg h₁.le (p.nonneg t))
      (mul_nonneg h₂.le (w.nonneg t)))
  refine ⟨⟨B, s/2, half_pos hs, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t q ht
    exact (mul_nonneg hs.le (hcut.nonneg t ht)).trans (hb t q)
  · intro t q _ ht
    have he := mul_le_mul_of_nonneg_left ht hs.le
    linarith only [he, hb t q]
  · intro i q
    rw [corrected_moments hdual]
    let x := R .minus q.val
    let y := R .plus q.val
    have he := mass_linear i (hcut.smooth 0).continuous (mix_cont p w x y) s 1
    simp only [one_mul, mix_mass p w hη'] at he
    change radialMass i (fun t => s * d.cut t + mix p w x y t) = _
    rw [he]
    cases i <;> simp only [x, y, R, hAe, c] <;> ring
  · obtain ⟨u, hu, hu'⟩ := hcut.vanish
    obtain ⟨v, hv, hv'⟩ := p.vanish
    obtain ⟨r, hr', hr''⟩ := w.vanish
    refine ⟨min u (min v r), lt_min hu (lt_min hv hr'), ?_⟩
    intro t q ht
    have hv₁ := widen ht (min_le_right _ _)
    have h₀ := hu' t (widen ht (min_le_left _ _))
    have h₁ := hv' t (widen hv₁ (min_le_left _ _))
    have h₂ := hr'' t (widen hv₁ (min_le_right _ _))
    simp only [B, F, mix, h₀, h₁, h₂, mul_zero, add_zero]
  · refine ⟨F, ?_, fun _ _ => rfl⟩
    intro n
    have hx : ContDiff ℝ n (fun z : ℝ × Atlas.X => R .minus z.2) :=
      (hR .minus n).comp contDiff_snd
    have hy : ContDiff ℝ n (fun z : ℝ × Atlas.X => R .plus z.2) :=
      (hR .plus n).comp contDiff_snd
    exact (contDiff_const.mul ((hcut.smooth n).comp contDiff_fst)).add
      (((solve_smooth η hx hy).mul ((p.smooth n).comp contDiff_fst)).add
       ((solve_smooth η hy hx).mul ((w.smooth n).comp contDiff_fst)))

end Fill
end Twisted
end

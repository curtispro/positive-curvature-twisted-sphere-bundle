import Twisted.CurvatureJet
import Twisted.CoreJet

/-!
# Curvature gain from the normal two-jet

At a core the two families agree in value and first derivatives. Thus
all of the curvature change comes from the second derivatives of the
metric. We contract the change with an arbitrary real frame before
specializing to an orthonormal mixed pair.
-/

noncomputable section
set_option autoImplicit false
namespace Twisted.Atlas

variable {g h k₀ k : Tensor} {B : ℝ} {c : Chart} {p : X} {f : Frame}

theorem CoreJet.value_family (J : CoreJet g k₀ k c p B) (h : Tensor) (s : ℝ) :
    family g h k s c p = family g h k₀ s c p := by
  funext i j
  simp only [family, J.value]

theorem CoreJet.gram_family (J : CoreJet g k₀ k f.chart f.point B) (h : Tensor) (s : ℝ) :
    gram (family g h k s) f = gram (family g h k₀ s) f := by
  simp only [gram, eval, J.value_family h s]

theorem CoreJet.inverse_family (J : CoreJet g k₀ k c p B) (h : Tensor) (s : ℝ) :
    inverseField (family g h k s) c p = inverseField (family g h k₀ s) c p := by
  funext i j
  simp only [inverseField, matrixAt, J.value_family h s]

theorem CoreJet.contract_family (J : CoreJet g k₀ k c p B) (hg : Variation g)
    (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k) (s : ℝ) (i j a b : I4) :
    contract (family g h k s) (inverseField (family g h k s)) c p i j a b =
      contract (family g h k₀ s) (inverseField (family g h k₀ s)) c p i j a b := by
  simp only [contract, J.inverse_family h s, christoffel, dg_family hg hh hk,
    dg_family hg hh hk₀, J.first]

theorem CoreJet.curvature_family_sub (J : CoreJet g k₀ k c p B) (hg : Variation g)
    (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k) (s : ℝ) (i j a b : I4) :
    curvature (family g h k s) (inverseField (family g h k s)) c p i j a b -
    curvature (family g h k₀ s) (inverseField (family g h k₀ s)) c p i j a b =
      s ^ 2 * B * (normalForm c p (e i) (e a) * g c p j b +
        g c p i a * normalForm c p (e j) (e b) -
        normalForm c p (e i) (e b) * g c p j a -
        g c p i b * normalForm c p (e j) (e a)) := by
  simp only [curvature, J.contract_family hg hh hk₀ hk s, ddg_family hg hh hk,
    ddg_family hg hh hk₀, J.second]
  ring

theorem normalForm_sum (c : Chart) (p u v : X) :
    (∑ i : I4, ∑ j : I4, normalForm c p (e i) (e j) * u i * v j) =
      normalForm c p u v := by
  simp [normalForm, e, mul_add, add_mul, mul_ite, ite_mul, Finset.sum_add_distrib]
  ring

private theorem sum_change (N G : I4 → I4 → ℝ) (u v : X) (a : ℝ) :
    (∑ i : I4, ∑ j : I4, ∑ r : I4, ∑ t : I4,
      a * (N i r * G j t + G i r * N j t - N i t * G j r - G i t * N j r) *
        u i * v j * u r * v t) =
    a * ((∑ i, ∑ r, N i r * u i * u r) * (∑ j, ∑ t, G j t * v j * v t) +
      (∑ i, ∑ r, G i r * u i * u r) * (∑ j, ∑ t, N j t * v j * v t) -
      (∑ i, ∑ t, N i t * u i * v t) * (∑ j, ∑ r, G j r * v j * u r) -
      (∑ i, ∑ t, G i t * u i * v t) * (∑ j, ∑ r, N j r * v j * u r)) := by
  calc
    _ = ∑ i : I4, ∑ j : I4, ∑ r : I4, ∑ t : I4, a *
        ((N i r * u i * u r) * (G j t * v j * v t) +
        (G i r * u i * u r) * (N j t * v j * v t) -
        (N i t * u i * v t) * (G j r * v j * u r) -
        (G i t * u i * v t) * (N j r * v j * u r)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The change in the sectional numerator for any frame, without
normalization or any assumption on the position of the plane. -/
theorem CoreJet.numerator_family_sub (J : CoreJet g k₀ k f.chart f.point B)
    (hg : Variation g) (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k) (s : ℝ) :
    numerator (family g h k s) (inverseField (family g h k s)) f -
    numerator (family g h k₀ s) (inverseField (family g h k₀ s)) f =
      s ^ 2 * B * (normalForm f.chart f.point f.u f.u * eval g f.chart f.point f.v f.v +
        eval g f.chart f.point f.u f.u * normalForm f.chart f.point f.v f.v -
        normalForm f.chart f.point f.u f.v * eval g f.chart f.point f.v f.u -
        eval g f.chart f.point f.u f.v * normalForm f.chart f.point f.v f.u) := by
  unfold numerator
  simp only [← Finset.sum_sub_distrib, ← sub_mul, J.curvature_family_sub hg hh hk₀ hk s]
  simpa only [normalForm_sum, eval] using
    sum_change (fun i j => normalForm f.chart f.point (e i) (e j))
      (g f.chart f.point) f.u f.v (s^2 * B)

/-- The exact sectional-curvature gain on a mixed plane. Only the
tangential vector's metric length needs to be specified here. -/
theorem CoreJet.sec_family_sub (J : CoreJet g k₀ k f.chart f.point B)
    (hg : Variation g) (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k)
    (hu : normalForm f.chart f.point f.u f.u = 1)
    (hv : normalForm f.chart f.point f.v f.v = 0)
    (huv : normalForm f.chart f.point f.u f.v = 0)
    (hv₁ : eval g f.chart f.point f.v f.v = 1) (s : ℝ) :
    sec (family g h k s) (inverseField (family g h k s)) f -
    sec (family g h k₀ s) (inverseField (family g h k₀ s)) f =
      s ^ 2 * B / gram (family g h k₀ s) f := by
  have hvu : normalForm f.chart f.point f.v f.u = 0 := by
    rw [← huv]
    unfold normalForm
    ring
  unfold sec
  rw [J.gram_family h s, ← sub_div, J.numerator_family_sub hg hh hk₀ hk s]
  simp [hu, hv, huv, hvu, hv₁]


open Filter Topology

/-- For a normalized mixed pair, the coefficient of s² increases by B.
The linear term is unchanged. Neither assertion requires a flat initial
plane or vanishing first variation. -/
theorem CoreJet.sec_family_jet_of_change {b : Tensor}
    (hg : IsMetric g b) (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k)
    (hchange : ∀ s, sec (family g h k s) (inverseField (family g h k s)) f -
        sec (family g h k₀ s) (inverseField (family g h k₀ s)) f =
        s ^ 2 * B / gram (family g h k₀ s) f)
    (hA : gram g f = 1) :
    deriv (sectionalFamily g h k f) 0 = deriv (sectionalFamily g h k₀ f) 0 ∧
    deriv (deriv (sectionalFamily g h k f)) 0 =
      deriv (deriv (sectionalFamily g h k₀ f)) 0 + 2 * B := by
  let F := sectionalFamily g h k f
  let G := sectionalFamily g h k₀ f
  let D := fun s => gram (family g h k₀ s) f
  have hD : ContDiffAt ℝ 2 D 0 := by
    simp only [D, gram, eval_family]
    fun_prop
  have h₀ : D 0 = 1 := by simp [D, family_at_zero, hA]
  have hq := quadratic_quotient_jet (B := fun _ => B) 0 _ contDiffAt_const hD h₀
    (hD.differentiableAt (by norm_num)).hasDerivAt
  have he : (fun s => s * (0 + s * B) / D s) = (fun s => F s - G s) := by
    funext s
    unfold F G sectionalFamily
    rw [hchange s]
    simp only [D, zero_add, sq, mul_assoc]
  dsimp only at hq
  rw [he] at hq
  have hF : ContDiffAt ℝ 2 F 0 := sectionalFamily_contDiffAt hg hh hk f 2
  have hG : ContDiffAt ℝ 2 G 0 := sectionalFamily_contDiffAt hg hh hk₀ f 2
  have hsub : deriv (fun s => F s - G s) =ᶠ[𝓝 0] fun s => deriv F s - deriv G s := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with s hf hg'
    exact ((hf.differentiableAt (by norm_num)).hasDerivAt.fun_sub
      (hg'.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hf : ContDiffAt ℝ 1 (deriv F) 0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hg' : ContDiffAt ℝ 1 (deriv G) 0 :=
    (hG.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have h₁ := hq.1.deriv
  have h₂ := hq.2.deriv
  rw [hsub.eq_of_nhds] at h₁
  rw [hsub.deriv_eq, ((hf.differentiableAt le_rfl).hasDerivAt.fun_sub
    (hg'.differentiableAt le_rfl).hasDerivAt).deriv, zero_mul, sub_zero] at h₂
  exact ⟨sub_eq_zero.mp h₁, (sub_eq_iff_eq_add.mp h₂).trans (add_comm _ _)⟩

theorem CoreJet.sec_family_jet {b : Tensor} (J : CoreJet g k₀ k f.chart f.point B)
    (hg : IsMetric g b) (hh : Variation h) (hk₀ : Variation k₀) (hk : Variation k)
    (hu : normalForm f.chart f.point f.u f.u = 1)
    (hv : normalForm f.chart f.point f.v f.v = 0)
    (huv : normalForm f.chart f.point f.u f.v = 0)
    (hv₁ : eval g f.chart f.point f.v f.v = 1)
    (hA : gram g f = 1) :
    deriv (sectionalFamily g h k f) 0 = deriv (sectionalFamily g h k₀ f) 0 ∧
    deriv (deriv (sectionalFamily g h k f)) 0 =
      deriv (deriv (sectionalFamily g h k₀ f)) 0 + 2 * B := by
  exact CoreJet.sec_family_jet_of_change (f := f) hg hh hk₀ hk
    (J.sec_family_sub hg.variation hh hk₀ hk hu hv huv hv₁) hA

end Twisted.Atlas
end

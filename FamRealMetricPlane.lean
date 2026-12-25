import FamRealMetricGram

/-! Reduction of the deformed cylinder metric by the radial and Reeb axes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open scoped ContDiff

variable {a p t : ℝ} (G : Gluing a p) (ε b : ℝ)

private def sq (f : Line) : Form where
  toFun v := f v • f
  map_add' u v := by rw [map_add,add_smul]
  map_smul' c u := by simp [mul_smul]

def plane (z : Params) : Plane where
  B := forms G ε b z - sq (Mix.T a p z) - sq (Mix.K a p z)
  D := -((1-ramp z.1) • gamma a p G.l z.2 + ramp z.1 • tran G z.2)
  E := (1-ramp z.1) • Mix.J a p z - ramp z.1 • vertical G z.2
  I := (0, generatorI z.2)
  J := (0, Gauge9.generatorJ z.2)

def orient (G : Gluing a p) (z : Params) := (plane G 0 0 z).det

theorem plane_B (z u v : Params) :
    (plane G ε b z).B u v = forms G ε b z u v -
      u.1 * v.1 - alpha a p z.2 u.2 * alpha a p z.2 v.2 := rfl

theorem plane_D (z u : Params) :
    (plane G ε b z).D u =
      -((1-ramp z.1) * gamma a p G.l z.2 u + ramp z.1 * tran G z.2 u) := rfl

theorem plane_E (z u : Params) :
    (plane G ε b z).E u =
      (1-ramp z.1) * Mix.J a p z u - ramp z.1 * vertical G z.2 u := rfl

theorem energy_B (z u v : Params) :
    (plane G ε b z).B u v =
    (1-ramp z.1) * (coeff ε b z.1 * (Mix.J a p z u * Mix.J a p z v) +
      fSquared z.1 * (gamma a p G.l z.2 u * gamma a p G.l z.2 v)) +
    ramp z.1 * (coeff ε b (Real.pi-z.1) * (tran G z.2 u * tran G z.2 v) +
      fSquared (Real.pi-z.1) * (vertical G z.2 u * vertical G z.2 v)) := by
  rw [plane_B,forms_apply]
  have he (x y z t : ℝ) : x+y+z+t-x-y = z+t := by ring
  exact he _ _ _ _

private theorem zeros {a b μ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 ≤ μ)
    (h : μ * (a * (x*x) + b * (y*y)) ≤ 0) : μ*x = 0 ∧ μ*y = 0 := by
  rcases hμ.eq_or_lt with h' | h'
  · simp [← h']
  have hz := nonpos_of_mul_nonpos_right h h'
  have hx : x = 0 := by
    by_contra hh
    nlinarith only [hz,mul_pos ha (mul_self_pos.mpr hh),mul_nonneg hb.le (mul_self_nonneg y)]
  have hy : y = 0 := by
    by_contra hh
    nlinarith only [hz,mul_pos hb (mul_self_pos.mpr hh),mul_nonneg ha.le (mul_self_nonneg x)]
  simp [hx,hy]

theorem fs_pos (ht : regular t) : 0 < fSquared t := by
  rw [RoundAtlas.fSquared_eq ht]
  exact Gauge9.f₁sq_pos ht

theorem det_eq (z : Params) : (plane G ε b z).det = orient G z := by
  simp only [orient,Plane.det,plane_D,plane_E]
  rfl

theorem plane_good {z : Params} (ht : regular z.1) (ho : 0 < orient G z) :
    (plane G ε b z).Good := by
  refine ⟨?_,?_,by rw [det_eq];exact ho⟩
  · intro u v
    rw [plane_B,plane_B,forms_symm G ε b z u v]
    ring
  · intro u hu
    apply lt_of_not_ge
    intro h
    rw [energy_B] at h
    have hl : 0 ≤ 1-ramp z.1 := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hr : 0 ≤ ramp z.1 := Real.smoothTransition.nonneg _
    have hm := Gauge9.reflected_regular ht
    have hk (t : ℝ) (ht : regular t) (x y : ℝ) :
        0 ≤ coeff ε b t * (x*x) + fSquared t * (y*y) :=
      add_nonneg (mul_nonneg (coeff_pos ε b ht).le (mul_self_nonneg x))
        (mul_nonneg (fs_pos ht).le (mul_self_nonneg y))
    obtain ⟨h₁,h₂⟩ := zeros (coeff_pos ε b ht) (fs_pos ht) hl
      ((le_add_of_nonneg_right (mul_nonneg hr (hk _ hm _ _))).trans h)
    obtain ⟨h₃,h₄⟩ := zeros (coeff_pos ε b hm) (fs_pos hm) hr
      ((le_add_of_nonneg_left (mul_nonneg hl (hk _ ht _ _))).trans h)
    simp [plane_D,plane_E,h₁,h₂,h₃,h₄] at hu

theorem plane_left {z : Params} (ht : regular z.1) (ho : 0 < orient G z)
    (hr : z.1 ≤ 1) (u : Params) :
    (plane G ε b z).first u = -(Real.sqrt (fSquared z.1) * gamma a p G.l z.2 u) ∧
    (plane G ε b z).second u = Real.sqrt (coeff ε b z.1) * Mix.J a p z u := by
  have hd := (plane_good G ε b ht ho).diagonal (fs_pos ht) (coeff_pos ε b ht)
    (by intro v w; rw [energy_B,plane_D,plane_D,plane_E,plane_E,ramp_left hr];ring) u
  simpa only [plane_D,plane_E,ramp_left hr,sub_zero,one_mul,zero_mul,
    add_zero,mul_neg] using hd

theorem plane_right {z : Params} (ht : regular z.1) (ho : 0 < orient G z)
    (hr : 2 ≤ z.1) (u : Params) :
    (plane G ε b z).first u = -(Real.sqrt (coeff ε b (Real.pi-z.1)) * tran G z.2 u) ∧
    (plane G ε b z).second u = -(Real.sqrt (fSquared (Real.pi-z.1)) * vertical G z.2 u) := by
  have hm := Gauge9.reflected_regular ht
  have hd := (plane_good G ε b ht ho).diagonal (coeff_pos ε b hm) (fs_pos hm)
    (by intro v w; rw [energy_B,plane_D,plane_D,plane_E,plane_E,ramp_right hr];ring) u
  simpa only [plane_D,plane_E,ramp_right hr,sub_self,one_mul,zero_mul,zero_sub,
    zero_add,mul_neg] using hd

end Twisted.Metric10
end

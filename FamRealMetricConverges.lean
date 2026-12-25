import FamRealMetricOrient

/-! Stability of the two moving orthonormal coordinates at a diagonal limit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Metric10.Plane
open Hopf Glide Hopf.AngularCharts Filter Topology

variable {ι : Type*} {l : Filter ι} {M : ι → Plane} {a b : ℝ}

structure Converges (l : Filter ι) (M : ι → Plane) (a b : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  d₁ : Tendsto (fun z => (M z).D (M z).I) l (𝓝 1)
  d₂ : Tendsto (fun z => (M z).D (M z).J) l (𝓝 0)
  e₁ : Tendsto (fun z => (M z).E (M z).I) l (𝓝 0)
  e₂ : Tendsto (fun z => (M z).E (M z).J) l (𝓝 1)
  ii : Tendsto (fun z => (M z).B (M z).I (M z).I) l (𝓝 (a^2))
  ij : Tendsto (fun z => (M z).B (M z).I (M z).J) l (𝓝 0)
  ji : Tendsto (fun z => (M z).B (M z).J (M z).I) l (𝓝 0)
  jj : Tendsto (fun z => (M z).B (M z).J (M z).J) l (𝓝 (b^2))

namespace Converges
variable (h : Converges l M a b)
include h

theorem Ux {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 x))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 y)) :
    Tendsto (fun z => (M z).B (M z).U (v z)) l (𝓝 x) := by
  simp only [U,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [one_mul,zero_mul,sub_zero] using (h.e₂.mul hx).sub (h.e₁.mul hy)

theorem Vx {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 x))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 y)) :
    Tendsto (fun z => (M z).B (M z).V (v z)) l (𝓝 y) := by
  simp only [V,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [one_mul,zero_mul,sub_zero] using (h.d₁.mul hy).sub (h.d₂.mul hx)

theorem UU : Tendsto (fun z => (M z).B (M z).U (M z).U) l (𝓝 (a^2)) := by
  apply h.Ux (y:=0)
  · simp only [U,map_sub,map_smul,smul_eq_mul]
    simpa using (h.e₂.mul h.ii).sub (h.e₁.mul h.ij)
  · simp only [U,map_sub,map_smul,smul_eq_mul]
    simpa using (h.e₂.mul h.ji).sub (h.e₁.mul h.jj)

theorem UV : Tendsto (fun z => (M z).B (M z).U (M z).V) l (𝓝 0) := by
  apply h.Ux (y:=b^2)
  · simp only [V,map_sub,map_smul,smul_eq_mul]
    simpa using (h.d₁.mul h.ij).sub (h.d₂.mul h.ii)
  · simp only [V,map_sub,map_smul,smul_eq_mul]
    simpa using (h.d₁.mul h.jj).sub (h.d₂.mul h.ji)

theorem ratio : Tendsto (fun z => (M z).along) l (𝓝 0) := by
  simpa only [along,zero_div] using h.UV.div h.UU (pow_ne_zero _ h.ha.ne')

theorem Zx {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 x))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 y)) :
    Tendsto (fun z => (M z).B (M z).Z (v z)) l (𝓝 y) := by
  simp only [Z,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [zero_mul,sub_zero] using (h.Vx hx hy).sub (h.ratio.mul (h.Ux hx hy))

theorem ZZ : Tendsto (fun z => (M z).B (M z).Z (M z).Z) l (𝓝 (b^2)) := by
  apply h.Zx (x:=0)
  · simp only [Z,U,V,map_sub,map_smul,smul_eq_mul]
    simpa using ((h.d₁.mul h.ij).sub (h.d₂.mul h.ii)).sub
      (h.ratio.mul ((h.e₂.mul h.ii).sub (h.e₁.mul h.ij)))
  · simp only [Z,U,V,map_sub,map_smul,smul_eq_mul]
    simpa using ((h.d₁.mul h.jj).sub (h.d₂.mul h.ji)).sub
      (h.ratio.mul ((h.e₂.mul h.ji).sub (h.e₁.mul h.jj)))

theorem coordinates {v : ι → Params} {x y : ℝ}
    (hx : Tendsto (fun z => (M z).B (M z).I (v z)) l (𝓝 (a^2*x)))
    (hy : Tendsto (fun z => (M z).B (M z).J (v z)) l (𝓝 (b^2*y))) :
    Tendsto (fun z => (M z).first (v z)) l (𝓝 (a*x)) ∧
    Tendsto (fun z => (M z).second (v z)) l (𝓝 (b*y)) := by
  have ha := h.UU.sqrt
  have hb := h.ZZ.sqrt
  rw [Real.sqrt_sq h.ha.le] at ha
  rw [Real.sqrt_sq h.hb.le] at hb
  have h₁ := (ha.inv₀ h.ha.ne').mul (h.Ux hx hy)
  have h₂ := (hb.inv₀ h.hb.ne').mul (h.Zx hx hy)
  have hh (r x : ℝ) (hp : 0 < r) : r⁻¹ * (r^2*x) = r*x := by field_simp
  rw [hh _ _ h.ha] at h₁
  rw [hh _ _ h.hb] at h₂
  exact ⟨h₁,h₂⟩

end Converges
end Twisted.Metric10.Plane
end

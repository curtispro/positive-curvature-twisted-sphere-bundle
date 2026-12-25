import GeoShift

/-! The derivative conditions of the curvature shift follow just from
the two weight identities on the open interval. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo.Change.MathAt
open PolarCalculation Filter Topology

variable {u : R} {f : ℝ → ℝ} {q : Label}

private theorem jetD (e : ∀ t (ht : regular t), atR ht q u = f t) (t : ℝ) (ht : regular t) :
    atR ht q (D u) = deriv f t := by
  obtain ⟨g,hg,rfl⟩ := exists_liftR u
  rw [D_lift]
  have he : (fun r => g r q) =ᶠ[𝓝 t] f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using e r hr
  exact he.deriv_eq

private theorem jetSq (hf : SmoothTime f) (e : ∀ t (ht : regular t), atR ht q u = (f t)^2)
    (t : ℝ) (ht : regular t) : atR ht q (D u) = 2*f t*deriv f t := by
  rw [jetD (f:=fun t => f t ^ 2) e t ht]
  have hd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
  simpa using (hd.fun_pow 2).deriv

private theorem jetSq₂ (hf : SmoothTime f) (e : ∀ t (ht : regular t), atR ht q u = (f t)^2)
    (t : ℝ) (ht : regular t) :
    atR ht q (D (D u)) = 2*f t*deriv (deriv f) t + 2*(deriv f t)^2 := by
  rw [jetD (f:=fun t => 2*f t*deriv f t) (jetSq hf e) t ht]
  have hd := ((hf t ht).differentiableAt (by simp)).hasDerivAt
  have hdd := ((hf.derivative t ht).differentiableAt (by simp)).hasDerivAt
  rw [((hd.const_mul 2).fun_mul hdd).deriv]
  ring

theorem of_weights {h : Change}
    (hp : ∀ t (ht : regular t), atR ht q h.P = (f₁ t)^2)
    (hq : ∀ t (ht : regular t), atR ht q h.Q = (f₂ t)^2) {t : ℝ} (ht : regular t) :
    h.MathAt ht q :=
  ⟨hp t ht,hq t ht,jetSq f₁_smooth hp t ht,jetSq f₂_smooth hq t ht,
    jetSq₂ f₁_smooth hp t ht,jetSq₂ f₂_smooth hq t ht⟩

end Twisted.Geo.Change.MathAt
end

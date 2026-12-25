import FamLeafCylinder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2048
namespace Twisted.Atlas.Leaf
open Filter Topology
open scoped ContDiff
variable {g h k : Tensor} {d : Chart} {p : X} {F : X → X}

def Units (g : Tensor) (d : Chart) (F : X → X) :=
  ∀ᶠ y in 𝓝 (0:X), coeff g d F (e 0) (e 0) y = 1 ∧
    coeff g d F (e 0) (e 1) y = 0 ∧ coeff g d F (e 1) (e 1) y = 1

def Dual (g : Tensor) (d : Chart) (F : X → X) :=
  ∀ j : I4, 2 ≤ j.val → ∃ r s : ℝ, ∀ᶠ x : ℝ × ℝ in 𝓝 0,
    coeff g d F (e 0) (e j) (sheet x.1 x.2) = r ∧
    coeff g d F (e 1) (e j) (sheet x.1 x.2) = s

theorem axis_zero (hg : Variation g) (hf : ContDiffAt ℝ 3 F 0) (a b : X)
    {u : ℝ} (he : ∀ᶠ x : ℝ × ℝ in 𝓝 0, coeff g d F a b (sheet x.1 x.2) = u) :
    D₁ g d F 0 a b (e 0) = 0 ∧ D₁ g d F 0 a b (e 1) = 0 := by
  have h (v : X) (h : (fun s : ℝ => coeff g d F a b (s • v)) =ᶠ[𝓝 0] fun _ => u) :
      D₁ g d F 0 a b v = 0 := by
    have hh := along_line ((coeff_smooth (d:=d) hg hf a b).differentiableAt (by norm_num)) v
    simp only [zero_add] at hh
    exact hh.symm.trans (h.deriv_eq.trans (deriv_const _ _))
  have ht : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hs : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨h _ ((ht.eventually he).mono (fun x hx => by simpa [sheet] using hx)),
         h _ ((hs.eventually he).mono (fun x hx => by simpa [sheet] using hx))⟩

theorem constant_part {a b : X} {r : ℝ}
    (he : ∀ᶠ x in 𝓝 (0:X), coeff g d F a b x = r) (w z : X) :
    D₁ g d F 0 a b w = 0 ∧ D₂ g d F 0 a b w z = 0 := by
  have h : (fun x => D₁ g d F x a b w) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [he.eventually_nhds] with x hx
    have hc : coeff g d F a b =ᶠ[𝓝 x] fun _ => r := hx
    simp [D₁,hc.fderiv_eq]
  exact ⟨h.self_of_nhds, by simp [D₂,h.fderiv_eq]⟩

theorem Units.parallel (hg : IsMetric g (inverseField g)) (hf : ContDiffAt ℝ 3 F 0)
    (hf' : Function.Surjective (fderiv ℝ F 0))
    (hu : Units g d F) (hd : Dual g d F) : Parallel g d F 0 (e 0) (e 1) := by
  have h0 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 0) (r:=1) (hu.mono fun _ h => h.1)
  have h1 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 1) (r:=0) (hu.mono fun _ h => h.2.1)
  have h2 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 1) (b:=e 1) (r:=1) (hu.mono fun _ h => h.2.2)
  have h3 (v : X) : D₁ g d F 0 (e 1) (e 0) v = 0 := by
    unfold D₁
    rw [coeff_swap hg.variation F]
    exact (h1 v v).1
  have haux (j : I4) : (D₁ g d F 0 (e 0) (e j) (e 0) = 0 ∧
      D₁ g d F 0 (e 0) (e j) (e 1) = 0) ∧
      D₁ g d F 0 (e 1) (e j) (e 0) = 0 ∧ D₁ g d F 0 (e 1) (e j) (e 1) = 0 := by
    by_cases h : 2 ≤ j.val
    · obtain ⟨r,s,he⟩ := hd j h
      exact ⟨axis_zero hg.variation hf _ _ (u:=r) (he.mono fun _ h => h.1),
        axis_zero hg.variation hf _ _ (u:=s) (he.mono fun _ h => h.2)⟩
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> first | decide | exact absurd (by decide) h) with rfl | rfl
    · exact ⟨⟨(h0 _ 0).1,(h0 _ 0).1⟩,h3 _,h3 _⟩
    · exact ⟨⟨(h1 _ 0).1,(h1 _ 0).1⟩,(h2 _ 0).1,(h2 _ 0).1⟩
  have hz (a b : X) (he : ∀ j : I4, coordinateForm g d (F 0) (transD F 0 (e j))
      (accel g (inverseField g) d F 0 a b) = 0) : accel g (inverseField g) d F 0 a b = 0 := by
    apply hg.eq_of_pairings d (F 0)
    intro v
    obtain ⟨w,rfl⟩ := hf' v
    rw [← sum_basis w]
    unfold transD at he
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      he,smul_zero,Finset.sum_const_zero,map_zero]
  have H₀ (w : X) := (h0 w w).1
  have H₁ (w : X) := (h1 w w).1
  have H₂ (w : X) := (h2 w w).1
  constructor <;> apply hz <;> intro j <;> obtain ⟨⟨ha,hb⟩,hc,hd'⟩ := haux j <;>
    rw [accel_pair hg hf] <;> simp only [ha,hb,hc,hd',H₀,H₁,H₂,h3,add_zero,sub_zero,zero_div]

theorem Units.flat (hg : Variation g) (hf : ContDiffAt ℝ 3 F 0) (hu : Units g d F) :
    intrinsic g d F 0 (e 0) (e 1) = 0 ∧
      areaSquared g d (F 0) (transD F 0 (e 0)) (transD F 0 (e 1)) = 1 := by
  have h0 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 0) (r:=1) (hu.mono fun _ h => h.1)
  have h1 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 0) (b:=e 1) (r:=0) (hu.mono fun _ h => h.2.1)
  have h2 := constant_part (d:=d) (g:=g) (F:=F) (a:=e 1) (b:=e 1) (r:=1) (hu.mono fun _ h => h.2.2)
  constructor
  · rw [intrinsic_eq hg hf,(h1 _ _).2,(h2 _ _).2,(h0 _ _).2]
    norm_num
  · obtain ⟨hh,hj,hl⟩ := hu.self_of_nhds
    simp only [coeff,coordinateForm_eval] at hh hj hl
    norm_num [areaSquared,hh,hj,hl]

end Twisted.Atlas.Leaf
end

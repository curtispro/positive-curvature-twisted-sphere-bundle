import GeoAdjust
import GeoCompare
import GeoAdjustZero
import GeoAdjustCont
import GeoCompact

/-! All pairs with positive Gram determinant. There is no graph condition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

variable {t : ℝ} (ht : regular t) (q : Label)

def area (g : Form) (x y : Idx → ℝ) : ℝ :=
  graphPair ht q g x x * graphPair ht q g y y -
    graphPair ht q g x y * graphPair ht q g y x

def values (g : Form) : Set ℝ :=
  {r | ∃ x y, 0 < area ht q g x y ∧
    r = wedgeSquare x y (curvature ht q g) / area ht q g x y}

def fiberMin (g : Form) : ℝ := sInf (values ht q g)

theorem adjusted_plane (δ : ℝ) (n : Fin 3 → R) (c s : ℝ)
    (hd : (atMat ht q (family (variation (physical δ) n) s)).det ≠ 0)
    (x y : Idx → ℝ) :
    let v := variation (physical δ) n
    let g := family v s
    scaledForm ht q v c s (flatScale s (minors x y)) =
      wedgeSquare x y (curvature ht q g) - c * s^2 * area ht q g x y := by
  let z := physical δ
  let v := variation z n
  let g := family v s
  have hf : tk ht q g 0 1 = s ^ 2 * flatProfile ht q v s := by
    simp only [g,v,z,flat_factor,physical_kernel,map_zero,mul_zero,zero_div,zero_add]
  have ex := exchange_tk ht q z n s
  have h₁ : tk ht q g 0 2 = -(s * rowProfile ht q v 2 0 s) :=
    (tk_skew ht q z n s 2 0).trans (congrArg Neg.neg (row_factor ht q v s 2 (Or.inl rfl)))
  have h₂ : tk ht q g 0 3 = -(s * rowProfile ht q v 3 0 s) :=
    (tk_skew ht q z n s 3 0).trans (congrArg Neg.neg (row_factor ht q v s 3 (Or.inl rfl)))
  have he := adjust_eq s _ _ _ _ _ c (curvature ht q g)
    (gramCurv (atMat ht q g)) _ (plucker x y) hf h₁ h₂
    (row_factor ht q v s 2 (Or.inr rfl)) (row_factor ht q v s 3 (Or.inr rfl))
    (ex 0 2 hd) (ex 0 3 hd) (ex 2 1 hd) (ex 3 1 hd)
  rw [sixSquare_gram] at he
  exact he

theorem test_planes (δ : ℝ) (n : Fin 3 → R) :
    let v := variation (physical δ) n
    ∃ r : ℝ → ℝ, (∀ᶠ s in 𝓝[≠] 0, r s ∈ values ht q (family v s)) ∧
      Tendsto (fun s => r s / s^2) (𝓝[≠] 0) (𝓝 (geomQ δ t q)) := by
  let v := variation (physical δ) n
  obtain ⟨x,y,a,b,he⟩ := (geomQ_minimum δ ht q).2
  refine ⟨fun s => graphSection ht q (family v s) s x y a b,?_,?_⟩
  · filter_upwards [(tendsto_order.mp (gram_limit ht q v x y a b)).1 0 zero_lt_one] with s hs
    exact ⟨planeX t s x y,planeY t s a b,hs,rfl⟩
  · rw [← he]
    exact graph_limit ht q δ n x y a b

theorem planes_lower (δ : ℝ) (n : Fin 3 → R) (c : ℝ) (hc : c < geomQ δ t q) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ r ∈ values ht q (family (variation (physical δ) n) s),
      c * s^2 ≤ r := by
  let v := variation (physical δ) n
  have ha : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z, 0 ≤ scaledForm ht q v c s z := by
    apply stable_nonneg
    · exact fun s a z => adjust_hom s _ _ _ _ _ c _ _ a z
    · intro z hz
      have he := (tendsto_order.mp (scaledForm_cont ht q v c z).tendsto).1 0
        (scaledForm_pos ht q δ n c hc z hz)
      rw [nhds_prod_eq] at he
      exact he.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  filter_upwards [ha,det_eventually ht q v] with s hs hd
  rintro r ⟨x,y,hp,rfl⟩
  apply (le_div_iff₀ hp).2
  have hh := hs (flatScale s (minors x y))
  rw [adjusted_plane ht q δ n c s hd x y] at hh
  exact sub_nonneg.mp hh

/-- The infimum over all planes is taken before the limit in s. -/
theorem fiber_limit (δ : ℝ) (n : Fin 3 → R) :
    Tendsto (fun s => fiberMin ht q (family (variation (physical δ) n) s) / s^2)
      (𝓝[≠] 0) (𝓝 (geomQ δ t q)) := by
  obtain ⟨r,hr,hl⟩ := test_planes ht q δ n
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    filter_upwards [planes_lower ht q δ n b hb,hr,self_mem_nhdsWithin] with s hs hmem hn
    exact hab.trans_le ((le_div_iff₀ (sq_pos_of_ne_zero (show s ≠ 0 from hn))).2
      (le_csInf ⟨_,hmem⟩ hs))
  · intro b hb
    filter_upwards [planes_lower ht q δ n _ (sub_lt_self _ zero_lt_one),hr,
      (tendsto_order.mp hl).2 b hb] with s hs hmem hu
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (csInf_le ⟨_,hs⟩ hmem) (sq_nonneg _)) hu

end Twisted.Geo.Koszul
end

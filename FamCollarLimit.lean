import FamCollarLocality

/-! Away from the two flattened regions the entire perturbed
sectional-value set is unchanged. Consequently the minimizing
second coefficient coincides exactly on each closed interior band. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.FamCollar
open Geo Geo.Koszul PolarCalculation First9 Filter Topology
variable {t ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)

def line (δ s : ℝ) : Form :=
  fun i j => diagonal hε hr i j + scalar s * variation (physical δ) normalBlock i j

theorem line_represents {g : Atlas.Tensor} (hg : Represents g (diagonal hε hr)) (δ s : ℝ) :
    Represents (Atlas.family g (h₁ δ) 0 s) (line hε hr δ s) := by
  intro t ht q
  ext i j
  have he : atlasMatrix (Atlas.family g (h₁ δ) 0 s) t q i j =
      atlasMatrix g t q i j + s * atlasMatrix (h₁ δ) t q i j := by
    rw [atlasMatrix,Matrix.of_apply,Atlas.eval_family]
    have hz (c : Atlas.Chart) (p u v : Atlas.X) : Atlas.eval 0 c p u v = 0 := by
      simp [Atlas.eval]
    rw [hz,mul_zero,add_zero]
    rfl
  rw [he,hg _ ht q,atlasMatrix_h₁ ht q]
  simp only [atMat,Matrix.of_apply,line,map_add,map_mul,scalar_at]

theorem diagonal_eq (ht : regular t) (hx : r < t) (hy : r < reflected t) (q : Label) :
    atMat ht q (diagonal hε hr) = atMat ht q back := by
  have hl := (left_matches hε hr ht hy).eq_of_nhds
  have hv : right ε r t = f₂ t := f_matches hε hr ht hx.le
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atMat,diagonal,metric,back,leftRadius,rightRadius,hl,hv]

theorem line_agree (hx : r < t) (hy : r < reflected t) (δ s : ℝ) :
    Agree t (line hε hr δ s) (roundLine δ s) := by
  have hc : ContinuousAt reflected t := continuousAt_const.sub continuousAt_id
  filter_upwards [Ioi_mem_nhds hx,hc.eventually (Ioi_mem_nhds hy)] with x h₁ h₂
  intro h p
  ext i j
  have he : atR h p (diagonal hε hr i j) = atR h p (back i j) :=
    congrArg (fun A => A i j) (diagonal_eq hε hr h h₁ h₂ p)
  simp only [roundLine_eq,atMat,Matrix.of_apply,line,family,map_add,he]

theorem line_limit (ht : regular t) (q : Label) (hx : r < t) (hy : r < reflected t)
    (δ : ℝ) :
    Tendsto (fun s => sInf (sectionalValues ht q (line hε hr δ s)) / s^2)
      (𝓝[≠] 0) (𝓝 (geometricQ δ t q)) := by
  rw [geometricQ_eq]
  refine (geometric_limit ht q δ).congr ?_
  intro s
  rw [(line_agree hε hr hx hy δ s).values_eq ht q]

def limitQ (δ : ℝ) : FieldOnCylinder := by
  classical
  exact fun x p => if hx : regular x then limUnder (𝓝[≠] (0:ℝ))
    (fun s => sInf (sectionalValues hx p (line hε hr δ s)) / s^2) else 0

theorem limitQ_eq (ht : regular t) (q : Label) (hx : r < t) (hy : r < reflected t)
    (δ : ℝ) : limitQ hε hr δ t q = geometricQ δ t q := by
  rw [limitQ,dif_pos ht]
  exact (line_limit hε hr ht q hx hy δ).limUnder_eq

/-- Uniform over the labels, all admissible widths and all positive
flattening parameters. The coefficient is the limit of plane minima. -/
theorem interior_exact (δ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ ε, ∀ hε : 0 < ε,
      ∀ t ∈ Set.Icc a (Real.pi-a), ∀ q, limitQ hε hr δ t q = geometricQ δ t q := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with r h
  intro hr ε hε t ht q
  have hx := (show r < a from h).trans_le ht.1
  have hy : r < reflected t := by unfold reflected; linarith [ht.2,show r < a from h]
  exact limitQ_eq hε hr ⟨hr.trans hx,by unfold reflected at hy; linarith⟩ q hx hy δ

end Twisted.FamCollar
end




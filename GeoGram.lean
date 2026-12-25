import GeoKoszul

/-! The Gram determinant for a graph over the flat plane.  The tilt
coordinates are measured in the orthonormal background frame. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Geo.Koszul
open PolarCalculation Filter Topology

def planeX (t s ξ₁ ξ₂ : ℝ) : Idx → ℝ := ![1,0,s*(ξ₁/f₁ t),s*(ξ₂/f₂ t)]
def planeY (t s η₁ η₂ : ℝ) : Idx → ℝ := ![0,1,s*(η₁/f₁ t),s*(η₂/f₂ t)]

variable {t : ℝ} (ht : regular t) (q : Label)

def graphPair (g : Form) (x y : Idx → ℝ) : ℝ :=
  ∑ i, ∑ j, atMat ht q g i j * x i * y j

def graphGram (g : Form) (s ξ₁ ξ₂ η₁ η₂ : ℝ) : ℝ :=
  let x := planeX t s ξ₁ ξ₂
  let y := planeY t s η₁ η₂
  graphPair ht q g x x * graphPair ht q g y y -
    graphPair ht q g x y * graphPair ht q g y x

theorem graphPair_cont (v : Form) (x y : ℝ → Idx → ℝ)
    (hx : ∀ i, ContinuousAt (fun s => x s i) 0)
    (hy : ∀ i, ContinuousAt (fun s => y s i) 0) :
    ContinuousAt (fun s => graphPair ht q (family v s) (x s) (y s)) 0 := by
  have h (i j : Idx) : ContinuousAt (fun s => atMat ht q (family v s) i j) 0 := by
    simp only [atMat,Matrix.of_apply,family,map_add,map_mul,scalar_at]
    fun_prop
  simp only [graphPair,Fin.sum_univ_four]
  repeat' first | apply ContinuousAt.add | exact ((h _ _).mul (hx _)).mul (hy _)

theorem gram_zero (ξ₁ ξ₂ η₁ η₂ : ℝ) : graphGram ht q back 0 ξ₁ ξ₂ η₁ η₂ = 1 := by
  simp [graphGram,graphPair,planeX,planeY,Fin.sum_univ_four,atMat,back]

theorem gram_limit (v : Form) (ξ₁ ξ₂ η₁ η₂ : ℝ) :
    Tendsto (fun s : ℝ => graphGram ht q (family v s) s ξ₁ ξ₂ η₁ η₂)
      (𝓝[≠] 0) (𝓝 1) := by
  let x := fun s => planeX t s ξ₁ ξ₂
  let y := fun s => planeY t s η₁ η₂
  have hx : ∀ i, ContinuousAt (fun s => x s i) 0 := by
    intro i
    fin_cases i <;> simp [x,planeX] <;> fun_prop
  have hy : ∀ i, ContinuousAt (fun s => y s i) 0 := by
    intro i
    fin_cases i <;> simp [y,planeY] <;> fun_prop
  have h : ContinuousAt (fun s => graphGram ht q (family v s) s ξ₁ ξ₂ η₁ η₂) 0 :=
    ((graphPair_cont ht q v x x hx hx).mul (graphPair_cont ht q v y y hy hy)).sub
      ((graphPair_cont ht q v x y hx hy).mul (graphPair_cont ht q v y x hy hx))
  simpa only [family_zero,gram_zero] using h.tendsto.mono_left (nhdsWithin_le_nhds
    (s := {0}ᶜ))

end Twisted.Geo.Koszul
end

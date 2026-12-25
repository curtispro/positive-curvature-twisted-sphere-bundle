import FamPassJet

/-! Differentiate the actual path of metric and plane at each parameter.
When the line jets converge, the quadratic coefficients converge even
without uniform control of any third derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Pass
open Geo Geo.Koszul First9 Weighted Filter Topology

abbrev Columns := (PointVec × PointVec) × (PointVec × PointVec)
abbrev Args := (Packet × Packet) × Columns

local instance pvNorm : NormedAddCommGroup PointVec := inferInstance
local instance pvSpace : NormedSpace ℝ PointVec := inferInstance
local instance cmNorm : NormedAddCommGroup Components := inferInstance
local instance cmSpace : NormedSpace ℝ Components := inferInstance
local instance pktNorm : NormedAddCommGroup Packet := inferInstance
local instance pktSpace : NormedSpace ℝ Packet := inferInstance
local instance clsNorm : NormedAddCommGroup Columns := inferInstance
local instance clsSpace : NormedSpace ℝ Columns := inferInstance
local instance argNorm : NormedAddCommGroup Args := inferInstance
local instance argSpace : NormedSpace ℝ Args := inferInstance

def lineSec (d : Args) (s : ℝ) := K (d.1.1 + s • d.1.2)
    (d.2.1.1 + s • d.2.2.1) (d.2.1.2 + s • d.2.2.2)

def coeff (d : Args) := deriv (deriv (lineSec d)) 0 / 2

def Good (d : Args) : Prop :=
  (Matrix.of d.1.1.1).det ≠ 0 ∧ gram d.1.1 d.2.1.1 d.2.1.2 ≠ 0

theorem lineSec_smooth {d : Args} (hd : Good d) :
    ContDiffAt ℝ 2 (Function.uncurry lineSec) (d,0) := by
  have h₁ : ContDiffAt ℝ 2 (@Prod.fst Args ℝ) (d,0) := contDiffAt_fst
  have h₂ : ContDiffAt ℝ 2 (@Prod.snd Args ℝ) (d,0) := contDiffAt_snd
  refine K_smooth (n:=2) (h₁.fst.fst.add (h₂.smul h₁.fst.snd))
    (h₁.snd.fst.fst.add (h₂.smul h₁.snd.snd.fst))
    (h₁.snd.fst.snd.add (h₂.smul h₁.snd.snd.snd)) ?_ ?_
  · simpa only [zero_smul,add_zero] using hd.1
  · simpa only [zero_smul,add_zero] using hd.2

theorem coeff_cont {d : Args} (hd : Good d) : ContinuousAt coeff d :=
  parameter_second (lineSec_smooth hd)

theorem coeff_eq {d : Args} (hd : Good d) {a : ℝ}
    (ha : Tendsto (fun s => lineSec d s / s^2) (𝓝[≠] 0) (𝓝 a)) :
    coeff d = a := by
  have he : ContDiffAt ℝ 2 (fun s : ℝ => (d,s)) 0 := contDiffAt_const.prodMk contDiffAt_id
  exact second_eq ((lineSec_smooth hd).comp (f := fun s => (d,s)) 0 he) ha

variable {t : ℝ} (ht : regular t) (q : Label)

def refCols (t : ℝ) (v : schurSpace) : Columns :=
  ((![1,0,0,0],![0,1,0,0]),
   (![0,0,-v.val 2 / PolarCalculation.f₁ t,v.val 1 / PolarCalculation.f₂ t],
    ![0,0,v.val 0 / PolarCalculation.f₁ t,v.val 4 / PolarCalculation.f₂ t]))

def refArgs (N : Fin 3 → R) (v : schurSpace) : Args :=
  ((read ht q back,read ht q (variation (physical width) N)),refCols t v)

theorem ref_good (N : Fin 3 → R) (v : schurSpace) :
    Good (refArgs ht q N v) := by
  constructor
  · exact Matrix.det_ne_zero_of_right_inverse (inverse0_spec ht q)
  · simp [refArgs,refCols,gram,inner,read,back,Fin.sum_univ_four]

theorem ref_line (N : Fin 3 → R) (v : schurSpace) (s : ℝ) :
    lineSec (refArgs ht q N v) s =
      graphSection ht q (family (variation (physical width) N) s) s
        (-v.val 2) (v.val 1) (v.val 0) (v.val 4) := by
  have hx : (refCols t v).1.1 + s • (refCols t v).2.1 = planeX t s (-v.val 2) (v.val 1) := by
    funext i
    fin_cases i <;> simp [refCols,planeX]
  have hy : (refCols t v).1.2 + s • (refCols t v).2.2 = planeY t s (v.val 0) (v.val 4) := by
    funext i
    fin_cases i <;> simp [refCols,planeY]
  simp only [lineSec,refArgs,hx,hy,← read_pencil]
  rfl

theorem ref_coeff (N : Fin 3 → R) (v : schurSpace) :
    coeff (refArgs ht q N v) = (Graph.ref width ht q).poly v := by
  apply coeff_eq (ref_good ht q N v)
  simp_rw [ref_line,Graph.at_reference]
  exact graph_limit ht q width N _ _ _ _

end Twisted.Pass
end

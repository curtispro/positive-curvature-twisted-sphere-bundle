import FamPassTaylor

/-! The metric entries, doubled lower symbols and linear curvature part
constitute a finite-dimensional quotient of the actual two-jet in the
fixed cylinder frame. All dependence on an inverse is at order zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology

abbrev Packet := (Idx → PointVec) × (Idx → Idx → PointVec) × Components

def read {t : ℝ} (ht : regular t) (q : Label) (g : Form) : Packet :=
  (fun i j => atR ht q (g i j), fun i j k => atR ht q (gamma g i j k),
   fun i j k l => atR ht q (linear g i j k l))

def pencil (g h : Form) (s : ℝ) : Form := fun i j => g i j + scalar s * h i j

theorem gamma_pencil (g h : Form) (s : ℝ) (i j k : Idx) :
    gamma (pencil g h s) i j k = gamma g i j k + scalar s * gamma h i j k := by
  have hb (a b c : Idx) : bracket (pencil g h s a) b c =
      bracket (g a) b c + scalar s * bracket (h a) b c :=
    bracket_affine b c (g a) (h a) s
  unfold gamma
  rw [hb,hb,hb]
  simp only [pencil,dir_affine,mul_add,mul_sub]
  abel

theorem read_pencil {t : ℝ} (ht : regular t) (q : Label) (g h : Form) (s : ℝ) :
    read ht q (pencil g h s) = read ht q g + s • read ht q h := by
  apply Prod.ext
  · funext i j
    simp [read,pencil]
  apply Prod.ext
  · funext i j k
    simp [read,gamma_pencil]
  funext i j k l
  simp only [read,linear, gamma_pencil, dir_affine, bracket_affine, map_add, map_sub,
    map_mul,scalar_at,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def contract (z : Packet) (u v : PointVec) : ℝ :=
  ∑ i, ∑ j, ((Matrix.of z.1)⁻¹ i j) * u i * v j

def curv (z : Packet) : Components := fun i j k l =>
  z.2.2 i j k l / 2 +
    (contract z (z.2.1 i l) (z.2.1 j k) - contract z (z.2.1 j l) (z.2.1 i k)) / 4

def inner (z : Packet) (x y : PointVec) : ℝ :=
  ∑ i, ∑ j, z.1 i j * x i * y j

def gram (z : Packet) (x y : PointVec) : ℝ :=
  inner z x x * inner z y y - inner z x y * inner z y x

def K (z : Packet) (x y : PointVec) : ℝ := wedgeSquare x y (curv z) / gram z x y

theorem read_K {t : ℝ} (ht : regular t) (q : Label) (g : Form) (x y : PointVec) :
    K (read ht q g) x y = wedgeSquare x y (curvature ht q g) / area ht q g x y := rfl

theorem read_sec {t : ℝ} (ht : regular t) (q : Label) (g : Form) (x y : PointVec)
    (hsy : ∀ i j, g i j = g j i) (hp : (atMat ht q g).PosDef) :
    K (read ht q g) x y = FamCollar.sec ht q g x y := by
  rw [FamCollar.sec,Geo.riemann_eq ht q g hsy hp,read_K]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {p : E} {z : E → Packet} {x y : E → PointVec}

theorem inner_smooth (hz : ContDiffAt ℝ n z p) (hx : ContDiffAt ℝ n x p)
    (hy : ContDiffAt ℝ n y p) :
    ContDiffAt ℝ n (fun r => inner (z r) (x r) (y r)) p := by
  unfold inner
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (((contDiffAt_pi.mp (contDiffAt_pi.mp hz.fst i) j).mul
    (contDiffAt_pi.mp hx i)).mul (contDiffAt_pi.mp hy j))

theorem gram_smooth (hz : ContDiffAt ℝ n z p) (hx : ContDiffAt ℝ n x p)
    (hy : ContDiffAt ℝ n y p) :
    ContDiffAt ℝ n (fun r => gram (z r) (x r) (y r)) p :=
  ((inner_smooth hz hx hx).mul (inner_smooth hz hy hy)).sub
    ((inner_smooth hz hx hy).mul (inner_smooth hz hy hx))

theorem contract_smooth (hz : ContDiffAt ℝ n z p) (hx : ContDiffAt ℝ n x p)
    (hy : ContDiffAt ℝ n y p) (hd : (Matrix.of (z p).1).det ≠ 0) :
    ContDiffAt ℝ n (fun r => contract (z r) (x r) (y r)) p := by
  have hI := Atlas.inverse_contDiffAt (M:=fun r => Matrix.of (z r).1) (n:=n)
    (fun i j => contDiffAt_pi.mp (contDiffAt_pi.mp hz.fst i) j) hd
  unfold contract
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((hI i j).mul (contDiffAt_pi.mp hx i)).mul (contDiffAt_pi.mp hy j)

theorem curv_smooth (hz : ContDiffAt ℝ n z p) (hd : (Matrix.of (z p).1).det ≠ 0) :
    ContDiffAt ℝ n (fun r => curv (z r)) p := by
  have hγ (i j : Idx) := contDiffAt_pi.mp (contDiffAt_pi.mp hz.snd.fst i) j
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
    contDiffAt_pi.mpr fun l => ?_
  have hL := contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp hz.snd.snd i) j) k) l
  exact (hL.div_const 2).add (((contract_smooth hz (hγ i l) (hγ j k) hd).sub
    (contract_smooth hz (hγ j l) (hγ i k) hd)).div_const 4)

theorem minor_smooth (hx : ContDiffAt ℝ n x p) (hy : ContDiffAt ℝ n y p) (i j : Idx) :
    ContDiffAt ℝ n (fun r => minor (x r) (y r) i j) p :=
  ((contDiffAt_pi.mp hx i).mul (contDiffAt_pi.mp hy j)).sub
    ((contDiffAt_pi.mp hx j).mul (contDiffAt_pi.mp hy i))

theorem wedge_smooth (hx : ContDiffAt ℝ n x p) (hy : ContDiffAt ℝ n y p)
    {A : E → Idx → PointVec} (hA : ∀ i j, ContDiffAt ℝ n (fun r => A r i j) p) :
    ContDiffAt ℝ n (fun r => wedgeEval (x r) (y r) (A r)) p := by
  unfold wedgeEval
  repeat' first | apply ContDiffAt.add | exact (minor_smooth hx hy _ _).mul (hA _ _)

theorem K_smooth (hz : ContDiffAt ℝ n z p) (hx : ContDiffAt ℝ n x p)
    (hy : ContDiffAt ℝ n y p) (hd : (Matrix.of (z p).1).det ≠ 0)
    (ha : gram (z p) (x p) (y p) ≠ 0) :
    ContDiffAt ℝ n (fun r => K (z r) (x r) (y r)) p := by
  have hC := curv_smooth hz hd
  apply ContDiffAt.div _ (gram_smooth hz hx hy) ha
  refine wedge_smooth hx hy (A:=fun r i j => wedgeEval (x r) (y r) (curv (z r) i j))
    (fun i j => wedge_smooth hx hy (A:=fun r => curv (z r) i j) ?_)
  intro k l
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp hC i) j) k) l

end Twisted.Pass
end

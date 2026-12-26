import FamMixTensor
import Mathlib.Analysis.Calculus.LHopital

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! A convergent rescaled sectional curvature along a graph through a
flat has limit half the actual second derivative. This identification
does not demand a Taylor radius uniform in the graph or the metric. -/
namespace Twisted.Pass
open Filter Topology

theorem second_limit {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    Tendsto (fun s => f s / s^2) (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv f) 0 / 2)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hd : ContDiffAt ℝ 1 (deriv f) 0 :=
    (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have hq := hasDerivAt_iff_tendsto_slope_zero.mp (hd.differentiableAt le_rfl).hasDerivAt
  simp only [zero_add,h₁,sub_zero,smul_eq_mul] at hq
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := deriv f) (g' := fun s => 2*s)
  · filter_upwards [(hf.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with s h
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  · exact Eventually.of_forall fun s => by simpa using (hasDerivAt_id' s).pow 2
  · filter_upwards [self_mem_nhdsWithin] with s hs using mul_ne_zero two_ne_zero hs
  · simpa only [h₀] using hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  · simpa using hs.pow 2
  · refine (hq.div_const (2:ℝ)).congr' (Eventually.of_forall fun s => ?_)
    change _ = deriv f s / (2*s)
    rw [div_mul_eq_div_div_swap,div_eq_inv_mul (deriv f s) s]

theorem second_eq {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    {a : ℝ} (h : Tendsto (fun s => f s / s^2) (𝓝[≠] (0:ℝ)) (𝓝 a)) :
    deriv (deriv f) 0 / 2 = a := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₀ : f 0 = 0 := by
    refine tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))) ?_
    have hh := h.mul (hs.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hne using div_mul_cancel₀ _ (pow_ne_zero _ hne)
  have h₁ : deriv f 0 = 0 := by
    apply HasDerivAt.deriv
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,h₀,sub_zero,smul_eq_mul]
    have hh := h.mul hs
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hne
    change s ≠ 0 at hne
    field_simp
  exact tendsto_nhds_unique (second_limit hf h₀ h₁) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem parameter_second {F : E × ℝ → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 F (x,0)) :
    ContinuousAt (fun y => deriv (deriv (fun s => F (y,s))) 0 / 2) x := by
  have h₁ := Atlas.final_deriv_contDiffAt (m:=1) (n:=2) hf le_rfl
  have h₂ := Atlas.final_deriv_contDiffAt (m:=0) (n:=1) h₁ le_rfl
  exact (h₂.continuousAt.comp (f:=fun y => (y,(0:ℝ)))
    (continuousAt_id.prodMk_nhds continuousAt_const)).div_const _

end Twisted.Pass

/-! The metric entries, doubled lower symbols and linear curvature part
constitute a finite-dimensional quotient of the actual two-jet in the
fixed cylinder frame. All dependence on an inverse is at order zero. -/
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology
section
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
  poly_close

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
  exact fun j _ => ((hI i j).mul (contDiffAt_pi.mp hx i)).mul (contDiffAt_pi.mp hy j)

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
end

/-! Convergence of the finite curvature data needs only derivatives
of each scalar metric component along T,K,I,J through order two. -/

variable {t : ℝ} (ht : regular t) (q : Label)

def Converges (g : ℕ → R) (a : R) :=
  Tendsto (fun z : ℕ × Label => atR ht z.2 (g z.1)) (atTop ×ˢ 𝓝 q) (𝓝 (atR ht q a))

structure TwoJet (g : ℕ → Form) (a : Form) : Prop where
  val : ∀ i j, Converges ht q (fun n => g n i j) (a i j)
  one : ∀ r i j, Converges ht q (fun n => dir r (g n i j)) (dir r (a i j))
  two : ∀ r u i j, Converges ht q (fun n => dir r (dir u (g n i j))) (dir r (dir u (a i j)))

variable {ht q}

theorem Converges.add {f g : ℕ → R} {a b : R}
    (hf : Converges ht q f a) (hg : Converges ht q g b) :
    Converges ht q (fun n => f n + g n) (a+b) := by
  simpa only [Converges,map_add] using Tendsto.add hf hg

theorem Converges.sub {f g : ℕ → R} {a b : R}
    (hf : Converges ht q f a) (hg : Converges ht q g b) :
    Converges ht q (fun n => f n - g n) (a-b) := by
  simpa only [Converges,map_sub] using Tendsto.sub hf hg

theorem Converges.brackets {f : ℕ → Vec} {a : Vec}
    (h : ∀ i, Converges ht q (fun n => f n i) (a i)) (i j : Idx) :
    Converges ht q (fun n => bracket (f n) i j) (bracket a i j) := by
  simp only [Converges,bracket_eval]
  exact tendsto_finset_sum _ fun k _ => (show Tendsto _ _ _ from h k).mul_const _

private theorem byIndex4 (p : Fin 4 → Prop)
    (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

theorem dir_bracket (r i j : Idx) (v : Vec) :
    dir r (bracket v i j) = bracket (fun k => dir r (v k)) i j := by
  have hz : ∀ t, dir t 0 = 0 := by apply byIndex4 <;> simp [dir]
  have hp (x : R) : ∀ t, dir t (2*x) = 2*dir t x := by apply byIndex4 <;> simp [dir]
  have hn (x : R) : ∀ t, dir t (-2*x) = -2*dir t x := by apply byIndex4 <;> simp [dir]
  revert i j
  apply byIndex4
  all_goals apply byIndex4
  all_goals first | exact hz r | exact hp _ r | exact hn _ r

theorem dir_gamma (g : Form) (r i j k : Idx) :
    dir r (gamma g i j k) =
      dir r (dir i (g j k)) + dir r (dir j (g i k)) - dir r (dir k (g i j)) -
      bracket (fun l => dir r (g i l)) j k + bracket (fun l => dir r (g j l)) k i +
      bracket (fun l => dir r (g k l)) i j := by
  rw [← dir_bracket,← dir_bracket,← dir_bracket]
  have ha (x y : R) : ∀ t, dir t (x+y) = dir t x + dir t y := by apply byIndex4 <;> simp [dir]
  have hs (x y : R) : ∀ t, dir t (x-y) = dir t x - dir t y := by apply byIndex4 <;> simp [dir]
  simp only [gamma,ha,hs]

variable {g : ℕ → Form} {a : Form}

theorem TwoJet.symbols (h : TwoJet ht q g a) (i j k : Idx) :
    Converges ht q (fun n => gamma (g n) i j k) (gamma a i j k) := by
  have hb (l r s : Idx) := Converges.brackets (f:=fun n => g n l) (a:=a l) (h.val l) r s
  exact (((((h.one i j k).add (h.one j i k)).sub (h.one k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.dsymbols (h : TwoJet ht q g a) (r i j k : Idx) :
    Converges ht q (fun n => dir r (gamma (g n) i j k)) (dir r (gamma a i j k)) := by
  have hb (l u s : Idx) := Converges.brackets (f:=fun n v => dir r (g n l v))
    (a:=fun v => dir r (a l v)) (h.one r l) u s
  simp only [dir_gamma]
  exact (((((h.two r i j k).add (h.two r j i k)).sub (h.two r k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.derivativePart (h : TwoJet ht q g a) (i j k l : Idx) :
    Converges ht q (fun n => linear (g n) i j k l) (linear a i j k l) :=
  ((h.dsymbols i j l k).sub (h.dsymbols j i l k)).sub
    (Converges.brackets (f:=fun n m => gamma (g n) m l k) (a:=fun m => gamma a m l k)
      (fun m => h.symbols m l k) i j)

theorem TwoJet.packet (h : TwoJet ht q g a) :
    Tendsto (fun z : ℕ × Label => read ht z.2 (g z.1))
      (atTop ×ˢ 𝓝 q) (𝓝 (read ht q a)) := by
  unfold read
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.val i j
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => h.symbols i j k
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => h.derivativePart i j k l
end Twisted.Pass

/-! Differentiate the actual path of metric and plane at each parameter.
When the line jets converge, the quadratic coefficients converge even
without uniform control of any third derivative. -/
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

/-! Transfer of the fifteen samples from convergence of the underlying
metric components, their two directional jets, and the graph columns. -/
namespace Twisted.Pass
open Geo Geo.Koszul First9 Weighted Filter Topology Schedule Spin LabelExtension

variable {t : ℝ} (ht : regular t) (q : Label)
  (g h : ℕ → Form) (D : ℕ × Label → Columns)

def input (n : ℕ × Label) : Args :=
  ((read ht n.2 (g n.1), read ht n.2 (h n.1)), D n)

variable {g h D ht q} {N : Fin 3 → R} {v : schurSpace}

theorem input_limit (hg : TwoJet ht q g back)
    (hh : TwoJet ht q h (variation (physical width) N))
    (hc : Tendsto D (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v))) :
    Tendsto (input ht g h D) (atTop ×ˢ 𝓝 q) (𝓝 (refArgs ht q N v)) :=
  (hg.packet.prodMk_nhds hh.packet).prodMk_nhds hc

theorem coeff_limit (hg : TwoJet ht q g back)
    (hh : TwoJet ht q h (variation (physical width) N))
    (hc : Tendsto D (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v))) :
    Tendsto (fun z => coeff (input ht g h D z)) (atTop ×ˢ 𝓝 q)
      (𝓝 ((Graph.ref width ht q).poly v)) := by
  rw [← ref_coeff ht q N v]
  exact (coeff_cont (ref_good ht q N v)).tendsto.comp (input_limit hg hh hc)

theorem sample_limit {r : ℕ × Label → ℝ}
    (hg : TwoJet ht q g back)
    (hh : TwoJet ht q h (variation (physical width) N))
    (hc : Tendsto D (atTop ×ˢ 𝓝 q) (𝓝 (refCols t v)))
    (he : ∀ᶠ z in atTop ×ˢ 𝓝 q, r z = coeff (input ht g h D z)) :
    Tendsto (fun z : ℕ × Label => r z - Graph.sectionSample
      zero_lt_one (tol_pos z.1) ht z.2 v) (atTop ×ˢ 𝓝 q) (𝓝 0) := by
  have hl := (coeff_limit hg hh hc).congr' (he.mono fun _ h => h.symm)
  simpa only [sub_self] using hl.sub
    (Graph.reference_samples (fun _ : ℕ => zero_lt_one) tol_pos tol_limit ht q v)

end Twisted.Pass

namespace Twisted.Pass
open Atlas Weighted Filter Topology

theorem segment_two {f : ℝ → ℝ} {h L δ : ℝ} (hd : 0 < δ)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (t*h))
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |deriv (deriv f) (t*h) - L| ≤ δ) :
    |f h - f 0 - deriv f 0*h - L/2*h^2| ≤ δ*h^2 := by
  let a (t : ℝ) := deriv f (t*h)-deriv f 0-L*t*h
  let b (t : ℝ) := f (t*h)-f 0-deriv f 0*(t*h)-L/2*(t*h)^2
  have ha (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt a ((deriv (deriv f) (t*h)-L)*h) t := by
    have hs : ContDiffAt ℝ 1 (deriv f) (t*h) :=
      ((hf t ht).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
    have hh := hasDerivAt_id' t
    convert ((((hs.differentiableAt le_rfl).hasDerivAt.comp t
      (hh.mul_const h)).sub_const (deriv f 0)).sub ((hh.const_mul L).mul_const h)) using 1
    poly_close
  have hab (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |a t| ≤ δ*|h| := by
    have he : a 0 = 0 := by simp [a]
    have hu := Motion.increment (F:=a) (D:=δ*|h|) (by positivity)
      (fun z hz => (ha z hz).differentiableAt) (fun z hz => by
        rw [(ha z hz).deriv,abs_mul]
        exact mul_le_mul_of_nonneg_right (hb z hz) (abs_nonneg _)) t ht
    rwa [he,sub_zero] at hu
  have ht (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt b (a t*h) t := by
    have hh := (hasDerivAt_id' t).mul_const h
    convert (((((hf t ht).differentiableAt (by norm_num)).hasDerivAt.comp t hh).sub_const
      (f 0)).sub (hh.const_mul (deriv f 0))).sub ((hh.pow 2).const_mul (L/2)) using 1
    unfold a
    poly_close
  have hr := Motion.increment (F:=b) (D:=δ*h^2) (by positivity)
    (fun z hz => (ht z hz).differentiableAt) (fun z hz => by
      rw [(ht z hz).deriv,abs_mul]
      exact (mul_le_mul_of_nonneg_right (hab z hz) (abs_nonneg h)).trans_eq
        (by rw [mul_assoc,← sq,sq_abs])) 1 ⟨zero_le_one,le_rfl⟩
  simpa [b] using hr

theorem moving_taylor {F : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) (0,0)) :
    Tendsto (fun s => (F s s - F s 0 - deriv (F s) 0 * s) / s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv (F 0)) 0/2)) := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => deriv (deriv (F z.1)) z.2) (0,0) :=
    (final_deriv_contDiffAt (m:=0) (final_deriv_contDiffAt (m:=1) (n:=2) hf le_rfl) le_rfl).continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := (hf.eventually (by simp)).and
    (hc.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ),
    self_mem_nhdsWithin] with s hs hn
  change s ≠ 0 at hn
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (s,t*s) ((0,0):ℝ×ℝ) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨hs,?_⟩
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt
      (by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 2 (F s) (t*s) :=
    ((hδ' (hp t ht)).1).comp (f:=fun x => (s,x)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have hh := segment_two (L:=deriv (deriv (F 0)) 0) (half_pos hε) h (fun t ht => by
    have he := (hδ' (hp t ht)).2
    rw [Real.dist_eq] at he
    exact he.le)
  rw [Real.dist_eq,div_sub' (pow_ne_zero 2 hn),abs_div,abs_of_pos (sq_pos_of_ne_zero hn)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
  simpa only [mul_comm (s^2)] using hh

theorem moving_limit {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) (0,0))
    (h₀ : Tendsto (fun s => F s 0 / s^2) (𝓝[≠] (0:ℝ)) (𝓝 a))
    (h₁ : Tendsto (fun s => deriv (F s) 0 / s) (𝓝[≠] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun s => F s s / s^2) (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv (F 0)) 0/2 + a + b)) := by
  apply (((moving_taylor hf).add h₀).add h₁).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  field_simp
  poly_close

open Geo Geo.Koszul Weighted Filter Topology
open ScaledBlocks (Vec)
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace

def Xcol (d : Args) (s : ℝ) := d.2.1.1 + s • d.2.2.1
def Ycol (d : Args) (s : ℝ) := d.2.1.2 + s • d.2.2.2
def path (d : Args) (t : ℝ) : Packet := d.1.1 + t • d.1.2
def raw (d : Args) (s t : ℝ) := wedgeSquare (Xcol d s) (Ycol d s) (curv (path d t))
def areaAlong (d : Args) (s : ℝ) := gram (path d s) (Xcol d s) (Ycol d s)

variable {d : Args}

theorem raw_smooth (hd : Good d) :
    ContDiffAt ℝ 2 (Function.uncurry (raw d)) (0,0) := by
  have hz : ContDiffAt ℝ 2 (fun r : ℝ×ℝ => path d r.2) (0,0) :=
    contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
  have hx : ContDiffAt ℝ 2 (fun r : ℝ×ℝ => Xcol d r.1) (0,0) :=
    contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)
  have hy : ContDiffAt ℝ 2 (fun r : ℝ×ℝ => Ycol d r.1) (0,0) :=
    contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)
  have hC := curv_smooth hz (by simpa only [path,zero_smul,add_zero] using hd.1)
  refine wedge_smooth hx hy (A:=fun r i j =>
    wedgeEval (Xcol d r.1) (Ycol d r.1) (curv (path d r.2) i j))
    (fun i j => wedge_smooth hx hy (A:=fun r => curv (path d r.2) i j) ?_)
  intro k l
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp hC i) j) k) l

theorem area_cont (d : Args) : ContinuousAt (areaAlong d) 0 := by
  have hz : ContDiffAt ℝ 2 (path d) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hx : ContDiffAt ℝ 2 (Xcol d) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hy : ContDiffAt ℝ 2 (Ycol d) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact (gram_smooth hz hx hy).continuousAt

theorem coeff_formula (hd : Good d) (ha : areaAlong d 0 = 1)
    {a b : ℝ}
    (h₀ : Tendsto (fun s => raw d s 0 / s^2) (𝓝[≠] (0:ℝ)) (𝓝 a))
    (h₁ : Tendsto (fun s => deriv (raw d s) 0 / s) (𝓝[≠] (0:ℝ)) (𝓝 b)) :
    coeff d = deriv (deriv (raw d 0)) 0 / 2 + a + b := by
  apply coeff_eq hd
  have hl : Tendsto (areaAlong d) (𝓝[≠] 0) (𝓝 1) := by
    rw [← ha]; exact (area_cont d).tendsto.mono_left nhdsWithin_le_nhds
  have hh := (moving_limit (raw_smooth hd) h₀ h₁).div hl one_ne_zero
  rw [div_one] at hh
  exact hh.congr' (Eventually.of_forall fun s =>
    div_right_comm (raw d s s) (s^2) (areaAlong d s))

end Twisted.Pass

namespace Twisted.Pass
open Weighted Filter Topology
open ScaledBlocks (Vec)

def offset (v : schurSpace) : Vec :=
  ![0,0,0,-v.val 2*v.val 4-v.val 1*v.val 0,0]

def graphA (v : schurSpace) (s : ℝ) : PureTrace.V := ![1,-s*v.val 2,s*v.val 1,0]
def graphB (v : schurSpace) (s : ℝ) : PureTrace.V := ![0,s*v.val 0,s*v.val 4,1]
def graphZ (v : schurSpace) (s : ℝ) := Weighted.wedge (graphA v s) (graphB v s)

theorem graph_wedge (v : schurSpace) (s : ℝ) :
    transverse (graphZ v s) = s • (v.val + s • offset v) ∧ graphZ v s 5 = 1 := by
  have h3 : v.val 3 = 0 := v.property
  constructor
  · funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    fin_cases i <;> simp [transverse,graphZ,Weighted.wedge,PureTrace.normalMinor,
      PureTrace.baseMinor,graphA,graphB,offset,h3]; poly_close
  · simp [graphZ,Weighted.wedge,graphA,graphB]

theorem graph_zero (B : Quadratic) (v : schurSpace) :
    Tendsto (fun s => B (transverse (graphZ v s)) (transverse (graphZ v s)) / s^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (B v.val v.val)) := by
  let d := offset v
  let f := fun s : ℝ => B v.val v.val + s * B v.val d + s * (B d v.val + s * B d d)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = B v.val v.val := by simp [f]
  rw [← he]
  refine ((hc.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  simp only [f,d,(graph_wedge v s).1,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul]
  field_simp
  poly_close

theorem graph_first (H : Six → Six → ℝ) (hz : H 5 5 = 0) (v : schurSpace) :
    Tendsto (fun s => Weighted.form H (graphZ v s) / s)
      (𝓝[≠] (0:ℝ)) (𝓝 (2 * mixedRow H v.val)) := by
  let a := fun s : ℝ => v.val + s • offset v
  let f := fun s : ℝ => s * (∑ i : Fin 5, ∑ j : Fin 5,
    H i.castSucc j.castSucc * a s i * a s j) + 2 * mixedRow H (a s)
  have hc : Continuous f := by
    simp only [f,a,map_add,map_smul,smul_eq_mul,Pi.add_apply,Pi.smul_apply]
    fun_prop
  have he : f 0 = 2 * mixedRow H v.val := by simp [f,a]
  rw [← he]
  refine ((hc.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  rw [split_identity,(graph_wedge v s).1,(graph_wedge v s).2,hz,eq_div_iff hs]
  simp only [f,a,map_smul,smul_eq_mul,Pi.smul_apply]
  have eq : (∑ i : Fin 5, ∑ j : Fin 5,
      H i.castSucc j.castSucc * (s * a s i) * (s * a s j)) =
      s^2 * (∑ i : Fin 5, ∑ j : Fin 5, H i.castSucc j.castSucc * a s i * a s j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    poly_close
  unfold a at eq
  rw [eq]
  poly_close

open Geo Geo.Koszul Weighted Filter Topology
open ScaledBlocks (Vec)

open Geo.Koszul (PointVec wedgeSquare)

structure ReadMatrix (p : Probe) (m h : Packet) (L : PointVec →ₗ[ℝ] PureTrace.V) : Prop where
  invertible : (Matrix.of m.1).det ≠ 0
  metric : ∀ u v, inner m u v = PureTrace.dot (L u) (L v)
  background : ∀ u v, wedgeSquare u v (curv m) =
    p.B (transverse (wedge (L u) (L v))) (transverse (wedge (L u) (L v)))
  first : ∀ u v, deriv (fun s : ℝ => wedgeSquare u v (curv (m + s • h))) 0 =
    form p.H (wedge (L u) (L v))
  fixed : ∀ u v, L u = ![1,0,0,0] → L v = ![0,0,0,1] →
    deriv (deriv (fun s : ℝ => wedgeSquare u v (curv (m + s • h)))) 0 / 2 = p.fixed
  stationary : p.H 5 5 = 0

def follows (L : PointVec →ₗ[ℝ] PureTrace.V) (D : Columns) (v : schurSpace) :=
  L D.1.1 = ![1,0,0,0] ∧ L D.1.2 = ![0,0,0,1] ∧
  L D.2.1 = ![0,-v.val 2,v.val 1,0] ∧ L D.2.2 = ![0,v.val 0,v.val 4,0]

theorem ReadMatrix.coefficient {p : Probe} {L : PointVec →ₗ[ℝ] PureTrace.V}
    {d : Args} {v : schurSpace} (h : ReadMatrix p d.1.1 d.1.2 L)
    (hc : follows L d.2 v) : coeff d = FamCollar.graphPolynomial p v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  have hx (s : ℝ) : L (Xcol d s) = graphA v s := by
    rw [Xcol,map_add,map_smul,h₁,h₃]
    funext i
    fin_cases i <;> simp [graphA]
  have hy (s : ℝ) : L (Ycol d s) = graphB v s := by
    rw [Ycol,map_add,map_smul,h₂,h₄]
    funext i
    fin_cases i <;> simp [graphB]
  have hm : gram d.1.1 d.2.1.1 d.2.1.2 = 1 := by
    simp [gram,h.metric,h₁,h₂,PureTrace.dot]
  have hg : Good d := ⟨h.invertible,hm.trans_ne one_ne_zero⟩
  have ha : areaAlong d 0 = 1 := by simpa [areaAlong,path,Xcol,Ycol] using hm
  have h₀ (s : ℝ) : raw d s 0 =
      p.B (transverse (graphZ v s)) (transverse (graphZ v s)) := by
    rw [raw,path,zero_smul,add_zero,h.background,hx,hy]; rfl
  have h' (s : ℝ) : deriv (raw d s) 0 = form p.H (graphZ v s) := by
    have hh := h.first (Xcol d s) (Ycol d s)
    rw [hx,hy] at hh
    exact hh
  have hf : deriv (deriv (raw d 0)) 0 / 2 = p.fixed := by
    apply h.fixed (Xcol d 0) (Ycol d 0)
    · simp [Xcol,h₁]
    · simp [Ycol,h₂]
  refine (coeff_formula (a:=p.B v.val v.val) (b:=2*mixedRow p.H v.val) hg ha ?_ ?_).trans ?_
  · simp_rw [h₀]
    exact graph_zero _ _
  · simp_rw [h']
    exact graph_first _ h.stationary _
  · rw [hf]; rfl

end Twisted.Pass

/-! The right pole of the reference construction uses the translation
    by π/4. Convergence of the original angular gauge factors to the
    identity gives this translated limit for the radial correction. -/
namespace Twisted.Glide
open End8 Return7 Return7.Jets Filter Topology
open scoped ContDiff

variable {a : ℝ}

theorem spatial_round_P (ha : 0 < a) {P : Atlas.X → Atlas.X}
    (hP : ∀ q : Label, P q.val = (First9.P q).val) (t : ℝ) (q : Label) :
    spatialRadial ha 0 (fun _ => 0) (fun _ => 0) P (t,q.val) =
      Kernel9.kTT minus First9.Fp t q := by
  have hr := round_plus id continuous_id (fun _ _ => rfl)
  have hR := (round_slice ha).pExt_eq roundReturn (R := id) (P := id)
    (fun _ => contDiff_id) (fun _ => rfl) continuous_id (fun _ _ => rfl) (First9.P q)
  rw [hr] at hR
  have hp (f : Label → ℝ) :
      Kernel9.primitive (fun r => f (First9.P r)) = fun r => Kernel9.primitive f (First9.P r) := by
    have hc (u : ℝ) (r : Label) : First9.P (Hopf.spin u r) = Hopf.spin u (First9.P r) := by
      rw [First9.P,First9.P,← Hopf.spin_add,add_comm,Hopf.spin_add]
    funext r; simp only [Kernel9.primitive,hc]
  have hp' : Kernel9.U First9.Fp = fun r => Kernel9.U plus (First9.P r) := by
    unfold Kernel9.U First9.Fp
    rw [hp,hp]
  unfold spatialRadial radialFamily
  rw [left_round ha (fun _ => rfl),Kernel9.kTT,hp']
  simp only [Family.rightExt,hP,Real.cos_zero,Real.sin_zero,one_mul,neg_zero,zero_mul,
    add_zero,hR,id_eq]

def translateQuarter (a p : ℝ) (x : Atlas.X) := ambient a (Real.pi/4) p x

theorem translateQuarter_zero (a : ℝ) (q : Label) :
    translateQuarter a 0 q.val = (First9.P q).val :=
  (ambient_val a _ _ _).trans (congrArg Subtype.val (round_flow _ _ _))

end Twisted.Glide

/-! The second tangent functor at a moving point and two moving vectors.
The hypothesis on the iterated derivatives below is required only along
the chosen base points, which may be constrained to the unit sphere. -/
namespace Twisted.Pass
open Return7.Jets Filter Topology
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : X → Y} {g : Y → Z} {h : X → Z}

theorem formula (hf : ContDiff ℝ 2 f) (z : J X) :
    jet f z = ((f z.1.1,fderiv ℝ f z.1.1 z.1.2),
      (fderiv ℝ f z.1.1 z.2.1,
       fderiv ℝ f z.1.1 z.2.2 + fderiv ℝ (fderiv ℝ f) z.1.1 z.2.1 z.1.2)) := by
  have hc := (hf.differentiable (by norm_num) z.1.1).hasFDerivAt.comp z.1 (hasFDerivAt_fst)
  have hd := ((hf.fderiv_right (m:=1) (by norm_num)).differentiable le_rfl
    z.1.1).hasFDerivAt.comp z.1 hasFDerivAt_fst
  have ht := hc.prodMk (hd.clm_apply hasFDerivAt_snd)
  have he : fderiv ℝ (tan f) z.1 = _ := ht.fderiv
  rw [jet,tan,he]
  rfl

variable {I : Type*} {l : Filter I} {F : I → X → Y} {G : I → Y → Z} {H : I → X → Z}
  {z : I → J X} {q : J X}

structure Moves (l : Filter I) (z : I → J X) (q : J X)
    (F : I → X → Y) (f : X → Y) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (F i)
  limit : ContDiff ℝ 2 f
  tends : Tendsto (fun i => jet (F i) (z i)) l (𝓝 (jet f q))

theorem moves_of_derivatives (hz : Tendsto z l (𝓝 q))
    (hF : ∀ i, ContDiff ℝ 2 (F i)) (hf : ContDiff ℝ 2 f)
    (hd : ∀ n : ℕ, n ≤ 2 → Tendsto
      (fun i => iteratedFDeriv ℝ n (F i) (z i).1.1) l (𝓝 (iteratedFDeriv ℝ n f q.1.1))) :
    Moves l z q F f := by
  refine ⟨hF,hf,?_⟩
  simp only [formula (hF _),formula hf]
  have hv := (hd 0 (by decide)).eval_const 0
  simp only [iteratedFDeriv_zero_apply] at hv
  have one {w : I → X} {r : X} (h : Tendsto w l (𝓝 r)) :
      Tendsto (fun i => fderiv ℝ (F i) (z i).1.1 (w i)) l (𝓝 (fderiv ℝ f q.1.1 r)) := by
    have he : Tendsto (fun i (_ : Fin 1) => w i) l (𝓝 (fun _ => r)) :=
      tendsto_pi_nhds.mpr (fun _ => h)
    simpa only [iteratedFDeriv_one_apply] using (hd 1 (by decide)).eval he
  have hw : Tendsto (fun i => ![(z i).2.1,(z i).1.2]) l (𝓝 ![q.2.1,q.1.2]) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact hz.snd_nhds.fst_nhds
    · exact hz.fst_nhds.snd_nhds
  have h₂ := (hd 2 (by decide)).eval hw
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h₂
  exact (hv.prodMk_nhds (one hz.fst_nhds.snd_nhds)).prodMk_nhds
    ((one hz.snd_nhds.fst_nhds).prodMk_nhds ((one hz.snd_nhds.snd_nhds).add h₂))

theorem moves_fixed (hz : Tendsto z l (𝓝 q)) (hf : ContDiff ℝ 2 f) :
    Moves l z q (fun _ => f) f :=
  ⟨fun _ => hf,hf,((jet_continuous hf).tendsto q).comp hz⟩

theorem moves_const {c : I → Y} {b : Y} (hc : Tendsto c l (𝓝 b)) :
    Moves l z q (fun i (_ : X) => c i) (fun _ => b) := by
  refine ⟨fun _ => contDiff_const, contDiff_const,?_⟩
  simp only [jet_const]
  exact (hc.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

theorem Moves.prod (hf : Moves l z q F f) (hh : Moves l z q H h) :
    Moves l z q (fun i x => (F i x,H i x)) (fun x => (f x,h x)) := by
  refine ⟨fun i => (hf.smooth i).prodMk (hh.smooth i),hf.limit.prodMk hh.limit,?_⟩
  simp only [jet_prod (hf.smooth _) (hh.smooth _),jet_prod hf.limit hh.limit]
  exact (join_continuous.tendsto _).comp (hf.tends.prodMk_nhds hh.tends)

theorem Moves.comp (hg : Moves l (fun i => jet (F i) (z i)) (jet f q) G g)
    (hf : Moves l z q F f) :
    Moves l z q (fun i => G i ∘ F i) (g ∘ f) := by
  refine ⟨fun i => (hg.smooth i).comp (hf.smooth i),hg.limit.comp hf.limit,?_⟩
  simp only [jet_comp (hg.smooth _) (hf.smooth _),jet_comp hg.limit hf.limit]
  exact hg.tends

theorem Moves.map (hf : Moves l z q F f) (hg : ContDiff ℝ 2 g) :
    Moves l z q (fun i => g ∘ F i) (g ∘ f) :=
  (moves_fixed hf.tends hg).comp hf

end Twisted.Pass

/-! Spatial jet convergence of the actual normal angles and finite
contact shift at moving spin labels. The normal shell restores global
smoothness of the extensions. Its germ is one on the whole unit sphere. -/
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
section
theorem shell_germ (q : Label) : ∀ᶠ x in 𝓝 q.val, shell (square x) = 1 := by
  have h : square q.val = 1 := q.property
  have hl := ((square_smooth 0).continuous.tendsto q.val)
  rw [h] at hl
  exact (hl.eventually (Metric.closedBall_mem_nhds (1:ℝ) shell.rIn_pos)).mono
    (fun _ he => shell.one_of_mem_closedBall he)

def projection := labelExt (fun _ => Equiv.refl Label) 1

theorem projection_eq (q : Label) : projection q.val = q.val := labelExt_eq _ _ _

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop}
  (Y : Adaptive u ρ B Q)

def contact (n : ℕ) (s : ℝ) : Atlas.X → Atlas.X :=
  labelExt (fun _ => (Y.x n).change s 0) 1

theorem contact_eq (n : ℕ) (s : ℝ) (q : Label) :
    contact Y n s q.val = ((Y.x n).G s q).val := by
  rw [contact,labelExt_eq]
  change (flow (u^2) (amplitude n) 0 _).val = _
  rw [start]

theorem contact_zero (n : ℕ) : contact Y n 0 = projection := by
  have he : (Y.x n).change 0 0 = Equiv.refl Label :=
    Equiv.ext fun q => (Y.x n).shift_start q
  simp only [contact,he,projection]

theorem contact_germ (n : ℕ) (s : ℝ) (q : Label) :
    contact Y n s =ᶠ[𝓝 q.val] extend (Y.x n).G s := by
  filter_upwards [shell_germ q] with x hx
  rw [contact,labelExt,hx,one_smul]
  simp only [forwardValue,extend,project,onSphere,add_sub_cancel_right]
  split
  · change (flow (u^2) (amplitude n) 0 _).val = _
    rw [start]
  · rfl

theorem contact_smooth (n : ℕ) (s : ℝ) (j : ℕ) : ContDiff ℝ j (contact Y n s) :=
  labelExt_smooth ((Y.x n).change_smooth
    (r:=fun _ => s) (s:=fun _ => 0) contDiff_const contDiff_const).1
    (t:=1) ⟨zero_lt_one,by linarith [Real.pi_gt_three]⟩ j

def angles (n : ℕ) (x : Atlas.X) : Atlas.X :=
  ![(Y.x n).normShift .minus (Y.τ n) x,(Y.x n).normShift .plus (Y.τ n) x,0,0]

theorem angles_germ (n : ℕ) (q : Label) :
    angles Y n =ᶠ[𝓝 q.val]
      Normal.pair (initialSetup n Y.hu Y.hρ Y.hs Y.hd) (Y.τ n) := by
  filter_upwards [shell_germ q] with x hx
  simp only [angles,Plan.normShift,Normal.ambient,Normal.pair,hx,one_mul]

theorem angles_smooth (n j : ℕ) : ContDiff ℝ j (angles Y n) := by
  have hs := Normal.ambient_smooth (initialSetup n Y.hu Y.hρ Y.hs Y.hd)
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp only [angles] <;>
    first | exact hs .minus (Adaptive.Active.bound Y n) j |
      exact hs .plus (Adaptive.Active.bound Y n) j | exact contDiff_const

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Atlas.X} {p : J Atlas.X}
  (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
  (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val)

include hN hz hs in
theorem contact_moves :
    Moves l z p (fun i => contact Y (N i) (1/(Y.x (N i)).L)) projection := by
  have h0 : ContDiff ℝ 2 projection := by
    rw [← contact_zero Y 0]
    exact contact_smooth Y 0 0 2
  refine moves_of_derivatives hz (fun _ => contact_smooth Y _ _ 2) h0 ?_
  intro k hk
  apply tendsto_of_tendsto_of_dist
    (((h0.continuous_iteratedFDeriv (m:=k) (by exact_mod_cast hk)).tendsto _).comp
      hz.fst_nhds.fst_nhds)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 2 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  simp only [Function.comp_apply,hq,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [dist_comm,← contact_zero Y (N i),((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds,
    ((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.2.1 k hk q

include hN hz hs in
theorem angles_moves :
    Moves l z p (fun i => angles Y (N i)) (fun _ => 0) := by
  refine moves_of_derivatives hz (fun _ => angles_smooth Y _ 2) contDiff_const ?_
  intro k hk
  have heq : iteratedFDeriv ℝ k (fun _ : Atlas.X => (0:Atlas.X)) p.1.1 = 0 := by
    cases k <;> simp
  rw [heq]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 2 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  rw [dist_zero_right,hq,((angles_germ Y (N i) q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.1 k hk q

include hN hz hs in
theorem shift_moves (i : Side) :
    Moves l z p (fun j => (Y.x (N j)).normShift i (Y.τ (N j))) (fun _ => 0) := by
  have h := angles_moves Y hN hz hs
  cases i
  · exact h.map (g:=fun x : Atlas.X => x 0) (contDiff_apply ℝ ℝ 0)
  · exact h.map (g:=fun x : Atlas.X => x 1) (contDiff_apply ℝ ℝ 1)
end

/-! The TT entry of the actual chosen first variation, including the
contact shift and both normal angles. The quarter translation is part of
the right map, also in the limiting extension. -/

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def rightMap (n : ℕ) := translateQuarter (u^2) (amplitude n) ∘ contact Y n (1/(Y.x n).L)
def rightBase (a : ℝ) := translateQuarter a 0 ∘ projection

theorem rightMap_eq (n : ℕ) (q : Label) :
    rightMap Y n q.val = ((Y.x n).glue 2 q).val := by
  rw [rightMap,Function.comp_apply,contact_eq,(Y.x n).glue_right le_rfl]
  exact ambient_val _ _ _ _

theorem rightBase_eq (a : ℝ) (q : Label) :
    rightBase a q.val = (First9.P q).val := by
  rw [rightBase,Function.comp_apply,projection_eq,translateQuarter_zero]

def radial (n : ℕ) :=
  spatialRadial (sq_pos_of_pos Y.hu) (amplitude n)
    ((Y.x n).normShift .minus (Y.τ n)) ((Y.x n).normShift .plus (Y.τ n)) (rightMap Y n)

def radialBase {a : ℝ} (ha : 0 < a) :=
  spatialRadial ha 0 (fun _ => 0) (fun _ => 0) (rightBase a)

theorem radialBase_eq {a : ℝ} (ha : 0 < a) (t : ℝ) (q : Label) :
    radialBase ha (t,q.val) = Kernel9.kTT End8.minus First9.Fp t q :=
  spatial_round_P ha (rightBase_eq a) t q

variable {Y} (e : Y.Active)

theorem first_TT (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) :
    (e.chart n).pull (e.first n) (e.chart n).T (e.chart n).T t q = radial Y n (t,q.val) := by
  have ha := sq_pos_of_pos Y.hu
  have he := ((Y.x n).tiltData (Adaptive.Active.bound Y n)).first_entries ha (e.diffeo n).1
    (e.diffeo n).2 (returns ha (Glide.large n))
    ((Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus))
  have h := (Mix.augmented ha (amplitude n) (e.diffeo n).1 (e.diffeo n).2 he).tt t q ht
  refine h.trans ?_
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact (radial_eval ha (returns ha (Glide.large n))
    (l := fun q => G.l q.val) (r := fun q => G.r q.val)
    (Q:=G.Q) (α := fun x => G.l x.2) (β := fun x => G.r x.2) (P:=fun x => rightMap Y n x.2)
    G.leftInv (fun _ => rfl) G.rightInv (fun _ => rfl)
    G.commutes (rightMap_eq Y n) t q).symm

variable (Y)
variable {I : Type*} {l : Filter I} {N : I → ℕ}
  (hN : Tendsto N l atTop)

include hN in
theorem right_moves {z : I → J Atlas.X} {p : J Atlas.X}
    (hz : Tendsto z l (𝓝 p)) (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val) :
    Moves l z p (fun i => rightMap Y (N i)) (rightBase (u^2)) := by
  have h : ContDiff ℝ 2 (fun z : Return7.E => translateQuarter (u^2) z.1 z.2) :=
    (flow_smooth (sq_pos_of_pos Y.hu) 2).comp
      (f := fun z => (Real.pi/4,z)) (contDiff_const.prodMk contDiff_id)
  have hG := contact_moves Y hN hz hs
  exact ((moves_const (decays.comp hN)).prod hG).map h

include hN in
theorem radial_moves {z : I → J Return7.E} {p : J Return7.E}
    (hz : Tendsto z l (𝓝 p)) (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val) :
    Moves l z p (fun i => radial Y (N i)) (radialBase (sq_pos_of_pos Y.hu)) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Return7.E → Atlas.X) from contDiff_snd)
  have hy := (right_moves Y hN hx.tends hs).comp hx
  have hs' : ∀ i, ∃ q : Label, (jet (rightMap Y (N i) ∘ Prod.snd) (z i)).1.1 = q.val := by
    intro i
    obtain ⟨q,hq⟩ := hs i
    refine ⟨(Y.x (N i)).glue 2 q,?_⟩
    change rightMap Y (N i) (z i).1.1.2 = _
    rw [hq,rightMap_eq]
  have hl := (shift_moves Y hN hx.tends hs .minus).comp hx
  have hr := (shift_moves Y hN hy.tends hs' .plus).comp hy
  have hw := moves_fixed hz (show ContDiff ℝ 2 (id : Return7.E → Return7.E) from contDiff_id)
  exact ((moves_const (decays.comp hN)).prod (hw.prod (hy.prod (hl.prod hr)))).map
    (evalRadial_smooth (sq_pos_of_pos Y.hu))
end Twisted.Pass

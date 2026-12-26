import FamPassOrdinaryProbe

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-! The flat entry of the actual first-variation array vanishes: the chosen
kernel solves the linearized leaf equation, and the background leaf is flat.
The right signed permutation preserves this entry. -/
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Filter Topology

theorem stationary_raw {g h : Atlas.Tensor} {c : Chart} {x u v : X}
    (hu : areaSquared g c x u v ≠ 0)
    (h₀ : frameSection g h 0 c (x,u,v) 0 = 0)
    (h₁ : HasDerivAt (frameSection g h 0 c (x,u,v)) 0 0) :
    deriv (fun s => raw (Atlas.family g h 0 s) c x u v) 0 = 0 := by
  let J := fun s => areaSquared (Atlas.family g h 0 s) c x u v
  let K := frameSection g h 0 c (x,u,v)
  have hJ : ContDiffAt ℝ 1 J 0 := by
    simp only [J,areaSquared,eval_family]
    fun_prop
  have hj : J 0 ≠ 0 := by simpa only [J, Atlas.family_at_zero] using hu
  have he : (fun s => raw (Atlas.family g h 0 s) c x u v) =ᶠ[𝓝 0] fun s => K s * J s := by
    filter_upwards [hJ.continuousAt.eventually_ne hj] with s hs
    exact (div_mul_cancel₀ _ hs).symm
  have hd := h₁.fun_mul (hJ.differentiableAt le_rfl).hasDerivAt
  rw [he.deriv_eq,hd.deriv,h₀,zero_mul,zero_mul,add_zero]

end Twisted.PacketChart

namespace Twisted.Actual
open Atlas PacketChart Schedule Spin Weighted Pass Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "c₀" => (Cylinder.chart (e.chart n) t q)
local notation "x₀" => (Cylinder.point (e.chart n) t q)
local notation "T₀" => (Cylinder.T (e.chart n) t q)
local notation "X₀" => (Cylinder.X (e.chart n) t q)
local notation "p₀" => (probe e he hr n (t,q.val))

theorem vertical_form (H : Weighted.Six → Weighted.Six → ℝ) :
    Weighted.form H (wedge ![1,0,0,0] ![0,0,0,1]) = H 5 5 := by
  simp [Weighted.form,Weighted.Six,Fin.sum_univ_succ,wedge,PureTrace.normalMinor,
    PureTrace.baseMinor]

include ht he hr in
theorem raw_stationary :
    deriv (fun s => PacketChart.raw (Atlas.family g₀ g₁ 0 s) c₀ x₀ T₀ X₀) 0 = 0 := by
  have ha := sq_pos_of_pos Y.hu
  have hf := (e.diffeo n).1
  have hi := (e.diffeo n).2
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  have hg := e.background_metric n (he n) (hr n)
  have H := LeafChart.leaves ha hf hi G (ε n) (r n) ht q hg
  have hu : areaSquared g₀ c₀ x₀ T₀ X₀ = 1 := by
    change areaSquared (Metric10.metric G (e.A n) (ε n) (r n))
      (Cylinder.chart (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.point (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.T (Glide.cylinder ha (Glide.amplitude n) hf hi) t q)
      (Cylinder.X (Glide.cylinder ha (Glide.amplitude n) hf hi) t q) = _
    rw [areaSquared,Metric10.T_dual ha G hf hi _ _ ht,Metric10.X_dual ha G hf hi _ _ ht,
      Metric10.T_dual ha G hf hi _ _ ht,Glide.readT ha _ hf hi ht,Glide.readX ha _ hf hi ht]
    simp [Glide.alpha_field ha]
  apply stationary_raw (hu.trans_ne one_ne_zero)
  · have hz := H.2.1
    simp only [frameSection,Atlas.family_at_zero] at hz ⊢
    exact hz
  · exact (H.2.2 g₁ (e.variation n)).congr_deriv (e.kernel n t q ht)

include ht ho in
theorem stationary : (p₀).H 5 5 = 0 := by
  obtain ⟨a,b,h₁,h₂,hg⟩ := actual_packet e he hr n ht q (SamePoint.refl _ _) T₀ X₀
  obtain ⟨hu,hv⟩ := basis_axes e n ht q ε r
  rw [hu] at h₁
  rw [hv] at h₂
  have h := first_six e he hr n ht q ho a b
  rw [h₁,h₂,vertical_form,hg.deriv_eq,raw_stationary e he hr n ht q] at h
  exact h.symm

include ht ho in
theorem stationary_side (i : Bool) : (Probe.side i p₀).H 5 5 = 0 := by
  have h := stationary e he hr n ht q ho
  cases i
  · exact h
  · simpa [Probe.side,Probe.right,Probe.idx,Probe.sign] using h

theorem stationary_eventual :
    ∀ᶠ j in atTop, ∀ s, regular s → ∀ y : Label, ∀ i : Bool,
      (Probe.side i (probe e he hr j (s,y.val))).H 5 5 = 0 := by
  filter_upwards [oriented_eventual Y] with j hj s hs y i
  exact stationary_side e he hr j hs y (hj _ _) i

end Twisted.Actual

namespace Twisted.Actual
open Schedule Spin Weighted Pass Filter Topology
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (ho : OrientedAt Y n t q)
local notation "p₀" => (probe e he hr n (t,q.val))

end Twisted.Actual

namespace Twisted.Schedule.Spin.Adaptive.Active
open Pass Actual Filter Topology Weighted
variable {u ρ κ C R : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ (R + ceilingLoss κ C) Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)

end Twisted.Schedule.Spin.Adaptive.Active

namespace Twisted.Inward
open Weighted Filter Topology
open ScaledBlocks (Vec)
open Geo.Koszul (Idx PointVec minor wedgeEval wedgeSquare)
open Metric10.CoreRow (lead tail)
open Pass Schedule Spin LabelExtension

open Actual Atlas PacketChart Hopf.AngularCharts

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active) {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    {c : Chart} {x : X}
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x)
    (ho : OrientedAt Y n t q)
local notation "g₀" => (e.background n (ε n) (r n))
local notation "g₁" => (e.first n)
local notation "C" => (e.basis n (ε n) (r n) c x)
local notation "S" => (six e he hr n (t,q.val))

open TiltBound (depth)
open EndFrame (Ready E pole strip)
open Metric10 (coeff_pos fs_pos)
open Background (fSquared)
open Twisted.Profile (dot)
open Atlas.Moving
open Atlas.Moving.Radial (lengths)
variable (j : Bool) (h : Ready Y n) (hx : strip j c x)
local notation "D" => (diagScale (Real.sqrt (fSquared (depth j t)))
     (Real.sqrt (Metric10.coeff (ε n) (r n) (depth j t))))
local notation "T" => (E e n j c)
local notation "P" => (pole e n j c)
local notation "U" => (rotated j (S 0))

local notation "b₀" => (fun y => Metric10.coeff (ε n) (r n) (Prod.fst (P y)))
local notation "F₀" => (fun y => fSquared (Prod.fst (P y)))
local notation "G₀" => (lengths F₀ b₀)
local notation "p₀" => (Actual.probe e he hr n (t,q.val))
local notation "z₀" => (depth j t)
local notation "w₁" => (FamCollar.weight (ε n) (r n) z₀)
local notation "χ₁" => (FamCollar.χ (ε n) (r n))

local notation "N" => (Probe.side j p₀)
local notation "ℛ" => (Radial.radial g₀ g₁ c T x)

local notation "b₁" => (Metric10.coeff (ε n) (r n) z₀)
include hp ht h hx in
theorem radial44 :
    deriv (ℛ 2 2) 0 / b₁ = (N).H 4 4 := by
  have hb : 0 < b₁ := by
    have ht' := EndFrame.pole_regular e n j c hx.1
    rw [EndFrame.pole_read e n j c ht q hp] at ht'
    exact coeff_pos _ _ ht'
  have ha := slopes e he hr n ht q hp j h hx 4 4
  change deriv (ℛ 2 2) 0 = _ at ha
  rw [ha,div_eq_iff hb.ne']
  simp [prod,diagScale,lead,tail,mul_assoc,Real.mul_self_sqrt hb.le]

include hp ht h hx in
theorem radial45 :
    deriv (ℛ 2 3) 0 / Real.sqrt b₁ = (N).H 4 5 ∧
    deriv (ℛ 3 2) 0 / Real.sqrt b₁ = (N).H 5 4 := by
  have hb : 0 < b₁ := by
    have ht' := EndFrame.pole_regular e n j c hx.1
    rw [EndFrame.pole_read e n j c ht q hp] at ht'
    exact coeff_pos _ _ ht'
  have ha := slopes e he hr n ht q hp j h hx 4 5
  have hd := slopes e he hr n ht q hp j h hx 5 4
  change deriv (ℛ 2 3) 0 = _ at ha
  change deriv (ℛ 3 2) 0 = _ at hd
  rw [ha,hd,div_eq_iff (Real.sqrt_pos.mpr hb).ne',div_eq_iff (Real.sqrt_pos.mpr hb).ne']
  simp [prod,diagScale,lead,tail]

def Axial (M R x w : ℝ) (p : Probe) : Prop :=
  (∀ i k : Weighted.Six, 4 ≤ i.val → 4 ≤ k.val → |p.H i k| ≤ M*x^3*w) ∧
  |p.fixed| ≤ R

include hp ht h hx in
theorem from_radial {M R : ℝ} (hm : 0 ≤ M) (hw : 0 ≤ w₁)
    (hrb : EndFrame.RadialBounds M R (ε n) (r n) z₀ g₀ g₁ c T x) :
    Axial M R z₀ w₁ N := by
  obtain ⟨a,b,d,_,f⟩ := hrb
  obtain ⟨u,v⟩ := radial45 e he hr n ht q hp j h hx
  rw [radial44 e he hr n ht q hp j h hx,← mul_assoc] at a
  rw [u,← mul_assoc] at b
  rw [v,← mul_assoc] at d
  rw [fixed e he hr n ht q hp j h hx] at f
  have hz : 0 < z₀ := by cases j;exact ht.1;exact sub_pos.mpr ht.2
  have h₅ : (N).H 5 5 = 0 := Actual.stationary_side e he hr n ht q (h.orient _ _) j
  refine ⟨?_,?_⟩
  · intro i k hi hk
    have li : i = 4 ∨ i = 5 := by simp only [Fin.ext_iff]; omega
    have lk : k = 4 ∨ k = 5 := by simp only [Fin.ext_iff]; omega
    rcases li with rfl|rfl <;> rcases lk with rfl|rfl
    · exact a
    · exact b
    · exact d
    · rw [h₅,abs_zero]; positivity
  · cases j <;> exact f

end Twisted.Inward

/-! Convergence of directional jets with the radial coordinate and the
angular coordinate both moving. The cylinder is open in the radial variable. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Return7.Jets Geo Geo.Koszul Kernel9 Filter Topology
abbrev Pt := {t : ℝ // regular t} × Label
def loc (p : Pt) : Domain := (p.1.val,p.2.val)
theorem loc_cont : Continuous loc :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
variable (p : Pt)

theorem locations : Tendsto (fun z : ℕ × Pt => loc z.2) (atTop ×ˢ 𝓝 p) (𝓝 (loc p)) :=
  (loc_cont.tendsto p).comp tendsto_snd

theorem moving_tangent (i r : Idx) :
    Tendsto (fun z : ℕ × Pt => tangentAt i r (loc z.2))
      (atTop ×ˢ 𝓝 p) (𝓝 (tangentAt i r (loc p))) :=
  ((tangentAt_cont i r).tendsto _).comp (locations p)

def Converges (g : ℕ → R) (a : R) :=
  Tendsto (fun z : ℕ × Pt => atR z.2.1.2 z.2.2 (g z.1)) (atTop ×ˢ 𝓝 p) (𝓝 (atR p.1.2 p.2 a))

structure TwoJet (g : ℕ → Form) (a : Form) : Prop where
  val : ∀ i j, Converges p (fun n => g n i j) (a i j)
  one : ∀ r i j, Converges p (fun n => dir r (g n i j)) (dir r (a i j))
  two : ∀ r u i j, Converges p (fun n => dir r (dir u (g n i j))) (dir r (dir u (a i j)))

variable {p}

theorem Converges.add {f g : ℕ → R} {a b : R}
    (hf : Converges p f a) (hg : Converges p g b) :
    Converges p (fun n => f n + g n) (a+b) := by
  simpa only [Converges,map_add] using Tendsto.add hf hg

theorem Converges.sub {f g : ℕ → R} {a b : R}
    (hf : Converges p f a) (hg : Converges p g b) :
    Converges p (fun n => f n - g n) (a-b) := by
  simpa only [Converges,map_sub] using Tendsto.sub hf hg

theorem Converges.brackets {f : ℕ → Vec} {a : Vec}
    (h : ∀ i, Converges p (fun n => f n i) (a i)) (i j : Idx) :
    Converges p (fun n => bracket (f n) i j) (bracket a i j) := by
  simp only [Converges,bracket_eval]
  exact tendsto_finset_sum _ fun k _ => (show Tendsto _ _ _ from h k).mul_const _

variable {g : ℕ → Form} {a : Form}

theorem TwoJet.symbols (h : TwoJet p g a) (i j k : Idx) :
    Converges p (fun n => gamma (g n) i j k) (gamma a i j k) := by
  have hb (l r s : Idx) := Converges.brackets (f:=fun n => g n l) (a:=a l) (h.val l) r s
  exact (((((h.one i j k).add (h.one j i k)).sub (h.one k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.dsymbols (h : TwoJet p g a) (r i j k : Idx) :
    Converges p (fun n => dir r (gamma (g n) i j k)) (dir r (gamma a i j k)) := by
  have hb (l u s : Idx) := Converges.brackets (f:=fun n v => dir r (g n l v))
    (a:=fun v => dir r (a l v)) (h.one r l) u s
  simp only [dir_gamma]
  exact (((((h.two r i j k).add (h.two r j i k)).sub (h.two r k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.derivativePart (h : TwoJet p g a) (i j k l : Idx) :
    Converges p (fun n => linear (g n) i j k l) (linear a i j k l) :=
  ((h.dsymbols i j l k).sub (h.dsymbols j i l k)).sub
    (Converges.brackets (f:=fun n m => gamma (g n) m l k) (a:=fun m => gamma a m l k)
      (fun m => h.symbols m l k) i j)

theorem TwoJet.packet (h : TwoJet p g a) :
    Tendsto (fun z : ℕ × Pt => read z.2.1.2 z.2.2 (g z.1))
      (atTop ×ˢ 𝓝 p) (𝓝 (read p.1.2 p.2 a)) := by
  unfold read
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.val i j
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => h.symbols i j k
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => h.derivativePart i j k l

variable (p)

structure ScalarJet (F : ℕ → R) (f : R) : Prop where
  val : Converges p F f
  one : ∀ i, Converges p (fun n => dir i (F n)) (dir i f)
  two : ∀ r i, Converges p (fun n => dir r (dir i (F n))) (dir r (dir i f))

theorem scalar_of_moves {G : ℕ → Domain → ℝ} {g : Domain → ℝ}
    {F : ℕ → R} {f : R}
    (hrep : ∀ n, Represents (G n) (F n)) (hr : Represents g f)
    (hm : ∀ i r, Moves (atTop ×ˢ 𝓝 p) (fun z : ℕ × Pt => tangentAt i r (z.2.1.val,z.2.2.val))
      (tangentAt i r (p.1.val,p.2.val)) (fun z => G z.1) g) :
    ScalarJet p F f := by
  have h (i r : Idx) := (hm i r).tends
  have htend (i r : Idx) :
      Tendsto (fun z : ℕ × Pt =>
        ((atR z.2.1.2 z.2.2 (F z.1),atR z.2.1.2 z.2.2 (dir i (F z.1))),
         (atR z.2.1.2 z.2.2 (dir r (F z.1)),atR z.2.1.2 z.2.2 (dir r (dir i (F z.1))))))
          (atTop ×ˢ 𝓝 p) (𝓝 ((atR p.1.2 p.2 f,atR p.1.2 p.2 (dir i f)),
            (atR p.1.2 p.2 (dir r f),atR p.1.2 p.2 (dir r (dir i f))))) := by
    have he (z : ℕ × Pt) := (hrep z.1).trace ((hm i r).smooth z) i r z.2.1.2 z.2.2
    simpa only [he,hr.trace (hm i r).limit i r p.1.2 p.2] using h i r
  exact ⟨(htend 0 0).fst_nhds.fst_nhds,fun i => (htend i 0).fst_nhds.snd_nhds,
    fun r i => (htend i r).snd_nhds.snd_nhds⟩

variable {p} {F G : ℕ → R} {f g : R}

theorem Converges.mul (hf : Converges p F f) (hg : Converges p G g) :
    Converges p (fun n => F n * G n) (f*g) := by
  simpa only [Converges,map_mul] using Tendsto.mul hf hg

theorem ScalarJet.add (hf : ScalarJet p F f) (hg : ScalarJet p G g) :
    ScalarJet p (fun n => F n + G n) (f+g) := by
  constructor
  · exact hf.val.add hg.val
  · intro i
    simp only [dir_add]
    exact (hf.one i).add (hg.one i)
  · intro i j
    simp only [dir_add]
    exact (hf.two i j).add (hg.two i j)

theorem ScalarJet.mul (hf : ScalarJet p F f) (hg : ScalarJet p G g) :
    ScalarJet p (fun n => F n * G n) (f*g) := by
  constructor
  · exact hf.val.mul hg.val
  · intro i
    simp only [dir_mul]
    exact ((hf.one i).mul hg.val).add (hf.val.mul (hg.one i))
  · intro i j
    simp only [dir_add,dir_mul]
    exact (((hf.two i j).mul hg.val).add ((hf.one j).mul (hg.one i))).add
      (((hf.one i).mul (hg.one j)).add (hf.val.mul (hg.two i j)))

theorem fixed_converges (p : Pt) (f : R) :
    Converges p (fun _ => f) f := by
  have h := (extendR_smooth f (x:=loc p) p.1.2).continuousAt.tendsto.comp (locations p)
  have h' (q : Pt) : extendR f (loc q) = atR q.1.2 q.2 f := extendR_eq f q.1.2 q.2
  simpa only [Function.comp_def,h'] using h

theorem fixed_scalar (p : Pt) (f : R) :
    ScalarJet p (fun _ => f) f :=
  ⟨fixed_converges p f,fun _ => fixed_converges p _,fun _ _ => fixed_converges p _⟩

end Twisted.Pass.Band

/-! Joint convergence of the two actual packets at every open-cylinder point. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
open Geo Geo.Koszul
open First9 (width)

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (p : Pt)

include he hr hr₀ in
theorem metric_moves (i j a b : Idx) :
    Moves (atTop ×ˢ 𝓝 p) (fun z : ℕ × Pt => tangentAt a b (z.2.1.val,z.2.2.val))
      (tangentAt a b (p.1.val,p.2.val))
      (fun z => metricAt Y z.1 (ε z.1) (r z.1) i j) (metricBase (u^2) i j) := by
  have hz := moving_tangent p a b
  have hs (z : ℕ × Pt) : ∃ p : Label, (tangentAt a b (z.2.1.val,z.2.2.val)).1.1.2 = p.val := ⟨z.2.2,rfl⟩
  have hx (k : Idx) := six_moves Y tendsto_fst hz hs k
  have hT := moves_fixed hz (show ContDiff ℝ 2 (Prod.fst : Domain → ℝ) from contDiff_fst)
  have h := (hT.prod ((hx i).prod (hx j))).map (contDiff_infty.mp metricCore_smooth 2)
  refine ⟨fun z => contDiff_infty.mp (metricAt_smooth Y z.1 (he _) (hr _) i j) 2,h.limit,?_⟩
  apply h.tends.congr'
  have hr' : Tendsto (fun z : ℕ × Pt => r z.1) (atTop ×ˢ 𝓝 p) (𝓝 0) := hr₀.comp tendsto_fst

  have hl := hr'.eventually_lt (locations p).fst_nhds p.1.2.1
  have hh := hr'.eventually_lt
    ((tendsto_const_nhds (x:=Real.pi)).sub (locations p).fst_nhds) (sub_pos.mpr p.1.2.2)
  filter_upwards [hl,hh] with z hl hh
  apply jet_eq_of_germ
  change _ =ᶠ[𝓝 (loc z.2)] _
  have h₁ : Continuous (fun w : Domain => Real.pi-w.1) := continuous_const.sub continuous_fst
  filter_upwards [(continuous_fst.tendsto (loc z.2)).eventually (lt_mem_nhds hl),
    (h₁.tendsto (loc z.2)).eventually (lt_mem_nhds hh)] with w hL hH
  exact (metric_core (he z.1) (hr z.1) hL.le hH.le _ _).symm

include hr₀ in
theorem metric_scalar (i j : Idx) :
    ScalarJet p (fun n => metricField Y he hr n i j) (back i j) := by
  apply scalar_of_moves (G:=fun n => metricAt Y n (ε n) (r n) i j)
    (g:=metricBase (u^2) i j)
  · exact fun _ _ _ _ => rfl
  · intro s hs p
    rw [metricBase,sixBase_eq Y,sixBase_eq Y,metric_ref hs]
  · exact metric_moves Y he hr hr₀ p i j

include hr₀ in
theorem background_limit : TwoJet p (metricField Y he hr) back := by
  have h := metric_scalar Y he hr hr₀ p
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

theorem pole_limit (s : Side) (i j : Idx) (p : Pt) :
    ScalarJet p (fun n => smoothR (liftAt_smooth Y n s i j))
      (smoothR (liftBase_smooth Y s i j)) := by
  apply scalar_of_moves (G:=fun n => liftAt Y n s i j) (g:=liftBase (u^2) s i j)
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro k r
    exact lift_moves Y tendsto_fst (moving_tangent p k r) (fun z => ⟨z.2.2,rfl⟩) s i j

variable {Y} (e : Y.Active)

theorem TT_limit : ScalarJet p (fun n => liftR (tt_reg e n)) (physical First9.width).h := by
  apply scalar_of_moves (G:=radial Y) (g:=radialBase (sq_pos_of_pos Y.hu))
  · exact fun n _ h q => (first_TT e n h q).symm
  · exact fun t _ q => radialBase_eq _ t q
  · intro i r
    exact radial_moves Y tendsto_fst (moving_tangent p i r) (fun z => ⟨z.2.2,rfl⟩)

variable {a : ℝ} (ha : 0 < a)

theorem entry_limit (k i : Idx) :
    ScalarJet p (fun n => entry ha (amplitude n) k i) (entry ha 0 k i) := by
  apply scalar_of_moves (G:=fun n w => covar a k i (amplitude n,w)) (g:=fun w => covar a k i (0,w))
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · intro r s
    have hz := moving_tangent p r s
    have hx := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
    exact ((moves_const (decays.comp tendsto_fst)).prod hx).map (contDiff_infty.mp (covar_smooth ha k i) 2)

theorem mix_limit (δ : ℝ) (i j : Idx) :
    ScalarJet p (fun n => mixForm ha (amplitude n) δ i j) (mixForm ha 0 δ i j) := by
  have h := entry_limit p ha
  have g (k l : Idx) := ((h k i).mul (h l j)).add ((h l i).mul (h k j))
  exact ((((fixed_scalar p (liftR First9.ti_regular)).mul (g 0 2)).add
      ((fixed_scalar p (liftR First9.tj_regular)).mul (g 0 3))).add
      ((fixed_scalar p (liftR (Mix.ki_regular δ))).mul (g 1 2))).add
      ((fixed_scalar p (liftR (Mix.kj_regular δ))).mul (g 1 3))

theorem first_scalar (i j : Idx) :
    ScalarJet p (fun n => firstField e n i j) (firstBase Y i j) := by
  have hl := pole_limit Y .minus i j p
  have hr := pole_limit Y .plus i j p
  have hd (k : Idx) := fixed_scalar p (scalar (unitFrame k).dt)
  exact ((hl.add hr).add (((TT_limit p e).mul (hd i)).mul (hd j))).add
    (mix_limit p (sq_pos_of_pos Y.hu) width i j)

theorem first_limit : TwoJet p (firstField e) (variation (physical width) normalBlock) := by
  rw [← firstBase_eq Y]
  have h := first_scalar p e
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

end Twisted.Pass.Band

/-! Inverse coframe convergence also permits a varying radial parameter. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Metric10 Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Geo.Koszul PolarCalculation
variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε b : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hb : ∀ n, 0 < b n)
    (hb₀ : Tendsto b atTop (𝓝 0)) (p : Pt)

def planeNow (ε b : ℕ → ℝ) (z : ℕ × Pt) := current Y ε b z.2.1.val (z.1,z.2.2)

theorem six_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt => sixAt Y z.1 i (0,z.2.2.val)) (atTop ×ˢ 𝓝 p)
      (𝓝 (sixUnit i)) := by
  have hl : Tendsto (fun z : ℕ × Pt => (z.1,z.2.2)) (atTop ×ˢ 𝓝 p) (atTop ×ˢ 𝓝 p.2) :=
    tendsto_fst.prodMk ((continuous_snd.tendsto p).comp tendsto_snd)
  simpa only [Function.comp_def] using (Metric10.six_limit Y p.2 i).comp hl

theorem D_limit (ε b : ℕ → ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Pt => (planeNow Y ε b z).D (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (unitFrame i).i) := by
  have hc : Continuous (fun v : ℝ × Pass.Six => blendD (ramp v.1) v.2) := by
    have h : Continuous (fun v : ℝ × Pass.Six => ramp v.1) := ramp_smooth.continuous.comp continuous_fst
    unfold blendD
    fun_prop
  have hl := (hc.tendsto _).comp ((locations p).fst_nhds.prodMk_nhds (six_limit Y p i))
  have h : blendD (ramp (loc p).1) (sixUnit i) = (unitFrame i).i := by unfold blendD sixUnit; dsimp; poly_close
  simp only [planeNow,D_current,← h]
  exact hl

theorem E_limit (ε b : ℕ → ℝ) (i : Idx) :
    Tendsto (fun z : ℕ × Pt => (planeNow Y ε b z).E (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (unitFrame i).j) := by
  have hc : Continuous (fun v : ℝ × Pass.Six => blendE (ramp v.1) v.2) := by
    have h : Continuous (fun v : ℝ × Pass.Six => ramp v.1) := ramp_smooth.continuous.comp continuous_fst
    unfold blendE
    fun_prop
  have hl := (hc.tendsto _).comp ((locations p).fst_nhds.prodMk_nhds (six_limit Y p i))
  have h : blendE (ramp (loc p).1) (sixUnit i) = (unitFrame i).j := by unfold blendE sixUnit; dsimp; poly_close
  simp only [planeNow,E_current,← h]
  exact hl

include he hb hb₀ in
theorem B_limit (i j : Idx) :
    Tendsto (fun z : ℕ × Pt => (planeNow Y ε b z).B (frameVelocity z.2.2 i) (frameVelocity z.2.2 j))
      (atTop ×ˢ 𝓝 p) (𝓝 (atR p.1.2 p.2 (back i j) -
        (unitFrame i).dt * (unitFrame j).dt - (unitFrame i).k * (unitFrame j).k)) := by
  have hl := (metric_scalar Y he hb hb₀ p i j).val
  unfold Converges at hl
  have h := (hl.sub ((six_limit Y p i).fst_nhds.mul (six_limit Y p j).fst_nhds)).sub
    ((six_limit Y p i).snd_nhds.fst_nhds.mul (six_limit Y p j).snd_nhds.fst_nhds)
  refine h.congr' (Eventually.of_forall fun z => ?_)
  rw [metricField_eq]
  rfl

include he hb hb₀ in
theorem I_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt =>
      (planeNow Y ε b z).B (planeNow Y ε b z).I (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (f₁ p.1.val ^ 2 * (unitFrame i).i)) := by
  have h := B_limit Y he hb hb₀ p 2 i
  have h' : atR p.1.2 p.2 (back 2 i) - (unitFrame 2).dt * (unitFrame i).dt -
      (unitFrame 2).k * (unitFrame i).k = f₁ p.1.val ^ 2 * (unitFrame i).i := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ in
theorem J_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt =>
      (planeNow Y ε b z).B (planeNow Y ε b z).J (frameVelocity z.2.2 i))
      (atTop ×ˢ 𝓝 p) (𝓝 (f₂ p.1.val ^ 2 * (unitFrame i).j)) := by
  have h := B_limit Y he hb hb₀ p 3 i
  have h' : atR p.1.2 p.2 (back 3 i) - (unitFrame 3).dt * (unitFrame i).dt -
      (unitFrame 3).k * (unitFrame i).k = f₂ p.1.val ^ 2 * (unitFrame i).j := by
    fin_cases i <;> simp [back,unitFrame]
  rw [h'] at h
  exact h

include he hb hb₀ in
theorem current_limit :
    Plane.Converges (atTop ×ˢ 𝓝 p) (planeNow Y ε b) (f₁ p.1.val) (f₂ p.1.val) := by
  have h₁ := I_limit Y he hb hb₀ p 2
  have h₂ := I_limit Y he hb hb₀ p 3
  have h₃ := J_limit Y he hb hb₀ p 2
  have h₄ := J_limit Y he hb hb₀ p 3
  simp [unitFrame] at h₁ h₂ h₃ h₄
  exact ⟨f₁_pos p.1.2,f₂_pos p.1.2,D_limit Y p ε b 2,D_limit Y p ε b 3,
    E_limit Y p ε b 2,E_limit Y p ε b 3,h₁,h₂,h₃,h₄⟩

include he hb hb₀ in
theorem coform_limit (i : Idx) :
    Tendsto (fun z : ℕ × Pt => coform ((Y.x z.1).tiltData (Adaptive.Active.bound Y z.1))
      (ε z.1) (b z.1) (z.2.1.val,z.2.2.val) (frameVelocity z.2.2 i)) (atTop ×ˢ 𝓝 p)
      (𝓝 ![(unitFrame i).dt, f₁ p.1.val * (unitFrame i).i, f₂ p.1.val * (unitFrame i).j,(unitFrame i).k]) := by
  obtain ⟨h₁,h₂⟩ := (current_limit Y he hb hb₀ p).coordinates
    (I_limit Y he hb hb₀ p i) (J_limit Y he hb hb₀ p i)
  refine tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact (six_limit Y p i).fst_nhds
  · exact h₁
  · exact h₂
  · exact (six_limit Y p i).snd_nhds.fst_nhds

include he hb hb₀ in
theorem inverse_limit (v : PointVec) :
    Tendsto (fun z : ℕ × Pt => liftAxis Y ε b z.1 v (loc z.2)) (atTop ×ˢ 𝓝 p)
      (𝓝 (invColumn (roundCoframe p.1.val) v)) := by
  apply column_limit p.1.2
    (C:=fun z : ℕ × Pt => ambientAxes Y ε b z.1 (loc z.2))
  exact coform_limit Y he hb hb₀ p

end Twisted.Pass.Band

/-! The three scalar reads (numerator, first derivative, fixed quadratic
coefficient) are continuous functions of the two packets and four columns
wherever the limiting background is invertible. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Schedule Spin LabelExtension Filter Topology Geo Geo.Koszul
open Metric10.CoreRow (lead tail)
attribute [local instance] pvNorm pvSpace cmNorm cmSpace pktNorm pktSpace clsNorm clsSpace argNorm argSpace

def calcPair (x : Args × ℝ) := pairing (x.1.1.1 + x.2 • x.1.1.2)
  x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.1.2.2.2

theorem calc_smooth {x : Args} (hd : (Matrix.of x.1.1.1).det ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k calcPair (x,0) := by
  have h₁ : ContDiffAt ℝ k (@Prod.fst Args ℝ) (x,0) := contDiffAt_fst
  have h₂ : ContDiffAt ℝ k (@Prod.snd Args ℝ) (x,0) := contDiffAt_snd
  exact pairing_smooth (h₁.fst.fst.add (h₂.smul h₁.fst.snd))
    h₁.snd.fst.fst h₁.snd.fst.snd h₁.snd.snd.fst h₁.snd.snd.snd
    (by simpa only [zero_smul,add_zero] using hd)

theorem calc_limit {ι : Type*} {l : Filter ι} {A : ι → Args} {x : Args}
    (h : Tendsto A l (𝓝 x)) (hd : (Matrix.of x.1.1.1).det ≠ 0) :
    Tendsto (fun i => calcPair (A i,0)) l (𝓝 (calcPair (x,0))) ∧
    Tendsto (fun i => deriv (fun s => calcPair (A i,s)) 0) l
      (𝓝 (deriv (fun s => calcPair (x,s)) 0)) ∧
    Tendsto (fun i => deriv (deriv (fun s => calcPair (A i,s))) 0 / 2) l
      (𝓝 (deriv (deriv (fun s => calcPair (x,s))) 0 / 2)) :=
  ⟨(calc_smooth hd 0).continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds),
    (first_smooth (k:=0) (calc_smooth hd _)).continuousAt.tendsto.comp h,
    (second_smooth (k:=0) (calc_smooth hd _)).continuousAt.tendsto.comp h⟩

def inv (p : Pt) (a : PointVec) := invColumn (roundCoframe p.1.val) a

def ref (p : Pt) (a b c d : PointVec) : Args :=
  ((read p.1.2 p.2 back,read p.1.2 p.2 (variation (physical First9.width) normalBlock)),
    (inv p a,inv p b),inv p c,inv p d)

def refPair (p : Pt) (a b c d : PointVec) (s : ℝ) := calcPair (ref p a b c d,s)

def refSix (p : Pt) (s : ℝ) : Actual.Mat6 := fun i j =>
  refPair p (Atlas.e (lead i)) (Atlas.e (tail i)) (Atlas.e (lead j)) (Atlas.e (tail j)) s

def refFixed (p : Pt) :=
  deriv (deriv (refPair p ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1])) 0 / 2

def refH (p : Pt) (i j : Weighted.Six) := deriv (fun s => refSix p s i j) 0

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) (p : Pt)

def moving (a b c d : PointVec) (z : ℕ × Pt) : Args :=
  let v := fun a => liftAxis Y ε r z.1 a (loc z.2)
  ((read z.2.1.2 z.2.2 (metricField Y he hr z.1),read z.2.1.2 z.2.2 (firstField e z.1)),
    (v a,v b),v c,v d)

theorem calc_eq (a b c d : PointVec) (z : ℕ × Pt) (s : ℝ) :
    mixedPair e he hr z.1 a b c d (loc z.2,s) = calcPair (moving e he hr a b c d z,s) := by
  rw [mixedPair,loc,deformation_read e he hr z.1 z.2.1.2 z.2.2]
  rfl

include hr₀ in
theorem moving_limit (a b c d : PointVec) :
    Tendsto (moving e he hr a b c d) (atTop ×ˢ 𝓝 p) (𝓝 (ref p a b c d)) := by
  have h := inverse_limit Y he hr hr₀ p
  exact (((background_limit Y he hr hr₀ p).packet).prodMk_nhds
    (first_limit p e).packet).prodMk_nhds
    (((h a).prodMk_nhds (h b)).prodMk_nhds ((h c).prodMk_nhds (h d)))

include hr₀ in
theorem mixed_limit (a b c d : PointVec) :
    Tendsto (fun z : ℕ × Pt => mixedPair e he hr z.1 a b c d (loc z.2,0))
      (atTop ×ˢ 𝓝 p) (𝓝 (refPair p a b c d 0)) ∧
    Tendsto (fun z : ℕ × Pt => deriv (fun s => mixedPair e he hr z.1 a b c d (loc z.2,s)) 0)
      (atTop ×ˢ 𝓝 p) (𝓝 (deriv (refPair p a b c d) 0)) ∧
    Tendsto (fun z : ℕ × Pt => deriv (deriv (fun s =>
      mixedPair e he hr z.1 a b c d (loc z.2,s))) 0 / 2) (atTop ×ˢ 𝓝 p)
      (𝓝 (deriv (deriv (refPair p a b c d)) 0 / 2)) := by
  simp only [calc_eq]
  exact calc_limit (moving_limit e he hr hr₀ p a b c d)
    (Matrix.det_ne_zero_of_right_inverse (inverse0_spec p.1.2 p.2))

include hr₀ in
theorem six_data :
    Tendsto (fun z : ℕ × Pt => Actual.six e he hr z.1 (loc z.2) 0)
      (atTop ×ˢ 𝓝 p) (𝓝 (refSix p 0)) ∧
    Tendsto (fun z : ℕ × Pt => (Actual.probe e he hr z.1 (loc z.2)).H)
      (atTop ×ˢ 𝓝 p) (𝓝 (refH p)) ∧
    Tendsto (fun z : ℕ × Pt => (Actual.probe e he hr z.1 (loc z.2)).fixed)
      (atTop ×ˢ 𝓝 p) (𝓝 (refFixed p)) := by
  have h (i j : Weighted.Six) := mixed_limit e he hr hr₀ p (Atlas.e (lead i)) (Atlas.e (tail i))
    (Atlas.e (lead j)) (Atlas.e (tail j))
  exact ⟨tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).1,
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (h i j).2.1,
    (mixed_limit e he hr hr₀ p ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1]).2.2⟩

end Twisted.Pass.Band

/-! Exact evaluation of the limiting transverse curvature after the
complementary-entry adjustment, for all five-dimensional vectors. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open PolarCalculation Filter Topology Geo Geo.Koszul
open Metric10.CoreRow (lead tail)
open ScaledBlocks (Blocks)
open FamCollar (interiorBlocks)
variable (p : Pt)

def leftIdx : Weighted.Six → Idx := ![0,3,2,2,0,0]
def rightIdx : Weighted.Six → Idx := ![2,1,1,3,3,1]
def mult (t : ℝ) : Weighted.Six → ℝ :=
  ![(f₁ t)⁻¹,(f₂ t)⁻¹,-(f₁ t)⁻¹,(f₁ t)⁻¹ * (f₂ t)⁻¹,(f₂ t)⁻¹,1]

theorem ref_eval (i : Weighted.Six) (A : Idx → Idx → ℝ) :
    wedgeEval (inv p (Atlas.e (lead i))) (inv p (Atlas.e (tail i))) A =
      mult p.1.val i * A (leftIdx i) (rightIdx i) := by
  fin_cases i <;>
    simp [inv,inv_round p.1.2,lead,tail,Atlas.e,wedgeEval,minor,mult,leftIdx,rightIdx]

theorem ref_entry (i j : Weighted.Six) :
    refSix p 0 i j = mult p.1.val i * (mult p.1.val j *
      curvature p.1.2 p.2 back (leftIdx i) (rightIdx i) (leftIdx j) (rightIdx j)) := by
  have hc : curv (read p.1.2 p.2 back) = curvature p.1.2 p.2 back := rfl
  simp only [refSix,refPair,calcPair,ref,zero_smul,add_zero,pairing,ref_eval,hc]

theorem back_normal {t : ℝ} (ht : regular t) (q : Label) :
    curvature ht q back 2 3 2 3 = (interiorBlocks t).A₃ * (f₁ t * f₂ t)^2 := by
  have h := f₁_pos ht
  have g := f₂_pos ht
  rw [back_2323,interiorBlocks,FamCollar.rational_eq h g]
  simp only [FamCollar.rational,rate₁,rate₂]
  field_simp

theorem simplified (v : ScaledBlocks.Vec) :
    (interiorBlocks p.1.val).value v =
      rad₁ p.1.val * v 0 ^ 2 + ang₁ p.1.val * v 1 ^ 2 +
        2*(curv₁ p.1.val - curv₃ p.1.val)*v 0*v 1 +
      ang₂ p.1.val * v 2 ^ 2 + rad₂ p.1.val * v 4 ^ 2 +
        2*(curv₂ p.1.val - curv₃ p.1.val)*v 2*v 4 +
      (interiorBlocks p.1.val).A₃ * v 3 ^ 2 := by
  simp only [interiorBlocks,FamCollar.cyclic,Blocks.value,ScaledBlocks.form,
    ang₁,ang₂,curv₁,curv₂,curv₃,lam₁,lam₂,lam₃,d₁,d₂,d₃]
  poly_close

theorem ref_adjusted (v : ScaledBlocks.Vec) :
    Actual.adjusted (refSix p 0) v v = (interiorBlocks p.1.val).value v := by
  have h := f₁_pos p.1.2
  have g := f₂_pos p.1.2
  rw [simplified,Actual.adjusted_apply,add_self_div_two]
  simp [Actual.pair,Fin.sum_univ_succ,ref_entry,leftIdx,rightIdx,mult,
    back_0202,back_0203,back_0221,back_0231,back_0302,back_0303,back_0321,back_0331,
    back_2102,back_2103,back_2121,back_2131,back_3102,back_3103,back_3121,back_3131,
    back_0123,back_2301,back_0223,back_0323,back_2123,back_3123,back_2302,back_2303,
    back_2321,back_2331,back_normal]
  field_simp
  poly_close

end Twisted.Pass.Band

/-! Uniform estimates on an arbitrary fixed closed band. The reference
constants do not depend on the choice of the adaptive sequence. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open PolarCalculation Filter Topology Geo Geo.Koszul
open Metric10.CoreRow (lead tail)

theorem compact_eventually {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {K : Set β} (h : IsCompact K) {P : α → β → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ z : α × β in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ a in l, ∀ x ∈ K, P a x := by
  have ha : ∀ᶠ z : α × β in l ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    h.mem_prod_nhdsSet_of_forall hp
  exact ha.curry.mono fun _ t => t.self_of_nhdsSet

def region (a : ℝ) : Set Pt :=
  ((Subtype.val : {s : ℝ // regular s} → ℝ) ⁻¹' Set.Icc a (Real.pi - a)) ×ˢ Set.univ

theorem compact {a : ℝ} (ha : 0 < a) : IsCompact (region a) := by
  letI : CompactSpace Label := compact_labels
  apply IsCompact.prod _ isCompact_univ
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact isCompact_Icc
  · intro t h
    exact ⟨⟨t,ha.trans_le h.1,h.2.trans_lt (sub_lt_self _ ha)⟩,rfl⟩

theorem packet_cont (m : Form) (p : Pt) :
    ContinuousAt (fun q : Pt => read q.1.2 q.2 m) p := by
  have h := (extendPacket_smooth m (x:=loc p) p.1.2).continuousAt.comp
    (loc_cont.continuousAt (x:=p))
  have h' (q : Pt) : extendPacket m (loc q) = read q.1.2 q.2 m := extendPacket_eq m q.1.2 q.2
  simpa only [Function.comp_def,h'] using h

theorem inv_cont (p : Pt) (x : PointVec) : ContinuousAt (fun q => inv q x) p := by
  apply column_limit p.1.2 (C:=fun z : Pt => roundCoframe z.1.val)
  intro i
  have ht := (continuous_subtype_val.comp (continuous_fst (X:={s : ℝ // regular s})
    (Y:=Label))).tendsto p
  have h₁ := ((f₁_smooth _ p.1.2).continuousAt.tendsto.comp ht).mul_const (unitFrame i).i
  have h₂ := ((f₂_smooth _ p.1.2).continuousAt.tendsto.comp ht).mul_const (unitFrame i).j
  refine tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact tendsto_const_nhds
  · exact h₁
  · exact h₂
  · exact tendsto_const_nhds

theorem ref_cont (a b c d : PointVec) (p : Pt) :
    ContinuousAt (fun q => ref q a b c d) p :=
  ((packet_cont back p).prodMk_nhds (packet_cont _ p)).prodMk_nhds
    (((inv_cont p a).prodMk_nhds (inv_cont p b)).prodMk_nhds
      ((inv_cont p c).prodMk_nhds (inv_cont p d)))

theorem refH_cont : Continuous refH := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_pi_nhds.mpr fun i => ?_
  refine tendsto_pi_nhds.mpr fun j => ?_
  exact (calc_limit (ref_cont (Atlas.e (lead i)) (Atlas.e (tail i))
    (Atlas.e (lead j)) (Atlas.e (tail j)) p).tendsto
    (Matrix.det_ne_zero_of_right_inverse (inverse0_spec p.1.2 p.2))).2.1

theorem refFixed_cont : Continuous refFixed := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (calc_limit (ref_cont ![1,0,0,0] ![0,0,0,1] ![1,0,0,0] ![0,0,0,1] p).tendsto
    (Matrix.det_ne_zero_of_right_inverse (inverse0_spec p.1.2 p.2))).2.2

theorem ref_bounds {a : ℝ} (ha : 0 < a) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ p ∈ region a, ‖refH p‖ < C ∧ |refFixed p| < R := by
  obtain ⟨c,hc⟩ := (compact ha).exists_bound_of_continuousOn refH_cont.continuousOn
  obtain ⟨r,hr⟩ := (compact ha).exists_bound_of_continuousOn refFixed_cont.continuousOn
  refine ⟨max c 0 + 1,max r 0 + 1,by positivity,by positivity,?_⟩
  intro p hp
  rw [← Real.norm_eq_abs]
  exact ⟨lt_add_of_le_of_pos ((hc p hp).trans (le_max_left _ _)) zero_lt_one,
    lt_add_of_le_of_pos ((hr p hp).trans (le_max_left _ _)) zero_lt_one⟩

end Twisted.Pass.Band

/-! Compactness jointly in the point and normalized transverse vector,
then homogeneity to recover the lower bound on every vector. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open PolarCalculation Filter Topology Schedule Spin Weighted
open ScaledBlocks (mass Vec)
open FamCollar (interiorBlocks)
variable {a κ C R : ℝ}

theorem sphere_lower {A : Quadratic}
    (h : ∀ v ∈ Metric.sphere (0 : Vec) 1, κ * mass 1 1 v < A v v) :
    ∀ v, κ * mass 1 1 v ≤ A v v := by
  intro v
  by_cases hz : v = 0
  · simp [hz,mass]
  have hv := norm_pos_iff.mpr hz
  have hn : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  have hs (b : ℝ) : mass 1 1 (b • v) = b^2 * mass 1 1 v := by
    simp only [mass,Pi.smul_apply,smul_eq_mul]
    poly_close
  have hh := h _ hn
  rw [hs,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hv))
  linarith only [hh]

theorem adjusted_cont : Continuous
    (fun z : Actual.Mat6 × Vec => Actual.adjusted z.1 z.2 z.2) := by
  simp only [Actual.adjusted_apply,Actual.pair]
  fun_prop

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0))
local notation "P" => (Actual.probe e he hr)

include hr₀ in
theorem lower (ha : 0 < a) (hk : 0 < κ)
    (hl : ∀ t, a ≤ t → a ≤ reflected t → ∀ v : Vec,
      κ * mass 1 1 v ≤ (interiorBlocks t).value v) :
    ∀ᶠ n in atTop, ∀ p ∈ region a, ∀ v,
      κ/2 * mass 1 1 v ≤ (P n (loc p)).B v v := by
  have h : ∀ᶠ n in atTop,
      ∀ z ∈ region a ×ˢ Metric.sphere (0 : Vec) 1,
      κ/2 * mass 1 1 z.2 < (P n (loc z.1)).B z.2 z.2 := by
    apply compact_eventually ((compact ha).prod (isCompact_sphere _ _))
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hn : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hu : p.1.val ≤ Real.pi - a := hp.1.2
    have ht := hl p.1.val hp.1.1 (by unfold reflected; linarith) v
    have hlt := (mul_lt_mul_of_pos_right (half_lt_self hk)
      (ScaledBlocks.mass_pos zero_lt_one zero_lt_one hn)).trans_le ht
    rw [← ref_adjusted p] at hlt
    have hp' : Tendsto (fun z : ℕ × Pt × Vec => (z.1,z.2.1))
        (atTop ×ˢ 𝓝 (p,v)) (atTop ×ˢ 𝓝 p) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto (p,v)).comp tendsto_snd)
    have hv' : Tendsto (fun z : ℕ × Pt × Vec => z.2.2)
        (atTop ×ˢ 𝓝 (p,v)) (𝓝 v) := (continuous_snd.tendsto (p,v)).comp tendsto_snd
    have hm : Continuous (mass 1 1) := by unfold mass; fun_prop
    have hi := ((hm.tendsto v).comp hv').const_mul (κ/2)
    have htend := ((six_data e he hr hr₀ p).1.comp hp').prodMk_nhds hv'
    have hx := hi.eventually_lt ((adjusted_cont.tendsto (refSix p 0,v)).comp htend) hlt
    simpa only [Function.comp_def,Actual.probe] using hx
  filter_upwards [h] with n hn p hp
  exact sphere_lower (A:=(P n (loc p)).B) fun v hv => hn (p,v) ⟨hp,hv⟩

include hr₀ in
theorem upper (ha : 0 < a) (h : ∀ p ∈ region a, ‖refH p‖ < C ∧ |refFixed p| < R) :
    ∀ᶠ n in atTop, ∀ p ∈ region a, ‖(P n (loc p)).H‖ < C ∧ |(P n (loc p)).fixed| < R := by
  apply compact_eventually (compact ha)
  intro p hp
  obtain ⟨_,hH,hf⟩ := six_data e he hr hr₀ p
  exact (hH.norm.eventually_lt_const (h _ hp).1).and (hf.abs.eventually_lt_const (h _ hp).2)

theorem rows {H : Weighted.Six → Weighted.Six → ℝ} (h : ‖H‖ < C)
    (hf : H 5 5 = 0) : Weighted.Rows C 1 1 H := by
  have ht (i j : Weighted.Six) : |H i j| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h.le)
  exact ⟨ht,fun i j _ _ => by simpa using ht i j,fun i j _ _ => by simpa using ht i j,hf⟩

end Twisted.Pass.Band

/-! Simultaneous lower and upper estimates in the actual coframe on
all fixed regular bands, uniformly in every admissible schedule. -/
set_option synthInstance.maxSize 2048
namespace Twisted.TiltBound
open Weighted Filter Topology Schedule Spin Pass.Band

theorem on_bands (u ρ : ℝ) {ε : ℝ} (he : Valid ε) : OnBands u ρ he := by
  intro a ha _
  have ha' := half_pos ha
  obtain ⟨κ,hκ,hl⟩ := FamCollar.compact_band ha'
  obtain ⟨C,R,_,_,hu⟩ := ref_bounds ha'
  refine ⟨κ/2,C,R,half_pos hκ,?_⟩
  intro B Q Y e
  have h₁ := Pass.Band.lower e (ε:=fun _ => ε) (width he) tol_pos tol_limit ha' hκ hl
  have h₂ := Pass.Band.upper e (ε:=fun _ => ε) (width he) tol_pos tol_limit ha' hu
  have h₃ := Actual.stationary_eventual e (ε:=fun _ => ε) (width he) tol_pos
  filter_upwards [h₁,h₂,h₃] with n hn hu hz t ht h₀ h₁ q
  let p : Pt := (⟨t,ht⟩,q)
  have hp : p ∈ region (a/2) :=
    ⟨⟨h₀,show t ≤ Real.pi - a/2 by linarith⟩,Set.mem_univ _⟩
  exact ⟨hn p hp,rows (hu p hp).1 (hz t ht q false),(hu p hp).2.le⟩

end Twisted.TiltBound

set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open TiltBound (Valid depth width sample MidControl Middle raise_rows)
open ScaledBlocks (mass)
open Twisted.Profile (dot)
open Metric10.PolarRows (Ordinary)
variable {ε r t x D κ C a R u ρ B : ℝ}

theorem pos (ht : regular t) (j : Bool) : 0 < depth j t := by
  cases j
  · exact ht.1
  · exact sub_pos.mpr ht.2

theorem weight_pos (he : Valid ε) (hr : 0 < r) (hx : 0 < x) :
    0 < FamCollar.weight ε r x :=
  (he.2 r x hr hx).weight_pos (χ_pos ε r hx)

theorem axial :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active) {ε : ℝ} (he : Valid ε) (n : ℕ), EndFrame.Ready Y n →
    ∀ j t, regular t → depth j t < First9.width → ∀ q : Label,
      Axial C R (depth j t) (FamCollar.weight ε (tolerance n) (depth j t))
        (Probe.side j (sample he e n (t,q.val))) := by
  obtain ⟨C,R,hC,hR,h⟩ := EndFrame.uniform_radial
  refine ⟨C,R,hC,hR,?_⟩
  intro u ρ B Q Y e ε he n hn j t ht hd q
  obtain ⟨c,y,hp,hx,hj,hz⟩ := EndFrame.select_chart e n j ht q (by linarith [First9.width_spec.2.1])
  have ha := h e hn he (tol_pos n) hx hj (hz.trans_lt hd)
  rw [hz] at ha
  exact from_radial e (ε:=fun _ => ε) (width he) tol_pos n ht q hp j hn hx hC
    (weight_pos he (tol_pos n) (pos ht j)).le ha

def Back (x w : ℝ) (p : Probe) := ∀ k, Model k x w (fun v => p.B v v)

structure Local (C R x w : ℝ) (p : Probe) : Prop where
  back : Back x w p
  rows : Rows C x w p.H
  fixed : |p.fixed| ≤ R

theorem local_of_bounds {p : Probe} {C' w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : Axial C R x w p) (h₁ : Ordinary C' x p.H)
    (h₂ : p.H 5 5 = 0) (hb : Back x w p) : Local (max C C') R x w p := by
  refine ⟨hb,(h₁.increase (le_max_right _ _) hx).complete ?_ h₂,h.2⟩
  intro i j hi hj
  exact (h.1 i j hi hj).trans (by gcongr; exact le_max_left _ _)

theorem Local.mono {C' R' w : ℝ} {p : Probe} (h : Local C R x w p)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hc : C ≤ C') (hr : R ≤ R') : Local C' R' x w p :=
  ⟨h.back,raise_rows h.rows hx hw hc,h.fixed.trans hr⟩

end Twisted.Inward

set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open TiltBound (Valid depth width sample MidControl Middle raise_rows)
open ScaledBlocks (mass)
open Twisted.Profile (dot)
open Metric10.PolarRows (Ordinary)
variable {ε r t x D κ C a R u ρ B : ℝ}

variable {P : Probe.Domain → Probe}
structure Regions (C κ R a ε r : ℝ) (P : Probe.Domain → Probe) : Prop where
  ends : ∀ i t, regular t → depth i t ≤ a → ∀ q : Label,
    Local C R (depth i t) (FamCollar.weight ε r (depth i t)) (Probe.side i (P (t,q.val)))
  middle : ∀ t, regular t → a/2 ≤ t → a/2 ≤ Real.pi - t → ∀ q : Label,
    Middle κ C R (P (t,q.val))

variable (h : Regions C κ R a ε r P) (he : Valid ε) (hr : 0 < r) (ha : 0 < a ∧ a ≤ 1)
include h ha in
theorem Regions.bound (ht : regular t) (q : Label) : |(P (t,q.val)).fixed| ≤ R := by
  by_cases h₁ : t ≤ a
  · exact (h.ends false t ht h₁ q).fixed
  by_cases h₂ : Real.pi - t ≤ a
  · exact (h.ends true t ht h₂ q).fixed
  exact (h.middle t ht (by linarith [ha.1]) (by linarith [ha.1]) q).2.2

include h he hr ha in
theorem Regions.near_end (ht : regular t) (i : Bool) (hi : depth i t < a) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label, Nonempty (Weights κ C η (Probe.side i (P (s,q.val)))) := by
  have pos (s : ℝ) (hs : regular s) : 0 < depth i s := by
    cases i
    · exact hs.1
    · exact sub_pos.mpr hs.2
  have hd : Continuous (depth i) := by unfold depth; cases i <;> simp <;> fun_prop
  have hw := (TiltBound.weight_cont he.1 hr).comp hd
  have h₁ := pos t ht
  have h₂ : 0 < (FamCollar.weight ε r ∘ depth i) t :=
    (he.2 r _ hr h₁).weight_pos (χ_pos ε r h₁)
  have hs := lt_min h₁ h₂
  let η := min (depth i t) ((FamCollar.weight ε r ∘ depth i) t) / 2
  have hη : η < min (depth i t) ((FamCollar.weight ε r ∘ depth i) t) := half_lt_self hs
  obtain ⟨hη₁,hη₂⟩ := lt_min_iff.mp hη
  refine ⟨η,half_pos hs,?_⟩
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,(hd.tendsto t).eventually (gt_mem_nhds hi),
    (hd.tendsto t).eventually (lt_mem_nhds hη₁),(hw.tendsto t).eventually (lt_mem_nhds hη₂)]
    with s hs hu hx hw' q
  have hu' : depth i s ≤ a := le_of_lt hu
  have e := h.ends i s hs hu' q
  exact ⟨⟨depth i s,FamCollar.weight ε r (depth i s),⟨le_of_lt hx,hu'.trans ha.2⟩,
    ⟨le_of_lt hw',(he.2 r _ hr (pos s hs)).bounded⟩,e.back κ,e.rows⟩⟩

include h he hr ha in
theorem Regions.patches (ht : regular t) :
    ∃ i : Bool, ∃ η : ℝ, 0 < η ∧ ∀ᶠ s in 𝓝 t, ∀ q : Label,
      Nonempty (Weights κ C η (Probe.side i (P (s,q.val)))) := by
  by_cases h₁ : t < a
  · exact ⟨false,h.near_end he hr ha ht false h₁⟩
  by_cases h₂ : Real.pi - t < a
  · exact ⟨true,h.near_end he hr ha ht true h₂⟩
  refine ⟨false,1,one_pos,?_⟩
  have hl : a/2 < t := by linarith [ha.1]
  have hu : t < Real.pi - a/2 := by linarith [ha.1]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioo_mem_nhds hl hu] with s hs hu' q
  have hm := h.middle s hs hu'.1.le (by linarith [hu'.2]) q
  exact ⟨⟨1,1,⟨le_rfl,le_rfl⟩,⟨le_rfl,by norm_num⟩,.interior rfl rfl hm.1,hm.2.1⟩⟩

end Twisted.Inward

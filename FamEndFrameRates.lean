import FamPassStationary

noncomputable section
open scoped ContDiff ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-! The remaining two derivatives in the Reeb direction follow from
the connection curvature evaluated on (A,U) and (V,U). -/
namespace Twisted.EndFrame.Polar
open Atlas Atlas.Moving Filter Topology Glide
variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}
    (R : Polar a p L P F x)
local notation "Q₀" => (spin P)
local notation "H₀" => (H a p (Q₀ x))
local notation "k₀" => (k L (Q₀ x))
local notation "m₀" => (m a p L (Q₀ x))
local notation "W" => (omega a p (Q₀ x))
local notation "U" => (dir F 3 Q₀)
local notation "S" => (dir F 1 Q₀)
local notation "T" => (dir F 2 Q₀)

include R
theorem comm_AU : comm F 1 3 x = (-k₀) • F 2 x := by
  rw [comm,R.brackets]
  simp [I4,Fin.sum_univ_succ,structureTable,Inward.Point.bracket]

theorem comm_VU : comm F 2 3 x = H₀ • F 1 x + m₀ • F 2 x := by
  rw [comm,R.brackets]
  simp [I4,Fin.sum_univ_succ,structureTable,Inward.Point.bracket]

theorem omega_d (i j : I4) :
    dOmega a p (Q₀ x) (dir F i Q₀ x) (dir F j Q₀ x) =
      -gauss a p (Q₀ x) * (Atlas.e i 3 * Atlas.e j 2 - Atlas.e j 3 * Atlas.e i 2) := by
  obtain ⟨q,hq⟩ := R.near_unit.self_of_nhds
  have ht (r : I4) : q.val ⬝ᵥ dir F r Q₀ x = 0 := by rw [← hq];exact R.tangent _
  have hα (r : I4) := (R.values.self_of_nhds r).2.2.2
  have hβ (r : I4) := (R.values.self_of_nhds r).2.2.1
  simp only [hq] at hα hβ ⊢
  rw [cartan_omega R.ha _ _ _ _ (ht i) (ht j),hα,hα,hβ,hβ]

theorem velocity_formula (i : I4) :
    -dir F 3 (fun y => omega a p (Q₀ y) (dir F i Q₀ y)) x =
      dOmega a p (Q₀ x) (dir F i Q₀ x) (U x) +
      W (fderiv ℝ Q₀ x (comm F i 3 x)) := by
  have hz : dir F i (fun z => omega a p (Q₀ z) (U z)) x = 0 :=
    dir_const (a:=0) (R.speed.mono fun _ h => h 3) i
  have h := (connection R.ha p).formula (Q:=Q₀) R.smoothF R.smoothP.snd i 3
  rw [← zero_sub,← hz]
  exact h

theorem dUk : dir F 3 (fun y => k L (Q₀ y)) x = -k₀*m₀ := by
  have he : (fun y => omega a p (Q₀ y) (S y)) =ᶠ[𝓝 x] -(fun y => k L (Q₀ y)) :=
    R.speed.mono fun _ h => h 1
  have hv := R.velocity_formula 1
  rw [R.omega_d,R.comm_AU,map_smul] at hv
  have hw : W ((-k₀) • T x) = -k₀ * W (T x) := (connection R.ha p).mul _ _ _
  have hs : W (T x) = m₀ := R.speed.self_of_nhds 2
  have hq : -dir F 3 (fun y => omega a p (Q₀ y) (S y)) x = dir F 3 (fun y => k L (Q₀ y)) x := by
    unfold dir at he ⊢
    rw [he.fderiv_eq,fderiv_neg,ContinuousLinearMap.neg_apply,neg_neg]
  rw [← hq,hv]
  change _ + W ((-k₀) • T x) = _
  rw [hw,hs]
  simp [Atlas.e]

theorem dUm : dir F 3 (fun y => m a p L (Q₀ y)) x = H₀*(k₀-2)-m₀^2 := by
  have he : (fun y => omega a p (Q₀ y) (T y)) =ᶠ[𝓝 x] fun y => m a p L (Q₀ y) :=
    R.speed.mono fun _ h => h 2
  have hv := R.velocity_formula 2
  rw [R.omega_d,R.comm_VU,map_add,map_smul,map_smul] at hv
  have hw : W (H₀ • S x + m₀ • T x) = H₀ * W (S x) + m₀ * W (T x) := by
    let w := connection R.ha p
    exact (w.add _ _ _).trans (congrArg₂ (· + ·) (w.mul _ _ _) (w.mul _ _ _))
  have hs : W (T x) = m₀ := R.speed.self_of_nhds 2
  have ht : W (S x) = -k₀ := R.speed.self_of_nhds 1
  have hq : dir F 3 (fun y => omega a p (Q₀ y) (T y)) x = dir F 3 (fun y => m a p L (Q₀ y)) x := by
    unfold dir at he ⊢
    rw [he.fderiv_eq]
  rw [hq] at hv
  change _ = _ + W (H₀ • S x + m₀ • T x) at hv
  rw [hw,hs,ht] at hv
  simp [Atlas.e] at hv
  unfold H at hv ⊢
  linear_combination -hv

end Twisted.EndFrame.Polar

/-! First derivatives of all three functions in the bracket table.
Only the derivatives of m along A and V remain arbitrary. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology Glide
open End8 (generatorI)
open Gauge9 (generatorJ)
variable {a p : ℝ} {L : X → ℝ} {P : X → Params} {F : Fields} {x : X}

theorem smooth_k (hs : ContDiff ℝ ∞ L) (hd : den L x ≠ 0) :
    ContDiffAt ℝ ∞ (k L) x := by
  have hi := (hs.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_infty.mpr smooth_I)
  have ht : ContDiff ℝ ∞ (den L) := contDiff_const.sub hi
  exact contDiffAt_const.div ht.contDiffAt hd

theorem diff_m (ha : 0 < a) (p : ℝ) (hs : ContDiff ℝ ∞ L) (q : Label)
    (hd : den L q.val ≠ 0) : DifferentiableAt ℝ (m a p L) q.val := by
  have hj := contDiff_infty.mpr smooth_J
  have hw : ContDiff ℝ ∞ (fun y => (p,y,generatorJ y)) :=
    contDiff_const.prodMk (contDiff_id.prodMk hj)
  have ho := (contDiff_infty.mpr (smooth_omega ha)).comp hw
  have hb := (contDiff_infty.mpr (smooth_beta ha)).comp hw
  have hv := (ho.div_const 2).add ((hs.fderiv_right (m:=∞) (by simp)).clm_apply hj)
  have hm : ContDiffAt ℝ ∞ (m a p L) q.val :=
    (ho.contDiffAt.sub (hv.contDiffAt.mul (smooth_k hs hd))).div
      hb.contDiffAt (width_pos q a p).ne'
  exact hm.differentiableAt (by simp)

namespace Polar
variable (R : Polar a p L P F x) (q : Label) (hq : spin P x = q.val)
    (hd : den L q.val ≠ 0)
local notation "o" => (angular a p L q)
include R hq
theorem scalar_comp {f : X → ℝ} (hf : DifferentiableAt ℝ f q.val) (i : I4) :
    Scalar F i x (fun y => f (spin P y)) (fderiv ℝ f q.val (dirs a p L q.val i).2) := by
  rw [← hq] at hf ⊢
  have hp : DifferentiableAt ℝ (spin P) x := R.smoothP.snd.differentiableAt (by norm_num)
  refine ⟨hf.comp x hp,?_⟩
  change fderiv ℝ (f ∘ spin P) x (F i x) = _
  rw [fderiv_comp _ hf hp,ContinuousLinearMap.comp_apply,← R.dir_spin]
  rfl

theorem H_rate (i : I4) :
    Scalar F i x (fun y => H a p (spin P y)) (![0,0,o 1,o 2] i) := by
  have hs := R.scalar_comp q hq ((H_smooth a p 1).differentiable le_rfl q.val) i
  refine ⟨hs.diff,hs.eq.trans ?_⟩
  fin_cases i
  · exact map_zero _
  · exact A_H a p L q
  · rfl
  · rfl

include hd
theorem k_rate (i : I4) :
    Scalar F i x (fun y => k L (spin P y)) (![0,o 4,o 5,-o 3*o 6] i) := by
  have hs := R.scalar_comp q hq ((smooth_k R.smoothL hd).differentiableAt (by simp)) i
  refine ⟨hs.diff,?_⟩
  fin_cases i
  · exact hs.eq.trans (map_zero _)
  · exact hs.eq
  · exact hs.eq
  · have ht := R.dUk
    rw [hq] at ht
    exact ht

theorem m_rate (i : I4) :
    Scalar F i x (fun y => m a p L (spin P y))
      (![0,fderiv ℝ (m a p L) q.val (A L q.val),fderiv ℝ (m a p L) q.val (V a p L q.val),
        o 0*(o 3-2)-(o 6)^2] i) := by
  have hs := R.scalar_comp q hq (diff_m R.ha p R.smoothL q hd) i
  refine ⟨hs.diff,?_⟩
  fin_cases i
  · exact hs.eq.trans (map_zero _)
  · exact hs.eq
  · exact hs.eq
  · have ht := R.dUm
    rw [hq] at ht
    exact ht

end Polar
end Twisted.EndFrame

/-! The brackets and all their derivatives in the inward radial jet.
The coefficients are evaluated at the physical spin label on each end. -/
set_option synthInstance.maxSize 2048
namespace Twisted.EndFrame
open Atlas Atlas.Moving Filter Topology
open Inward.Point (bracket)
open Inward (radialJet)
open Glide Schedule Spin Hopf.AngularCharts
variable {F : Fields} {i : I4} {x : X}

theorem scalar_neg {f : X → ℝ} {a : ℝ} (h : Scalar F i x f a) :
    Scalar F i x (fun y => -f y) (-a) := by
  have hz : Scalar F i x (fun _ => 0) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  simpa only [zero_sub] using hz.sub h

theorem scalar_bracket {f g h : X → ℝ} {a b d : ℝ}
    (hf : Scalar F i x f a) (hg : Scalar F i x g b) (hh : Scalar F i x h d)
    (j l r : I4) :
    Scalar F i x (fun y => bracket (f y) (g y) (h y) j l r) (bracket a b d j l r) := by
  have hz : Scalar F i x (fun _ => 0) 0 := ⟨differentiableAt_const _,by simp [dir]⟩
  revert j l r
  apply Twisted.forallFour <;> apply Twisted.forallFour <;> apply Twisted.forallFour <;>
    first | exact hz | exact hf | exact hg | exact hh | exact scalar_neg hf |
      exact scalar_neg hg | exact scalar_neg hh

variable {u ρ B : ℝ} {G : ℕ → ℝ → Prop} {Y : Adaptive u ρ B G} (e : Y.Active)
    {n : ℕ} {j : Bool} {c : Chart} (h : Ready Y n) (hx : strip j c x)
    (ε r : ℝ)
local notation "T" => (E e n j c)
local notation "D" => (Z e n j c)
local notation "P" => (pole e n j c)
local notation "L" => (shift Y j n)
local notation "p" => (amplitude n)
include h hx

theorem jet_brackets (q : Label) (hq : spin P x = q.val) :
    ∃ a b : ℝ, let A := radialJet ε r (P x).1 (angular (u^2) p L q) a b
              (∀ i s l, D i s l x = A.B i s l) ∧
              ∀ i s l t, Scalar T i x (D s l t) (A.dB i s l t) := by
  have R := polar e h hx
  have hd := (h.positive j q).ne'
  refine ⟨fderiv ℝ (m (u^2) p L) q.val (A L q.val),
    fderiv ℝ (m (u^2) p L) q.val (V (u^2) p L q.val),?_,?_⟩
  · intro i s l
    unfold Z structureTable
    rw [hq]
    rfl
  · intro i s l t
    exact scalar_bracket (R.k_rate q hq hd i) (R.H_rate q hq i) (R.m_rate q hq hd i) s l t

theorem jet_brackets_pole {t : ℝ} (ht : regular t) (q : Label)
    (hp : SamePoint ((e.chart n).chart t q) ((e.chart n).point t q) c x) :
    ∃ a b : ℝ, let A := radialJet ε r (P x).1
                 (angular (u^2) p L (Metric10.Q (data Y n) j q)) a b
              (∀ i s l, D i s l x = A.B i s l) ∧
              ∀ i s l w, Scalar T i x (D s l w) (A.dB i s l w) :=
  jet_brackets e h hx ε r _ (congrArg Prod.snd (pole_read e n j c ht q hp))

end Twisted.EndFrame

/-! Uniform control of the exact background curvature in the two
physical end frames, down to arbitrarily small positive depth. -/
set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted Filter Topology Schedule Spin
open TiltBound (depth Valid sample width)
open ScaledBlocks (mass)
open EndFrame (jet_brackets_pole select_chart E_local ready_eventual angular_eventual Z)

theorem uniform_back :
    ∃ b : ℝ, 0 < b ∧ ∀ {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active) {ε : ℝ} (he : Valid ε), ∀ᶠ n in atTop, ∀ j t, regular t →
      depth j t < b → ∀ q : Label, let p := Probe.side j (sample he e n (t,q.val))
                                    let w := FamCollar.weight ε (tolerance n) (depth j t)
                                    (∀ κ, Model κ (depth j t) w (fun v => p.B v v)) ∧
                                      ∀ v, 1/104 * mass (depth j t) w v ≤ p.B v v := by
  obtain ⟨b,δ,hb,hδ,hs⟩ := stable
  refine ⟨min b 1,lt_min hb zero_lt_one,?_⟩
  intro u ρ B Q Y e ε he
  filter_upwards [ready_eventual Y,angular_eventual Y δ hδ]
    with n hn ho j t ht ht' q
  have hx : 0 < depth j t := by
    cases j
    · exact ht.1
    · exact sub_pos.mpr ht.2
  obtain ⟨hb',h₁⟩ := lt_min_iff.mp ht'
  obtain ⟨c,x,hp,hc,_⟩ := select_chart e n j ht q h₁
  obtain ⟨a,d,hB,hD⟩ := jet_brackets_pole e hn hc ε (tolerance n) ht q hp
  have hχ := he.2 _ _ (tol_pos n) hx
  have hw := hχ.weight_pos (FamCollar.χ_pos ε (tolerance n) hx)
  have hu := hs _ hx hb'.le _ _ _ hχ hw _ (ho j (Metric10.Q (EndFrame.data Y n) j q))
  have hf := field_curvature e (ε:=fun _ => ε) (width he) tol_pos n ht q hp j hn hc
    _ a d (Z e n j c) (E_local e hn hc) hB hD hw
  exact ⟨fun κ => (funext hf).symm ▸ hu.1 κ,fun v => (hu.2 v).trans_eq (hf v).symm⟩

end Twisted.Inward

set_option synthInstance.maxSize 2048
namespace Twisted.Inward
open Weighted LeafChart Filter Topology FamCollar Schedule Spin
open TiltBound (Valid depth width sample MidControl Middle raise_rows)
open ScaledBlocks (mass)
open Twisted.Profile (dot)
open Metric10.PolarRows (Ordinary)
variable {ε r t x D κ C a R u ρ B : ℝ}

def OrdinaryBound (u ρ : ℝ) (he : Valid ε) : Prop :=
  ∃ C b : ℝ, 0 < b ∧ ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
    (e : Y.Active), ∀ᶠ n in atTop, ∀ j t, regular t → depth j t < b → ∀ q : Label,
      Ordinary C (depth j t) (Probe.side j (sample he e n (t,q.val))).H

theorem all_ends (he : Valid ε) (h : OrdinaryBound u ρ he) :
    ∃ C R b : ℝ, 0 < b ∧ ∀ {B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q}
      (e : Y.Active), ∀ᶠ n in atTop, ∀ j t, regular t → depth j t < b → ∀ q : Label,
        Local C R (depth j t) (FamCollar.weight ε (tolerance n) (depth j t))
          (Probe.side j (sample he e n (t,q.val))) := by
  obtain ⟨C,b,hb,h⟩ := h
  obtain ⟨M,R,_,_,hm⟩ := axial
  obtain ⟨a,ha,hh⟩ := uniform_back
  refine ⟨max M C,R,min b (min a First9.width),
    lt_min hb (lt_min ha First9.width_spec.1),?_⟩
  intro B Q Y e
  filter_upwards [h e,hh e he,EndFrame.ready_eventual Y] with n h₁ h₂ h₃ j t ht hd q
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hd
  obtain ⟨hd',hs⟩ := lt_min_iff.mp hv
  exact local_of_bounds (pos ht j).le (weight_pos he (tol_pos n) (pos ht j)).le
    (hm e he n h₃ j t ht hs q) (h₁ j t ht hu q)
    (Actual.stationary_side e (ε:=fun _ => ε) (width he) tol_pos n ht q (h₃.orient _ _) j)
    (h₂ j t ht hd' q).1

theorem assembly (hm : EndMargin Geo.base ρ) (hρ : 0 < ρ) (hs : ρ < 1/4)
    (hu : 0 < u) (hd : u < ρ/2) (he : Valid ε)
    (h : OrdinaryBound u ρ he) : Atlas.StandardTarget := by
  obtain ⟨C₁,R₁,b,hb,h₁⟩ := all_ends he h
  let a := min b 1 / 2
  have ha : 0 < a := half_pos (lt_min hb one_pos)
  have hb' : a < min b 1 := half_lt_self (lt_min hb one_pos)
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp hb'
  obtain ⟨k,C₂,R₂,hk,h₂⟩ := TiltBound.on_bands u ρ he a ha ha₂
  obtain ⟨C₀,hC₀,h₀⟩ := Metric10.CoreBack.uniform hu
  let C := max C₀ (max C₁ C₂)
  let R := max R₁ R₂
  let κ := min k (1/100)
  have hk' : 0 < κ := lt_min hk (by norm_num)
  have hC' : 0 ≤ C := hC₀.trans (le_max_left _ _)
  obtain ⟨Y,e⟩ := activated (Q:=fun _ _ => True) (R + ceilingLoss κ C) hu hρ hs hd
    (fun _ => Eventually.of_forall (fun _ _ => trivial))
  refine e.estimated (ε:=fun _ => ε) (width he) tol_pos hm tol_limit hk' hC' ?_
  filter_upwards [h₀,h₁ e,h₂ e,Actual.kills_eventual e (ε:=fun _ => ε) (width he) tol_pos]
    with n hcenter hend hmid hkill
  have hr : Regions C κ R a ε (tolerance n) (sample he e n) := by
    constructor
    · intro i t ht ht' q
      exact (hend i t ht (ht'.trans_lt ha₁) q).mono (pos ht i).le
        (weight_pos he (tol_pos n) (pos ht i)).le
        ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
    · intro t ht hl hr q
      exact (hmid t ht hl hr q).mono (min_le_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)
  exact ⟨hcenter e (min_le_right _ _) (le_max_left _ _) he.1 (tol_pos n),hkill,
    fun _ ht => hr.bound ⟨ha,ha₂.le⟩ ht,fun _ ht => hr.patches he (tol_pos n) ⟨ha,ha₂.le⟩ ht⟩

theorem standard_of_ordinary
    (h : ∀ {u ρ ε : ℝ}, 0 < u → ∀ he : Valid ε, OrdinaryBound u ρ he) : Atlas.StandardTarget := by
  obtain ⟨ρ,u,hm,hρ,hs,hu,hd,_⟩ := physical_selection
  obtain ⟨ε,he⟩ := TiltBound.exists_valid
  exact assembly hm hρ hs hu hd he (h hu he)

end Twisted.Inward

/-! The local first variation bound gives the exact non-radial row
    requirement on the actual pencil in the global assembly. -/
namespace Twisted.Inward
open TiltBound (Valid)

theorem ordinary_of_chart {u ρ ε C δ : ℝ}
    (hd : 0 < δ) (h : ChartRows u C δ) (he : Valid ε) : OrdinaryBound u ρ he := by
  obtain ⟨a,ha,_,h₁⟩ := ordinary_transfer hd h
  refine ⟨C,a,ha,?_⟩
  intro B Q Y e
  filter_upwards [h₁ e] with n hn j t ht hx q
  exact hn he j t ht hx.le q

end Twisted.Inward

/- In either inward frame the two normal axes are precisely the affine
vertical tangent space, without approximating the angular gluing. -/
namespace Twisted.Metric10.PolarRows
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology
section
open EndFrame (frame coords radial coform_at)
open TiltBound (depth)
variable {a p ε b : ℝ} {G : Gluing a p} {A : ℝ → Label ≃ Label} {c : Chart} {x : X}

lemma vertical_tangent (c : Chart) {x : X} (hw : Atlas.w x ≠ 0) (v : X) :
    Core.tangent (labelValue c x) (fderiv ℝ (ambientCoords c) x v).2 = 0 ↔
      v 0 = 0 ∧ v 1 = 0 := by
  let q := labelValue c x
  let w := (fderiv ℝ (ambientCoords c) x v).2
  have he : σ₃ q w^2 + σ₂ q w^2 = (v 0 ^2+v 1 ^2)/Core.D c x^4 :=
    RoundAtlas.base_length c hw v
  have hp := pow_ne_zero 4 (Core.D_pos c x).ne'
  constructor
  · intro h
    have h₃ : σ₃ q w = 0 := congrFun h 0
    have h₂ : σ₂ q w = 0 := congrFun h 1
    rw [h₃,h₂,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    have hl := (div_eq_zero_iff.mp he.symm).resolve_right hp
    constructor <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  rintro ⟨h₀,h₁⟩
  simp only [h₀,h₁,zero_pow (by decide : 2 ≠ 0),zero_add,zero_div] at he
  have h₃ : σ₃ q w = 0 := by nlinarith [sq_nonneg (σ₂ q w)]
  have h₂ : σ₂ q w = 0 := by nlinarith [sq_nonneg (σ₃ q w)]
  change Core.tangent q w = 0
  funext i;fin_cases i <;> simp [Core.tangent,h₃,h₂]

lemma vert_iff (hi : SmoothInverse A) (ht : Ends A G) (hg : Strict G)
    (ho : ∀ t : ℝ, ∀ q : Label, 0 < orient G (t,q.val)) (ε b : ℝ)
    (hw : Atlas.w x ≠ 0) (hd : chartDepth c x < 1/2) (v : X) :
    (frame c.2 (axes G A ε b c x v) 2 = 0 ∧ frame c.2 (axes G A ε b c x v) 3 = 0) ↔
      v 0 = 0 ∧ v 1 = 0 := by
  let z := fderiv ℝ (inverseMap A c) x v
  obtain ⟨s,hs,hv,_,hl,hp⟩ := end_path hi ht c hw hd v
  let q := Q G c.2 (s 0)
  let w := dQ G c.2 (s 0) z.2
  have hh : depth c.2 (time c x) = chartDepth c x := (chartDepth_eq c hw).symm
  have hf : frame c.2 (axes G A ε b c x v) =
      coords a p ε b (chartDepth c x) (l G c.2) q (radial c.2 z.1) w := by
    simp only [axes,if_neg hw,regBasis,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      inverseMap_eq A c hw,← hs]
    rw [← hh]
    exact coform_at hg ε b (time_regular c hw) c.2 (by linarith)
      (s:=s) (v:=z) hv (ho _ _)
  have hu := (push_forms ht c.2 hv).1
  rw [hp,hl] at hu
  let Y := label c x hw
  let V := Core.tangent Y.val (fderiv ℝ (ambientCoords c) x v).2
  let θ := -(2*shift G c.2 (s 0))
  have hh' : warp a p Y.val V = Pole.rotate θ ![alpha a p q.val w,beta a p q.val w] := hu
  have hn := (Real.sqrt_pos.mpr (coeff_pos ε b (depth_reg c hw))).ne'
  rw [hf,← vertical_tangent c hw v]
  change (Real.sqrt (coeff ε b (chartDepth c x))*beta a p q.val w = 0 ∧
      alpha a p q.val w = 0) ↔ V=0
  rw [mul_eq_zero,or_iff_right hn]
  constructor
  · rintro ⟨hβ,hα⟩
    apply warped_inj a p Y
    rw [hh',hβ,hα]
    ext i;fin_cases i <;> simp [Pole.rotate]
  intro hz
  have he := congrArg (Pole.rotate (-θ)) hh'.symm
  rw [Pole.rotate_add,neg_add_cancel,Pole.rotate_zero,hz] at he
  have hz' : Pole.rotate (-θ) (warp a p Y.val 0) = 0 := by
    ext i;fin_cases i <;> simp [Pole.rotate,warp]
  rw [hz'] at he
  exact ⟨congrFun he 1,congrFun he 0⟩
end

/- Estimates for normalized affine directions. -/
section
open CoreBack (scale scale_pos scale_smooth)
def pairAt (g : M) (v w : X) := ∑ i, ∑ j, g i j * v i * w j

def observed (g : M) (L₀ : ℝ) (v : X) : ℝ × X :=
  ((pairAt g v v)⁻¹,fun k => pairAt g (Atlas.e k) v / L₀)

def observation (a : ℝ) (c : Chart) (q : ℝ × T × X) : ℝ × X :=
  observed (gjet a c (q.1,q.2.1)).1 (scale c q.2.1.1.2) q.2.2

lemma pair_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M} {v w : E → X} (hf : ContDiff ℝ 1 f)
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (fun q => pairAt (f q) (v q) (w q)) := by
  unfold pairAt
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (((contDiff_pi.mp (contDiff_pi.mp hf i) j).mul (contDiff_pi.mp hv i)).mul (contDiff_pi.mp hw j))

variable {a : ℝ} (ha : 0 < a) (c : Chart)
include ha

lemma conn_core {x : X} (hx : Atlas.w x=0) (p : ℝ) :
    conn a p c x = CoreBack.pol a p c x := by
  have he (v : X) : connLength a p c v x = CoreBack.tr a p c v x := by
    have hc : ContDiff ℝ ∞ (connLength a p c v) :=
      (CoreRow.connLength_joint ha c v).comp (f:=fun y : X => (p,y)) (contDiff_const.prodMk contDiff_id)
    exact (CoreBack.taylor ha p c v hx hc).eq
  funext i j
  have h : frameMix (Atlas.e i) (Atlas.e j) 1 1 = Atlas.e i + Atlas.e j := by ext; simp [frameMix]
  simp only [conn,CoreBack.pol,he,h]

lemma pair_positive {x : X} (hx : Atlas.w x=0) (p : ℝ) {v : X} (hv : v ≠ 0) :
    0 < pairAt (conn a p c x) v v := by
  have h := (conn_pos ha c hx p).2 v hv
  convert h using 1
  simp only [pairAt,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = v i * (conn a p c x i j * v j)
  ring

lemma normal_read {x : X} (hx : Atlas.w x=0) (p : ℝ) (v : X) {k : I4} (hk : 2 ≤ k.val) :
    pairAt (conn a p c x) (Atlas.e k) v / scale c x = v k := by
  have he (j : I4) : conn a p c x k j = if k=j then scale c x else 0 := by
    rw [conn_core ha c hx,CoreBack.pol_at a p c hx]
    simp [core,CoreBack.baseZ_zero c x hk,RoundAtlas.extended,hx,CoreBack.scale_eq,fiberScale_eq,
      show ¬k<2 by intro hy;exact hk.not_gt hy]
  simp [pairAt,Atlas.e,mul_ite,he,ite_mul]
  field_simp [(scale_pos c x).ne']

lemma observe_smooth {t : T} {v : X} (hx : Atlas.w t.1.2=0) (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (observation a c) (0,t,v) := by
  let g := fun q : ℝ × T × X => (gjet a c (q.1,q.2.1)).1
  let V := fun q : ℝ × T × X => q.2.2
  have hg : ContDiff ℝ 1 g := (contDiff_infty.mp (g_smooth ha c) 1).fst.comp
    (contDiff_fst.prodMk contDiff_snd.fst)
  have hu : ContDiff ℝ 1 V := contDiff_snd.snd
  have hl : ContDiff ℝ 1 (fun q : ℝ × T × X => scale c q.2.1.1.2) :=
    (contDiff_infty.mp (scale_smooth c) 1).comp contDiff_snd.fst.fst.snd
  have hp : pairAt (g (0,t,v)) (V (0,t,v)) (V (0,t,v)) ≠ 0 := by
    simpa [g,V,gjet,path,jet] using (pair_positive ha c hx t.1.1 hv).ne'
  exact ((pair_smooth hg hu hu).contDiffAt.inv hp).prodMk
    (contDiffAt_pi.mpr fun i => ((pair_smooth hg (contDiff_const (c:=Atlas.e i)) hu).contDiffAt.div
      hl.contDiffAt (scale_pos c _).ne'))
end

/- Uniform norm estimates for unit vectors and for the vertical
coordinates of vectors orthogonal to the affine fiber. -/
section
open CoreBack (scale)
def directions (L : ℝ) : Set T :=
  (Set.Icc 0 1 ×ˢ (ball ∩ {x | Atlas.w x=0})) ×ˢ
    (Metric.closedBall 0 L ×ˢ Metric.closedBall 0 L)

lemma observe_bound {a : ℝ} (ha : 0 < a) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ directions L, ∀ r : ℝ, 0 < r → r < δ →
    ∀ c : Chart, ∀ v ∈ Metric.sphere (0:X) 1,
    |(pairAt (gjet a c (r,t)).1 v v)⁻¹| ≤ C ∧
    ∀ k : I4, 2 ≤ k.val → pairAt (gjet a c (r,t)).1 (Atlas.e k) v = 0 → |v k| ≤ C*r := by
  have hK : IsCompact (directions L) :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
      (isClosed_eq w_smooth.continuous continuous_const))).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let f := fun q : ℝ × T × X => fun c : Chart => observation a c q
  have hf (t : T × X) (ht : t ∈ directions L ×ˢ Metric.sphere (0:X) 1) :
      ContDiffAt ℝ 1 f (0,t) := by
    apply contDiffAt_pi.mpr; intro c
    apply observe_smooth (t:=t.1) (v:=t.2) ha c ht.1.1.2.2
    have h := ht.2
    rw [Metric.mem_sphere,dist_zero_right] at h
    exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  obtain ⟨C,hC,δ,hδ,he⟩ := compact_bound (hK.prod (isCompact_sphere _ _)) f hf
  refine ⟨C,hC,δ,hδ,?_⟩
  intro t ht r hr hr' c v hv
  obtain ⟨h₁,h₂⟩ := he (t,v) ⟨ht,hv⟩ r (by rwa [abs_of_pos hr])
  have hb := (norm_le_pi_norm (f (r,t,v)) c).trans h₁
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hb
  refine ⟨hb.1,?_⟩
  intro k hk hz
  have h' := (norm_le_pi_norm (f (r,t,v)-f (0,t,v)) c).trans h₂
  rw [Prod.norm_def,max_le_iff,abs_of_pos hr] at h'
  have h := (norm_le_pi_norm _ k).trans h'.2
  change ‖pairAt (gjet a c (r,t)).1 (Atlas.e k) v / scale c t.1.2 -
    pairAt (gjet a c (0,t)).1 (Atlas.e k) v / scale c t.1.2‖ ≤ _ at h
  have hu : (gjet a c (0,t)).1 = conn a t.1.1 c t.1.2 := by simp [gjet,path,jet]
  rw [hz,zero_div,zero_sub,norm_neg,hu,normal_read ha c ht.1.2.2 _ _ hk,Real.norm_eq_abs] at h
  exact h

lemma normalize {g : M} {C r : ℝ} (hC : 0 ≤ C)
    (h : ∀ v ∈ Metric.sphere (0:X) 1,
      |(pairAt g v v)⁻¹| ≤ C ∧
      ∀ k : I4, 2 ≤ k.val → pairAt g (Atlas.e k) v = 0 → |v k| ≤ C*r)
    (hr : 0 < r) {v : X} (hv : pairAt g v v = 1) :
    ‖v‖ ≤ Real.sqrt C ∧
    ∀ k : I4, 2 ≤ k.val → pairAt g (Atlas.e k) v = 0 → |v k| ≤ (Real.sqrt C*C)*r := by
  have hn : v ≠ 0 := by intro he; simp [he,pairAt] at hv
  have hp := norm_pos_iff.mpr hn
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0:X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right];exact norm_smul_inv_norm (𝕜:=ℝ) hn
  have hl (w : X) : pairAt g w u = ‖v‖⁻¹ * pairAt g w v := by
    simp only [pairAt,u,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    poly_close
  have hd : pairAt g u v = ‖v‖⁻¹ * pairAt g v v := by
    simp only [pairAt,u,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    poly_close
  obtain ⟨ha,hb⟩ := h u hu
  rw [hl,hd,hv,mul_one,← sq,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg _)] at ha
  have hs := (Real.le_sqrt hp.le hC).mpr ha
  refine ⟨hs,?_⟩
  intro k hk hz
  have he := hb k hk (by rw [hl,hz,mul_zero])
  change |‖v‖⁻¹ * v k| ≤ C*r at he
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right hs (mul_nonneg hC hr.le))
end

/- An inverse coframe has exact vertical first two columns. Its
horizontal columns are orthogonal to every vertical coordinate. -/
section
open CoreRow (Axes flip sign)
open EndFrame (frame frame_dot)
open Schedule.Spin

structure Adapted (g : M) (W : Axes) : Prop where
  unit : ∀ i, pairAt g (W i) (W i) = 1
  vertical : ∀ i : I4, i.val < 2 → W i 0 = 0 ∧ W i 1 = 0
  horizontal : ∀ i k : I4, 2 ≤ i.val → 2 ≤ k.val → pairAt g (Atlas.e k) (W i) = 0

lemma adapted {u ρ B ε b : ℝ} {F : ℕ → ℝ → Prop} {Y : Adaptive u ρ B F} (e : Y.Active)
    (n : ℕ) (ho : ∀ t : ℝ, ∀ q : Label, 0 < orient
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (t,q.val))
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X}
    (hw : Atlas.w x ≠ 0) (hd : chartDepth c x < 1/2) (W : Axes)
    (hW : ∀ i, frame c.2 (e.basis n ε b c x (W i)) = Atlas.e i) :
    Adapted (e.background n ε b c x) W := by
  have ht := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  have hg := plan_strict (Y.x n) (Adaptive.Active.bound Y n)
  have hm := normalized (sq_pos_of_pos Y.hu) _ (e.diffeo n).2 hε hb ho
  let L := fun v => frame c.2 (e.basis n ε b c x v)
  have hl (i : I4) : L (W i) = Atlas.e i := hW i
  have hv (v : X) : (L v 2 = 0 ∧ L v 3 = 0) ↔ v 0 = 0 ∧ v 1 = 0 :=
    vert_iff (e.diffeo n).2 ht hg ho ε b hw hd v
  have hp (v w : X) : pairAt (e.background n ε b c x) v w = PureTrace.dot (L v) (L w) :=
    (hm.metric c x v w).symm.trans (frame_dot c.2 _ _).symm
  constructor
  · intro i
    rw [hp,hl]
    fin_cases i <;> simp [PureTrace.dot,Atlas.e]
  · intro i hi
    apply (hv _).mp
    rw [hl]
    fin_cases i <;> simp at hi <;> simp [Atlas.e]
  intro i k hi hk
  have hz := (hv (Atlas.e k)).mpr (by fin_cases k <;> simp at hk <;> simp [Atlas.e])
  rw [hp,hl]
  fin_cases i <;> simp at hi <;> simp [PureTrace.dot,Atlas.e,hz.1,hz.2]

def projection (W : Axes) : Axes := fun i =>
  if i.val < 2 then W i else foot (W i)

lemma projection_compatible {g : M} {W : Axes} (h : Adapted g W) :
    CompatibleAxes (projection W) := by
  intro i
  have h₀ := h.vertical 0 (by decide)
  have h₁ := h.vertical 1 (by decide)
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [projection,foot,pack,Atlas.z,CoreRow.flip_apply,sign,h₀.1,h₀.2,h₁.1,h₁.2]

lemma projection_bounds {g : M} {W : Axes} (h : Adapted g W) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hB : ∀ v ∈ Metric.sphere (0:X) 1,
      |(pairAt g v v)⁻¹| ≤ C ∧
      ∀ k : I4, 2 ≤ k.val → pairAt g (Atlas.e k) v = 0 → |v k| ≤ C*r) :
    ‖projection W‖ ≤ Real.sqrt C ∧ ‖W - projection W‖ ≤ (Real.sqrt C * C)*r := by
  have ht (i : I4) := normalize hC hB hr (h.unit i)
  constructor
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [projection]
    split
    · exact (ht i).1
    have ha := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mp (ht i).1
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro k
    fin_cases k
    · exact ha 0
    · exact ha 1
    · change ‖(0:ℝ)‖ ≤ _;rw [norm_zero];positivity
    · change ‖(0:ℝ)‖ ≤ _;rw [norm_zero];positivity
  have hn : 0 ≤ (Real.sqrt C * C)*r := by positivity
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  rw [Pi.sub_apply,projection]
  split
  · rw [sub_self,norm_zero]; exact hn
  next hi =>
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro k
    fin_cases k
    · simpa [foot,pack,Atlas.z] using hn
    · simpa [foot,pack,Atlas.z] using hn
    · change ‖W i 2 - (0:ℝ)‖ ≤ _
      rw [sub_zero,Real.norm_eq_abs]
      exact (ht i).2 _ (by decide) (h.horizontal i _ (by omega) (by decide))
    · change ‖W i 3 - (0:ℝ)‖ ≤ _
      rw [sub_zero,Real.norm_eq_abs]
      exact (ht i).2 _ (by decide) (h.horizontal i _ (by omega) (by decide))
end

/- Ordinary covariant curvature rows on both end strips. The constants
are independent of the choice of return data and flattening width. -/

open Schedule.Spin
open CoreRow (Axes)
open TiltBound (Valid)

theorem adapted_estimate {u : ℝ} (hu : 0 < u) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)
      (n : ℕ) {ε b r : ℝ}, 0 < ε → 0 < b → 0 < r → r < δ →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x = 0 →
    ∀ y, chartDepth c y < First9.width → ‖y-x‖ ≤ L*r →
    ‖jet (e.background n ε b) c y - jet (conn (u^2) (amplitude n)) c y‖ ≤ L*r →
    ∀ W : Axes, Adapted (e.background n ε b c y) W →
      Ordinary C r (coordinates (H (e.background n ε b) (e.first n) c y) W) := by
  obtain ⟨D,hD,s,hs,hd⟩ := observe_bound (sq_pos_of_pos hu) L
  let M := max L (max (Real.sqrt D) (Real.sqrt D*D))
  obtain ⟨C,hC,t,ht,h⟩ := jet_estimate hu M
  refine ⟨C,hC,min s t,lt_min hs ht,?_⟩
  intro ρ B Q Y e n ε b r hε hb hr hr' c x hx hw y hu' hy hj W hW
  obtain ⟨v,hv,eqv⟩ := factor hr hy
  obtain ⟨E,hE,eqE⟩ := factor hr hj
  let z : T := ((amplitude n,x),v,E)
  have hz : z ∈ directions L := ⟨⟨CoreRow.amplitude_unit n,hx,hw⟩,hv,hE⟩
  have he : (gjet (u^2) c (r,z)).1 = e.background n ε b c y := by
    have hjet : gjet (u^2) c (r,z) = jet (e.background n ε b) c y := by
      rw [eqE,eqv];rfl
    exact congrArg Prod.fst hjet
  have H₀ := hd z hz r hr (lt_min_iff.mp hr').1 c
  rw [he] at H₀
  obtain ⟨h₁,h₂⟩ := projection_bounds hW hD hr H₀
  have hm : L*r ≤ M*r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  exact h e n hε hb hr (lt_min_iff.mp hr').2 c x hx hw y hu' (hy.trans hm) (hj.trans hm)
    (projection W) (projection_compatible hW) (h₁.trans ((le_max_left _ _).trans
      (le_max_right _ _))) W (h₂.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hr.le))

theorem ordinary {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ {ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active),
    ∀ᶠ n in atTop, ∀ {ε b : ℝ}, Valid ε → 0 < b →
    ∀ c : Chart, ∀ x ∈ ball, Atlas.w x ≠ 0 → chartDepth c x < δ →
    ∀ W : Axes, (∀ i, EndFrame.frame c.2 (e.basis n ε b c x (W i)) = Atlas.e i) →
      Ordinary C (chartDepth c x) (coordinates (H (e.background n ε b) (e.first n) c x) W) := by
  obtain ⟨L,_,hl⟩ := projection_bound
  obtain ⟨M,_,hm⟩ := actual_jet hu
  obtain ⟨C,hC,δ,hδ,h⟩ := adapted_estimate hu (max L M)
  refine ⟨C,hC,min δ First9.width,lt_min hδ First9.width_spec.1,?_⟩
  intro ρ B Q Y e
  filter_upwards [hm e,orient_eventual Y] with n hn ho ε b hε hb c x hx hw hd W hW
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  have hr := (depth_reg c hw).1
  have hh : chartDepth c x < 1/2 := by linarith [First9.width_spec.2.1]
  exact h e n hε.1 hb hr h₁ c (foot x) (foot_ball hx) (foot_zero x) x h₂
    ((hl c x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    ((hn hε hb c x hx hw hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))
    W (adapted e n ho hε.1 hb c hw hh W hW)
end Twisted.Metric10.PolarRows

/-! The uniform ordinary estimate holds in the actual six by six probe.
    The assembly has no remaining chart or curvature hypotheses. -/
namespace Twisted.Inward
open TiltBound (Valid)

theorem ordinary_bound {u ρ ε : ℝ} (hu : 0 < u) (he : Valid ε) : OrdinaryBound u ρ he := by
  obtain ⟨C,_,δ,hd,h⟩ := Metric10.PolarRows.ordinary hu
  exact ordinary_of_chart (C:=C) hd h he

theorem standard_target : Atlas.StandardTarget :=
  standard_of_ordinary ordinary_bound

/-! The two end estimates and ordinary-row bound close the construction. -/
theorem existence : Atlas.StandardTarget := standard_target

end Twisted.Inward

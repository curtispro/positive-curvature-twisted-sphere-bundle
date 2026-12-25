import Section4

/-! Local reconstruction of the minimized coefficient. On the regular
set it is enough to identify a continuous field of curvature blocks and
their first derivatives. The inverse bound need not persist at a core. -/

noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas PureTrace ScaledBlocks Filter Topology

theorem size_smul (v : Vec) (r : ℝ) : size (r • v) = r^2 * size v := by
  simp [size,Pi.smul_apply,mul_pow,Finset.mul_sum]

theorem compact_coercivity {s : Set Triple} {B : Triple → Quadratic}
    (hs : IsCompact s) (hne : s.Nonempty)
    (hp : ∀ y ∈ s, ∀ v : Vec, v ≠ 0 → 0 < B y v v)
    (hb : ContinuousOn (fun z : Triple × Vec => B z.1 z.2 z.2) (s ×ˢ Set.univ)) :
    ∃ D : ℝ, ∀ y ∈ s, ∀ v, size v ≤ D * B y v v := by
  let S := Metric.sphere (0 : Vec) 1
  have hS : IsCompact S := isCompact_sphere (0 : Vec) 1
  have hn : S.Nonempty := ⟨1, by simp [S]⟩
  have hv : Continuous size := by unfold size; fun_prop
  have ht : ContinuousOn (fun z : Triple × Vec => size z.2 / B z.1 z.2 z.2) (s ×ˢ S) := by
    apply (hv.comp continuous_snd).continuousOn.div
      (hb.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
    intro z hz
    apply (hp z.1 hz.1 z.2 _).ne'
    intro he
    have hh : z.2 ∈ S := hz.2
    simp [S,he] at hh
  obtain ⟨z,_,hmax⟩ := (hs.prod hS).exists_isMaxOn (hne.prod hn) ht
  let D := size z.2 / B z.1 z.2 z.2
  refine ⟨D,fun y hy v => ?_⟩
  by_cases hz : v = 0
  · simp [hz,size]
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hmem : r • v ∈ S := by
    rw [show S = Metric.sphere (0:Vec) 1 from rfl, Metric.mem_sphere,dist_zero_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have hd : size (r • v) / B y (r • v) (r • v) ≤ D :=
    hmax (a := (y,r • v)) ⟨hy,hmem⟩
  have hk := (div_le_iff₀ (hp y hy _ (smul_ne_zero hr.ne' hz))).mp hd
  rw [size_smul,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hk
  exact le_of_mul_le_mul_left (hk.trans_eq (by ring)) (sq_pos_of_pos hr)

variable {κ M : ℝ} {d : Data} {c : Chart} {x : Triple}

/-- A single neighborhood at a regular flat. The tangent loss
is the explicitly computed Schur complement. -/
structure Patch (d : Data) (κ M : ℝ) (c : Chart) (x : Triple) where
  t : ℝ
  q : Label
  regular : Twisted.regular t
  chart : SamePoint (d.b.chart t q) (d.b.point t q) c x.1
  linear : ∀ k, Variation k → deriv (frameSection d.g k 0 c x) 0 = d.b.lin k t q
  s : Set Triple
  compact : IsCompact s
  around : s ∈ 𝓝 x
  P : Triple → Quadratic
  l : Triple → Vec →ₗ[ℝ] ℝ
  symm : ∀ y ∈ s, ∀ u v, P y u v = P y v u
  definite : ∀ y ∈ s, ∀ v, v ≠ 0 → 0 < P y v v
  entries : ∀ u v, ContinuousOn (fun y => P y u v) s
  row : ∀ v, ContinuousOn (fun y => l y v) s
  frames : ∀ y ∈ s, y ∈ unitFrames d.g c → ∃ A : Coframe d.g d.h₁ κ M c y.1,
    (∀ v, A.B v = P y v v) ∧ mixedRow A.H = l y
  value : d.Q t q ≤ quadraticAt d.g d.h₁ 0 c x - schurLoss (P x) (l x)

theorem Patch.joint (p : Patch d κ M c x) :
    ContinuousOn (fun z : Triple × Vec => p.P z.1 z.2 z.2) (p.s ×ˢ Set.univ) := by
  have ht : ContinuousOn (fun z : Triple × Vec =>
      LinearMap.toContinuousLinearMap (p.P z.1 z.2)) (p.s ×ˢ Set.univ) := by
    apply continuousOn_clm_apply.mpr
    intro v
    have hs : ContinuousOn (fun z : Triple × Vec =>
        LinearMap.toContinuousLinearMap (p.P z.1 v)) (p.s ×ˢ Set.univ) := by
      apply continuousOn_clm_apply.mpr
      intro u
      exact (p.entries v u).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact (hs.clm_apply continuous_snd.continuousOn).congr
      (fun z hz => p.symm z.1 hz.1 z.2 v)
  exact ht.clm_apply continuous_snd.continuousOn

def Patch.gap (p : Patch d κ M c x) (y : Triple) :=
  schurLoss (p.P y) (p.l y) +
    (quadraticAt d.g d.h₁ 0 c x - d.Q p.t p.q - schurLoss (p.P x) (p.l x))

theorem Patch.continuous_gap (p : Patch d κ M c x) : ContinuousOn p.gap p.s :=
  (schurLoss_continuousOn p.entries p.row p.definite).add continuousOn_const

theorem Patch.loss_le (p : Patch d κ M c x) (y : Triple) :
    schurLoss (p.P y) (p.l y) ≤ p.gap y := by
  unfold gap
  linarith only [p.value]

theorem Patch.regularAt (p : Patch d κ M c x) (hh : Variation d.h₁) :
    ∃ C D : ℝ, ∀ y ∈ p.s, y ∈ unitFrames d.g c →
      RegularAt d.g d.h₁ c y κ M (p.gap y) C D := by
  have hJ : Continuous (J₁ d.h₁ c) :=
    ((hh.continuous_eval c).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
      ((hh.continuous_eval c).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let e : Vec := Pi.single 3 1
  obtain ⟨a,ha⟩ := p.compact.bddAbove_image (p.entries e e)
  obtain ⟨b,hb⟩ := p.compact.bddAbove_image p.continuous_gap
  obtain ⟨r,hr⟩ := p.compact.bddAbove_image hJ.abs.continuousOn
  obtain ⟨D,hD⟩ := compact_coercivity p.compact ⟨x,mem_of_mem_nhds p.around⟩ p.definite p.joint
  let C := max (max a b) (max r M)
  refine ⟨C,D,?_⟩
  intro y hy hu
  obtain ⟨A,hB,hl⟩ := p.frames y hy hu
  have hp : ∀ v, 0 ≤ p.P y v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    exact (p.definite y hy v hv).le
  have hu' : M ≤ C := (le_max_right r M).trans (le_max_right _ _)
  refine ⟨A,p.P y,hB,⟨p.symm y hy,p.definite y hy,hD y hy,
    (ha ⟨y,hy,rfl⟩).trans ((le_max_left a b).trans (le_max_left _ _)),
    A.rows.flat, fun i j => (A.rows.all i j).trans hu',?_,
    (hb ⟨y,hy,rfl⟩).trans ((le_max_right a b).trans (le_max_left _ _))⟩,
    (hr ⟨y,hy,rfl⟩).trans ((le_max_left r M).trans (le_max_right _ _))⟩
  intro v hv
  rw [hl]
  have ht := (schur_minimum (p.symm y hy) hp (schurSolution_mem (p.P y) (p.l y))
    (schurSolution_stationary (p.l y) (p.definite y hy))).1 v hv
  have hg := p.loss_le y
  rw [schurLoss_eq (p.l y) (p.definite y hy)] at hg
  exact (neg_le_neg hg).trans ht

def Pointwise (d : Data) (κ M : ℝ) : Prop :=
  ∀ c x, x ∈ unitFrames d.g c → Atlas.w x.1 ≠ 0 →
    frameSection d.g d.h₁ 0 c x 0 ≤ 0 → Nonempty (Patch d κ M c x)

theorem Pointwise.regular (p : Pointwise d κ M) (hh : Variation d.h₁) :
    RegularCalculation d κ M := by
  intro c x hx hp hz
  obtain ⟨r⟩ := p c x hx hp hz
  obtain ⟨C,D,h⟩ := r.regularAt hh
  refine ⟨r.t,r.q,r.gap,C,D,r.regular,r.chart,r.continuous_gap.continuousAt r.around,
    by unfold Patch.gap; ring,r.linear,?_⟩
  filter_upwards [r.around] with y hy
  exact h y hy

end Twisted.Weighted
end

noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted
open Atlas ScaledBlocks Filter Topology

/-- The same weights control the linear term in the minimization problem.
No positive lower bound on an individual weight is required. -/
theorem row_square {w : Six → ℝ} {H : Six → Six → ℝ} {b M K : ℝ}
    (v : Vec) (hb : 0 < b) (hm : 0 ≤ M)
    (hf : w 5 = 0)
    (he : ∀ i j, |H i j| ≤ M * (w i + w j))
    (hK : b * ∑ i : Fin 5, (w i.castSucc * v i)^2 ≤ K) :
    (2 * mixedRow H v)^2 ≤ ((10*M)^2 / b) * K := by
  have hk : 0 ≤ K := le_trans (by positivity) hK
  have hl := (le_div_iff₀ hb).mpr ((mul_comm _ _).trans_le hK)
  let r := Real.sqrt (K/b)
  have hs (i : Fin 5) : w i.castSucc * |v i| ≤ r := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_abs,← mul_pow]
    exact le_trans (Finset.single_le_sum (f := fun j : Fin 5 => (w j.castSucc * v j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hl
  have ht : |mixedRow H v| ≤ 5*M*r := by
    rw [mixedRow_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : Fin 5, M*r := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h₁ := he 5 i.castSucc
        have h₂ := he i.castSucc 5
        rw [hf,zero_add] at h₁
        rw [hf,add_zero] at h₂
        rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
        refine (mul_le_mul_of_nonneg_right (show |H 5 i.castSucc + H i.castSucc 5| / 2 ≤
          M*w i.castSucc by linarith) (abs_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hs i) hm
      _ = _ := by simp; ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, mul_pow (5*M), show r^2 = K/b from Real.sq_sqrt (div_nonneg hk hb.le)] at hsq
  calc
    _ = 4 * (mixedRow H v)^2 := by ring
    _ ≤ 4 * ((5*M)^2 * (K/b)) := by linarith
    _ = _ := by ring

def lossBound (κ M : ℝ) := (10*(2*M))^2 / min κ (1/512) / 4

theorem Coframe.loss_bound {g h : Tensor} {c : Chart} {p : X} {κ M : ℝ}
    (A : Coframe g h κ M c p) (hκ : 0 < κ) (hm : 0 ≤ M)
    {P : Quadratic} (hp : ∀ v, v ≠ 0 → 0 < P v v) (hb : ∀ v, A.B v = P v v) :
    schurLoss P (mixedRow A.H) ≤ lossBound κ M := by
  have hl : 0 < min κ (1/512) := lt_min hκ (by norm_num)
  apply schurLoss_upper hp (by positivity : 0 ≤ (10*(2*M))^2 / min κ (1/512))
  intro v _
  refine row_square v hl (by positivity) (w := collar A.x A.W₀) rfl
    (A.rows.bound hm A.radius.1 A.radius.2 A.weight.1 A.weight.2) ?_
  let ξ : Six → ℝ := Fin.snoc v 0
  have he : transverse ξ = v := by
    funext i
    rw [transverse_apply]
    simp [ξ]
  have ht := A.blocks.lower A.weight.1 ξ
  rw [he,hb,Fin.sum_univ_castSucc] at ht
  simpa [ξ,show collar A.x A.W₀ 5 = 0 from rfl] using ht

/-- A regular transverse form and the derivative in the flat row,
with the unminimized coefficient. -/
structure Coeff where
  P : Quadratic
  l : Vec →ₗ[ℝ] ℝ
  a : ℝ
  definite : ∀ v, v ≠ 0 → 0 < P v v

def Coeff.value (b : Coeff) := b.a - schurLoss b.P b.l

def Coeff.entries (b : Coeff) : ℝ × (Vec → ℝ) × (Vec → Vec → ℝ) :=
  (b.a,b.l,fun u v => b.P u v)

instance : TopologicalSpace Coeff := TopologicalSpace.induced Coeff.entries inferInstance

theorem Coeff.entries_continuous : Continuous Coeff.entries := continuous_induced_dom

theorem Coeff.continuous_value : Continuous Coeff.value := by
  have he := Coeff.entries_continuous
  have hb : ∀ u v, Continuous (fun b : Coeff => b.P u v) := fun u v =>
    (continuous_apply v).comp ((continuous_apply u).comp he.snd.snd)
  have hl : ∀ v, Continuous (fun b : Coeff => b.l v) := fun v => (continuous_apply v).comp he.snd.fst
  have hs : ContinuousOn (fun b : Coeff => schurLoss b.P b.l) Set.univ :=
    schurLoss_continuousOn (B := Coeff.P) (l := Coeff.l) (fun u v => (hb u v).continuousOn)
      (fun v => (hl v).continuousOn) (fun b _ => b.definite)
  exact he.fst.sub (continuousOn_univ.mp hs)

theorem Coeff.converges {I : Type*} {L : Filter I} {F : I → Coeff} {b : Coeff}
    (ha : Tendsto (fun i => (F i).a) L (𝓝 b.a))
    (hl : ∀ v, Tendsto (fun i => (F i).l v) L (𝓝 (b.l v)))
    (hp : ∀ u v, Tendsto (fun i => (F i).P u v) L (𝓝 (b.P u v))) :
    Tendsto F L (𝓝 b) := by
  rw [show 𝓝 b = comap entries (𝓝 (entries b)) from nhds_induced entries b,
    tendsto_comap_iff]
  exact ha.prodMk_nhds ((tendsto_pi_nhds.mpr hl).prodMk_nhds
    (tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr (hp u)))

def Coeff.Controlled (b : Coeff) (g h : Tensor) (κ M D : ℝ) : Prop :=
  |b.a| ≤ D ∧ ∃ c p, ∃ A : Coframe g h κ M c p,
    b.l = mixedRow A.H ∧ ∀ v, A.B v = b.P v v

theorem Coeff.Controlled.bound {b : Coeff} {g h : Tensor} {κ M D : ℝ}
    (hc : b.Controlled g h κ M D) (hκ : 0 < κ) (hm : 0 ≤ M) :
    |b.value| ≤ D + lossBound κ M := by
  obtain ⟨ha,_,_,A,hl,hb⟩ := hc
  unfold Coeff.value
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (schurLoss_nonneg b.l b.definite),hl]
  exact add_le_add ha (A.loss_bound hκ hm b.definite hb)

/-- Local fields allow different coframes in different angular patches. -/
structure Source (d : Data) (κ M D : ℝ) : Prop where
  pos : 0 < κ
  nonneg : 0 ≤ M
  charts : ∀ t, regular t → ∀ q, ∃ F : ℝ × Label → Coeff,
    ContinuousAt F (t,q) ∧ (F (t,q)).Controlled d.g d.h₁ κ M D ∧
    ∀ᶠ z in 𝓝 (t,q), d.Q z.1 z.2 = (F z).value

variable {d : Data} {κ M D : ℝ}

theorem Source.at_regular (h : Source d κ M D) {t : ℝ} (ht : regular t) (q : Label) :
    ContinuousAt (fun z : ℝ × Label => d.Q z.1 z.2) (t,q) := by
  obtain ⟨F,hF,_,he⟩ := h.charts t ht q
  exact (Coeff.continuous_value.continuousAt.comp hF).congr (he.mono fun _ e => e.symm)

theorem Source.radial (h : Source d κ M D) : OpenRadial d.Q (D + lossBound κ M) := by
  constructor
  · intro t ht q
    obtain ⟨F,_,hc,he⟩ := h.charts t ht q
    rw [show d.Q t q = (F (t,q)).value from he.self_of_nhds]
    exact hc.bound h.pos h.nonneg
  · intro q t ht
    exact ((h.at_regular ht q).comp (f := fun t => (t,q))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  · intro t ht
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (h.at_regular ht q).comp (f := fun q => (t,q))
      (continuousAt_const.prodMk_nhds continuousAt_id)

theorem source_limit {I : Type*} {L : Filter I} {d : I → Data} {d₀ : Data}
    (hs : ∀ᶠ i in L, Source (d i) κ M D)
    (ht : ∀ t, regular t → ∀ q : Label, ∃ (F : I × Label → Coeff) (b : Coeff),
      Tendsto F (L ×ˢ 𝓝 q) (𝓝 b) ∧ d₀.Q t q = b.value ∧
      ∀ᶠ z in L ×ˢ 𝓝 q, (d z.1).Q t z.2 = (F z).value)
    (hf : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), ∀ q : Label,
      Tendsto (fun z : I × Label => (d z.1).b.φ t z.2) (L ×ˢ 𝓝 q) (𝓝 (d₀.b.φ t q)))
    (hc : ∀ q : Label, Tendsto (fun z : I × Label => (d z.1).b.clairaut z.2)
      (L ×ˢ 𝓝 q) (𝓝 (d₀.b.clairaut q))) :
    RoundLimit L d d₀ (D + lossBound κ M) := by
  refine ⟨hs.mono fun _ h => h.radial,?_,hf,hc⟩
  intro t hr q
  obtain ⟨F,b,hF,he,hq⟩ := ht t hr q
  rw [he]
  exact ((Coeff.continuous_value.tendsto b).comp hF).congr' (hq.mono fun _ e => e.symm)

end Twisted.Weighted
end

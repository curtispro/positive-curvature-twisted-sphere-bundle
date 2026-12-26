import FamPassTaylor
import FamRealMetricCorrection

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-! Read directional derivatives of cylinder fields from ambient jets.
The derivative of the moving frame is included in the fourth component. -/
namespace Twisted.Pass
open Return7.Jets Geo Geo.Koszul Kernel9 Filter Topology

abbrev Domain := ℝ × Atlas.X

def velocity (i : Idx) (x : Domain) : Domain :=
  ![(1,0),(0,Hopf.generator x.2),(0,End8.generatorI x.2),(0,Gauge9.generatorJ x.2)] i

theorem velocity_smooth (i : Idx) : ContDiff ℝ 2 (velocity i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk ((Hopf.generator_smooth 2).comp contDiff_snd)
  · apply contDiff_const.prodMk
    refine contDiff_pi.mpr fun j => ?_
    fin_cases j <;> simp [End8.generatorI] <;> fun_prop
  · apply contDiff_const.prodMk
    refine contDiff_pi.mpr fun j => ?_
    fin_cases j <;> simp [Gauge9.generatorJ] <;> fun_prop

def tangentAt (i r : Idx) (x : Domain) : J Domain :=
  ((x,velocity i x),(velocity r x, fderiv ℝ (velocity i) x (velocity r x)))

theorem tangentAt_cont (i r : Idx) : Continuous (tangentAt i r) :=
  (continuous_id.prodMk (velocity_smooth i).continuous).prodMk
    ((velocity_smooth r).continuous.prodMk
      (((velocity_smooth i).fderiv_right (m:=1) (by norm_num)).continuous.clm_apply
        (velocity_smooth r).continuous))

def Represents (F : Domain → ℝ) (f : R) : Prop :=
  ∀ t, ∀ ht : regular t, ∀ q : Label, F (t,q.val) = atR ht q f

def along (i : Idx) (F : Domain → ℝ) (x : Domain) :=
  fderiv ℝ F x (velocity i x)

theorem Represents.along_eq {F : Domain → ℝ} {f : R} (h : Represents F f)
    (hs : Differentiable ℝ F) (i : Idx) :
    Represents (along i F) (dir i f) := by
  obtain ⟨u,hu,rfl⟩ := exists_liftR f
  exact fun t ht q => frameVelocity_dir ht q i hu (hs _) (fun s r hr => h s hr r)

theorem Represents.trace {F : Domain → ℝ} {f : R} (h : Represents F f)
    (hs : ContDiff ℝ 2 F) (i r : Idx) {t : ℝ} (ht : regular t) (q : Label) :
    jet F (tangentAt i r (t,q.val)) =
      ((atR ht q f, atR ht q (dir i f)),
       (atR ht q (dir r f), atR ht q (dir r (dir i f)))) := by
  have hD := hs.differentiable (by norm_num)
  have hH := (hs.fderiv_right (m:=1) (by norm_num)).differentiable le_rfl
  have hV := (velocity_smooth i).differentiable (by norm_num)
  have hA : Differentiable ℝ (along i F) := hH.clm_apply hV
  rw [formula hs,← h t ht q,← h.along_eq hD r t ht q,← h.along_eq hD i t ht q,
    ← (h.along_eq hD i).along_eq hA r t ht q]
  unfold along
  rw [fderiv_clm_apply (hH _) (hV _)]
  rfl

variable {t : ℝ} (ht : regular t) (q : Label)

structure ScalarJet (F : ℕ → R) (f : R) : Prop where
  val : Converges ht q F f
  one : ∀ i, Converges ht q (fun n => dir i (F n)) (dir i f)
  two : ∀ r i, Converges ht q (fun n => dir r (dir i (F n))) (dir r (dir i f))

theorem scalar_of_moves {G : ℕ → Domain → ℝ} {g : Domain → ℝ}
    {F : ℕ → R} {f : R}
    (hrep : ∀ n, Represents (G n) (F n)) (hr : Represents g f)
    (hm : ∀ i r, Moves (atTop ×ˢ 𝓝 q) (fun z : ℕ × Label => tangentAt i r (t,z.2.val))
      (tangentAt i r (t,q.val)) (fun z => G z.1) g) :
    ScalarJet ht q F f := by
  have h (i r : Idx) := (hm i r).tends
  have htend (i r : Idx) :
      Tendsto (fun z : ℕ × Label =>
        ((atR ht z.2 (F z.1),atR ht z.2 (dir i (F z.1))),
         (atR ht z.2 (dir r (F z.1)),atR ht z.2 (dir r (dir i (F z.1))))))
          (atTop ×ˢ 𝓝 q) (𝓝 ((atR ht q f,atR ht q (dir i f)),
            (atR ht q (dir r f),atR ht q (dir r (dir i f))))) := by
    have he (z : ℕ × Label) := (hrep z.1).trace ((hm i r).smooth z) i r ht z.2
    simpa only [he,hr.trace (hm i r).limit i r ht q] using h i r
  exact ⟨(htend 0 0).fst_nhds.fst_nhds,fun i => (htend i 0).fst_nhds.snd_nhds,
    fun r i => (htend i r).snd_nhds.snd_nhds⟩

theorem moving_tangent (i r : Idx) :
    Tendsto (fun z : ℕ × Label => tangentAt i r (t,z.2.val))
      (atTop ×ˢ 𝓝 q) (𝓝 (tangentAt i r (t,q.val))) :=
  ((tangentAt_cont i r).tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds ((continuous_subtype_val.tendsto q).comp tendsto_snd))

end Twisted.Pass

/-! The actual selected first variation restricted to the flat distribution.
The TT and TX limits use the chosen chart at every finite index. -/
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Kernel9

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

theorem rightMap_smooth (Y : Adaptive u ρ B Q) (n k : ℕ) :
    ContDiff ℝ k (rightMap Y n) :=
  ((flow_smooth (sq_pos_of_pos Y.hu) k).comp
    (f := fun x : Atlas.X => (Real.pi/4,amplitude n,x))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).comp
    (contact_smooth Y n _ k)

theorem radial_smooth_all (Y : Adaptive u ρ B Q) (n k : ℕ) :
    ContDiff ℝ k (radial Y n) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact (radial_smooth (sq_pos_of_pos Y.hu) ((G.leftSmooth k).comp contDiff_snd)
    ((G.rightSmooth k).comp contDiff_snd) ((rightMap_smooth Y n k).comp contDiff_snd)).comp
    (contDiff_const.prodMk contDiff_id)

def ttField (n : ℕ) : FieldOnCylinder :=
  (e.chart n).pull (e.first n) (e.chart n).T (e.chart n).T

theorem tt_reg (n : ℕ) : RegularField (ttField e n) :=
  ⟨radial Y n,fun _ _ => (contDiff_infty.mpr (radial_smooth_all Y n)).contDiffAt,
    fun _ q ht => (first_TT e n ht q).symm⟩

variable {t : ℝ} (ht : regular t) (q : Label)

theorem TT_limit : ScalarJet ht q (fun n => liftR (tt_reg e n)) (physical First9.width).h := by
  apply scalar_of_moves (G:=radial Y) (g:=radialBase (sq_pos_of_pos Y.hu))
  · exact fun n _ h q => (first_TT e n h q).symm
  · exact fun t _ q => radialBase_eq _ t q
  · intro i r
    exact radial_moves Y tendsto_fst (moving_tangent (t:=t) q i r) (fun z => ⟨z.2,rfl⟩)

end Twisted.Pass

/-! Third derivatives for reading the moving forms. Only spatial derivatives
are taken. The convergence estimates are on the sphere, at moving labels. -/
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
section
variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {W : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {I : Type*} {l : Filter I} {N : I → ℕ}

theorem Moves.apply {z : I → J W} {p : J W} {F : I → W → X →L[ℝ] Z}
    {f : W → X →L[ℝ] Z} {V : I → W → X} {v : W → X}
    (hf : Moves l z p F f) (hv : Moves l z p V v) :
    Moves l z p (fun i w => F i w (V i w)) (fun w => f w (v w)) :=
  (hf.prod hv).map (g:=fun w : (X →L[ℝ] Z) × X => w.1 w.2)
    (contDiff_fst.clm_apply contDiff_snd)

theorem derivative_moves {z : I → J X} {p : J X} {F : I → X → Z} {f : X → Z}
    (hz : Tendsto z l (𝓝 p)) (hF : ∀ i, ContDiff ℝ 3 (F i)) (hf : ContDiff ℝ 3 f)
    (hd : ∀ n : ℕ, n ≤ 3 → Tendsto
      (fun i => iteratedFDeriv ℝ n (F i) (z i).1.1) l (𝓝 (iteratedFDeriv ℝ n f p.1.1))) :
    Moves l z p (fun i => fderiv ℝ (F i)) (fderiv ℝ f) := by
  refine moves_of_derivatives hz (fun i => (hF i).fderiv_right (m:=2) (by norm_num))
    (hf.fderiv_right (m:=2) (by norm_num)) ?_
  intro n hn
  have h := ((continuousMultilinearCurryRightEquiv' ℝ n X Z).continuous.tendsto _).comp
    (hd (n+1) (by omega))
  simpa only [Function.comp_def,iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using h

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
  {z : I → J Atlas.X} {p : J Atlas.X}
  (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
  (hs : ∀ i, ∃ q : Label, (z i).1.1 = q.val)

include hN hz hs in
theorem dcontact_moves :
    Moves l z p (fun i => fderiv ℝ (contact Y (N i) (1/(Y.x (N i)).L)))
      (fderiv ℝ projection) := by
  have h0 : ContDiff ℝ 3 projection := by
    rw [← contact_zero Y 0]
    exact contact_smooth Y 0 0 3
  refine derivative_moves hz (fun _ => contact_smooth Y _ _ 3) h0 ?_
  intro k hk
  apply tendsto_of_tendsto_of_dist
    (((h0.continuous_iteratedFDeriv (m:=k) (by exact_mod_cast hk)).tendsto _).comp
      hz.fst_nhds.fst_nhds)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 3 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  simp only [Function.comp_apply,hq,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [dist_comm,← contact_zero Y (N i),((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds,
    ((contact_germ Y (N i) _ q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.2.1 k hk q

include hN hz hs in
theorem dangles_moves :
    Moves l z p (fun i => fderiv ℝ (angles Y (N i))) (fderiv ℝ (fun _ => 0)) := by
  refine derivative_moves hz (fun _ => angles_smooth Y _ 3) contDiff_const ?_
  intro k hk
  have heq : iteratedFDeriv ℝ k (fun _ : Atlas.X => (0:Atlas.X)) p.1.1 = 0 := by
    cases k <;> simp
  rw [heq]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hN.eventually (Y.converges 3 he)] with i hi
  obtain ⟨q,hq⟩ := hs i
  rw [dist_zero_right,hq,((angles_germ Y (N i) q).iteratedFDeriv ℝ k).self_of_nhds]
  exact hi.1 k hk q
end

/-! Differentiated contact and tilt data, suitable for the forms of the actual metric. -/
section
variable {I : Type*} {l : Filter I} {N : I → ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {z : I → J E} {p : J E}
  {X V : I → E → Atlas.X} {x v : E → Atlas.X}
  {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
  (hN : Tendsto N l atTop)
  (hx : Moves l z p X x) (hv : Moves l z p V v)
  (hs : ∀ i, ∃ q : Label, X i (z i).1.1 = q.val)

include hN hx hv hs in
theorem dshift_moves (s : Side) :
    Moves l z p (fun i w => fderiv ℝ ((Y.x (N i)).normShift s (Y.τ (N i)))
        (X i w) (V i w)) (fun _ => 0) := by
  have h := ((dangles_moves Y hN hx.tends hs).comp hx).apply hv
  let j : Fin 4 := match s with | .minus => 0 | .plus => 1
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) j
  have hg : ∀ n, (Y.x n).normShift s (Y.τ n) = L ∘ angles Y n := by
    intro n
    cases s <;> rfl
  have hd (n : ℕ) (y r : Atlas.X) :
      fderiv ℝ ((Y.x n).normShift s (Y.τ n)) y r =
        L (fderiv ℝ (angles Y n) y r) := by
    rw [hg, fderiv_comp _ L.differentiableAt ((angles_smooth Y n 1).differentiable le_rfl _),
      L.fderiv]
    rfl
  simp_rw [hd]
  have hl := h.map (g:=L) L.contDiff
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:Atlas.X)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  simpa only [Function.comp_def,he,ContinuousLinearMap.zero_apply,map_zero] using hl

def quarterFamily (a : ℝ) (x : ℝ × Atlas.X) := translateQuarter a x.1 x.2

theorem quarterFamily_smooth {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 3 (quarterFamily a) :=
  (flow_smooth ha 3).comp
    (f:=fun z => (Real.pi/4,z)) (contDiff_const.prodMk contDiff_id)

theorem quarter_push {a : ℝ} (ha : 0 < a) (p : ℝ) {H : Atlas.X → Atlas.X}
    (hH : Differentiable ℝ H) (x v : Atlas.X) :
    fderiv ℝ (translateQuarter a p ∘ H) x v =
      fderiv ℝ (quarterFamily a) (p,H x) (0,fderiv ℝ H x v) := by
  have ht := ((hasFDerivAt_const (𝕜:=ℝ) p x).prodMk (hH x).hasFDerivAt)
  have he := (((quarterFamily_smooth ha).differentiable (by norm_num) _).hasFDerivAt.comp x ht)
  exact congrArg (fun L : Atlas.X →L[ℝ] Atlas.X => L v) he.fderiv

include hN hx hv hs in
theorem dright_moves :
    Moves l z p (fun i w => fderiv ℝ (rightMap Y (N i)) (X i w) (V i w))
      (fun w => fderiv ℝ (rightBase (u^2)) (x w) (v w)) := by
  have ha := sq_pos_of_pos Y.hu
  have hc (n : ℕ) : Differentiable ℝ (contact Y n (1/(Y.x n).L)) :=
    (contact_smooth Y n _ 1).differentiable le_rfl
  have hp : Differentiable ℝ projection := by
    rw [← contact_zero Y 0]
    exact (contact_smooth Y 0 _ 1).differentiable le_rfl
  have hn := (contact_moves Y hN hx.tends hs).comp hx
  have hd := ((dcontact_moves Y hN hx.tends hs).comp hx).apply hv
  have hq := ((moves_const (decays.comp hN)).prod hn).map
    ((quarterFamily_smooth ha).fderiv_right (m:=2) (by norm_num))
  have hz := moves_const (z:=z) (q:=p) (show Tendsto (fun _ : I => (0:ℝ)) l (𝓝 0)
    from tendsto_const_nhds)
  simp only [rightMap,rightBase,quarter_push ha _ (hc _),quarter_push ha _ hp]
  exact hq.apply (hz.prod hd)
end

/-! Six moving covectors of the nonround background. Their derivatives
up to order two include third derivatives of the gluing maps. -/

open Geo Geo.Koszul

abbrev Six := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev SixArgs := ℝ × Domain × Domain × Atlas.X × Atlas.X × ℝ × ℝ

def evalSix (a : ℝ) (w : SixArgs) : Six :=
  let x := w.2.1.2
  let v := w.2.2.1
  let y := w.2.2.2.1
  let u := w.2.2.2.2.1
  (v.1, alpha a w.1 x v.2, beta a w.1 x v.2, omega a w.1 x v.2 / 2 + w.2.2.2.2.2.1,
    beta a w.1 y u, omega a w.1 y u / 2 + w.2.2.2.2.2.2)

theorem evalSix_smooth {a : ℝ} (ha : 0 < a) (k : ℕ) : ContDiff ℝ k (evalSix a) := by
  have hK := smooth_alpha ha k
  have hJ := smooth_beta ha k
  have hI := smooth_omega ha k
  have h₀ : ContDiff ℝ k (fun w : SixArgs => (w.1,w.2.1.2,w.2.2.1.2)) := by fun_prop
  have h₁ : ContDiff ℝ k (fun w : SixArgs => (w.1,w.2.2.2.1,w.2.2.2.2.1)) := by fun_prop
  exact contDiff_snd.snd.fst.fst.prodMk ((hK.comp h₀).prodMk ((hJ.comp h₀).prodMk
    ((((hI.comp h₀).div_const 2).add contDiff_snd.snd.snd.snd.snd.fst).prodMk
      ((hJ.comp h₁).prodMk (((hI.comp h₁).div_const 2).add contDiff_snd.snd.snd.snd.snd.snd)))))

def six (a p : ℝ) (P : Atlas.X → Atlas.X) (l r : Atlas.X → ℝ) (i : Idx) (w : Domain) : Six :=
  let v := velocity i w
  let y := P w.2
  let h := fderiv ℝ P w.2 v.2
  evalSix a (p,w,v,y,h,fderiv ℝ l w.2 v.2,fderiv ℝ r y h)

theorem velocity_all (i : Idx) (k : ℕ) : ContDiff ℝ k (velocity i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk ((Hopf.generator_smooth k).comp contDiff_snd)
  · apply contDiff_const.prodMk
    refine contDiff_pi.mpr fun j => ?_
    fin_cases j <;> simp [End8.generatorI] <;> fun_prop
  · apply contDiff_const.prodMk
    refine contDiff_pi.mpr fun j => ?_
    fin_cases j <;> simp [Gauge9.generatorJ] <;> fun_prop

theorem six_smooth {a : ℝ} (ha : 0 < a) (p : ℝ)
    {P : Atlas.X → Atlas.X} {l r : Atlas.X → ℝ}
    (hP : ∀ k : ℕ, ContDiff ℝ k P) (hl : ∀ k : ℕ, ContDiff ℝ k l)
    (hr : ∀ k : ℕ, ContDiff ℝ k r) (i : Idx) : ContDiff ℝ ∞ (six a p P l r i) := by
  have hv := contDiff_infty.mpr (velocity_all i)
  have hy := (contDiff_infty.mpr hP).comp (f:=(Prod.snd : Domain → Atlas.X)) contDiff_snd
  have hd := (((contDiff_infty.mpr hP).fderiv_right (m:=∞) (by simp)).comp
    contDiff_snd).clm_apply hv.snd
  have he := (((contDiff_infty.mpr hl).fderiv_right (m:=∞) (by simp)).comp
    contDiff_snd).clm_apply hv.snd
  have hf := (((contDiff_infty.mpr hr).fderiv_right (m:=∞) (by simp)).comp hy).clm_apply hd
  exact (contDiff_infty.mpr (evalSix_smooth ha)).comp
    (contDiff_const.prodMk (contDiff_id.prodMk (hv.prodMk (hy.prodMk (hd.prodMk (he.prodMk hf))))))

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def sixAt (n : ℕ) := six (u^2) (amplitude n) (rightMap Y n)
  ((Y.x n).normShift .minus (Y.τ n)) ((Y.x n).normShift .plus (Y.τ n))
def sixBase (a : ℝ) := six a 0 (rightBase a) (fun _ => 0) (fun _ => 0)

theorem sixAt_smooth (n : ℕ) (i : Idx) : ContDiff ℝ ∞ (sixAt Y n i) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact six_smooth (sq_pos_of_pos Y.hu) _ (rightMap_smooth Y n) G.leftSmooth G.rightSmooth i

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Domain} {p : J Domain}
    (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
    (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val)

include hN hz hs in
theorem six_moves (i : Idx) :
    Moves l z p (fun j => sixAt Y (N j) i) (sixBase (u^2) i) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  have hy := (right_moves Y hN hx.tends hs).comp hx
  have hs' : ∀ i, ∃ q : Label, rightMap Y (N i) (z i).1.1.2 = q.val := by
    intro i
    obtain ⟨q,hq⟩ := hs i
    refine ⟨(Y.x (N i)).glue 2 q,?_⟩
    rw [hq,rightMap_eq]
  have hw := moves_fixed hz (show ContDiff ℝ 2 (id : Domain → Domain) from contDiff_id)
  have hv := moves_fixed hz (velocity_smooth i)
  have hu := moves_fixed hz (velocity_smooth i).snd
  have hd := dright_moves Y hN hx hu hs
  have hl := dshift_moves Y hN hx hu hs .minus
  have hr := dshift_moves Y hN hy hd hs' .plus
  have H := ((moves_const (decays.comp hN)).prod
    (hw.prod (hv.prod (hy.prod (hd.prod (hl.prod hr)))))).map
    (evalSix_smooth (sq_pos_of_pos Y.hu) 2)
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  unfold sixAt sixBase six
  simp only [he,ContinuousLinearMap.zero_apply]
  exact H
end Twisted.Pass

/-! Identify the six limiting covectors and compare the actual differential
of the chosen label extension with the one used for jet convergence. -/
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology
open Geo Geo.Koszul

theorem path_label (q : Label) (i : Idx) (s : ℝ) :
    ∃ r : Label, (framePath 0 q i s).2 = r.val := by
  fin_cases i
  · exact ⟨q,rfl⟩
  · exact ⟨Hopf.spin s q,rfl⟩
  · exact ⟨End8.spinI s q,rfl⟩
  · exact ⟨Gauge9.spinJ s q,rfl⟩

theorem path_deriv (q : Label) (i : Idx) {F : Atlas.X → Atlas.X} (hF : Differentiable ℝ F) :
    HasDerivAt (fun s => F (framePath 0 q i s).2) (fderiv ℝ F q.val (frameVelocity q i).2) 0 := by
  have h := (hF _).hasFDerivAt.comp_hasDerivAt 0 (framePath_hasDerivAt 0 q i).snd
  rw [framePath_zero] at h
  exact h

theorem frame_deriv_eq {F G : Atlas.X → Atlas.X}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (he : ∀ q : Label, F q.val = G q.val) (q : Label) (i : Idx) :
    fderiv ℝ F q.val (frameVelocity q i).2 = fderiv ℝ G q.val (frameVelocity q i).2 := by
  apply (path_deriv q i hF).unique
  apply (path_deriv q i hG).congr_of_eventuallyEq
  filter_upwards with s
  obtain ⟨r,hr⟩ := path_label q i s
  rw [hr,he]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

theorem rightMap_deriv (n : ℕ) (q : Label) (i : Idx) :
    fderiv ℝ (rightMap Y n) q.val (frameVelocity q i).2 =
    fderiv ℝ ((Y.x n).tiltData (Adaptive.Active.bound Y n)).R q.val (frameVelocity q i).2 := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  exact frame_deriv_eq ((rightMap_smooth Y n 1).differentiable le_rfl)
    ((G.mapSmooth 1).differentiable le_rfl)
    (fun r => (rightMap_eq Y n r).trans (G.restrict r).symm) q i

theorem rightBase_chain (F : Atlas.X → Atlas.X) (h : Differentiable ℝ F)
    (he : ∀ q : Label, F q.val = (First9.P q).val) (q : Label) (i : Idx) :
    fderiv ℝ F q.val (frameVelocity q i).2 = Hopf.rotate (Real.pi/4) (frameVelocity q i).2 := by
  have hD := path_deriv q i h
  have he' : (fun s => F (framePath 0 q i s).2) =
      fun s => Hopf.rotate (Real.pi/4) (framePath 0 q i s).2 := by
    funext s
    obtain ⟨r,hr⟩ := path_label q i s
    rw [hr,he]
    rfl
  rw [he'] at hD
  exact hD.unique (Hopf.rotate_deriv (framePath_hasDerivAt 0 q i).snd (Real.pi/4))

theorem quarter_zero_diff {a : ℝ} (ha : 0 < a) : Differentiable ℝ (translateQuarter a 0) :=
  (((flow_smooth ha 1).comp (f:=fun x : Atlas.X => (Real.pi/4, (0:ℝ), x))
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable le_rfl)

include Y in
theorem rightBase_deriv (q : Label) (i : Idx) :
    fderiv ℝ (rightBase (u^2)) q.val (frameVelocity q i).2 =
    Hopf.rotate (Real.pi/4) (frameVelocity q i).2 := by
  have hp : Differentiable ℝ projection := by
    rw [← contact_zero Y 0]
    exact (contact_smooth Y 0 _ 1).differentiable le_rfl
  exact rightBase_chain (rightBase (u^2)) ((quarter_zero_diff (sq_pos_of_pos Y.hu)).comp hp)
    (rightBase_eq _) q i

def sixUnit (i : Idx) : Six :=
  let f := unitFrame i
  (f.dt,f.k,f.j,-f.i,-f.i,-f.j)

theorem alpha_zero (a : ℝ) (x v : Atlas.X) : alpha a 0 x v = Hopf.σ₃ x v :=
  Mix.K_round a (0,x) (0,v)

theorem beta_zero (a : ℝ) (x v : Atlas.X) : beta a 0 x v = Hopf.σ₂ x v :=
  Mix.J_round a (0,x) (0,v)

theorem omega_zero (a : ℝ) (x v : Atlas.X) : omega a 0 x v / 2 = -Hopf.σ₁ x v := by
  rw [← Mix.I_round a (0,x) (0,v), Mix.I_apply]
  ring

include Y in
theorem sixBase_eq (t : ℝ) (q : Label) (i : Idx) :
    sixBase (u^2) i (t,q.val) = sixUnit i := by
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  simp only [sixBase,six,evalSix,show velocity i (t,q.val) = frameVelocity q i from rfl,
    he,ContinuousLinearMap.zero_apply,add_zero,rightBase_deriv Y,
    rightBase_eq,First9.P,Hopf.spin,alpha_zero,beta_zero,omega_zero,
    Hopf.σ₁_rotate,Hopf.σ₂_rotate,sixUnit,← frameVelocity_frame q i]
  rfl

end Twisted.Pass

/-! The actual positive-definite nonround background in the fixed cylinder frame.
At each regular time the flattening is eventually absent on a neighborhood. -/
namespace Twisted.Pass
open Schedule Spin Glide LabelExtension Hopf.AngularCharts Filter Topology Return7.Jets
section
open Geo Geo.Koszul Background

def metricSix (a b : ℝ → ℝ) (w : ℝ × Six × Six) : ℝ :=
  let t := w.1
  let x := w.2.1
  let y := w.2.2
  x.1 * y.1 + x.2.1 * y.2.1 +
    (1-ramp t) * (a t * (x.2.2.1 * y.2.2.1) +
      fSquared t * (x.2.2.2.1 * y.2.2.2.1)) +
    ramp t * (b t * (x.2.2.2.2.1 * y.2.2.2.2.1) +
      fSquared (Real.pi-t) * (x.2.2.2.2.2 * y.2.2.2.2.2))

def metricBoth (ε r : ℝ) := metricSix (Metric10.coeff ε r)
  (fun t => Metric10.coeff ε r (Real.pi-t))

def metricCore := metricSix (fun t => fSquared (Real.pi-t)) fSquared

theorem metricSix_smooth {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (metricSix a b) := by
  have h := ramp_smooth
  have hf := Metric10.f_smooth
  unfold metricSix
  fun_prop

theorem metricBoth_smooth {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    ContDiff ℝ ∞ (metricBoth ε r) :=
  metricSix_smooth (Metric10.coeff_smooth he hr)
    ((Metric10.coeff_smooth he hr).comp (contDiff_const.sub contDiff_id))

theorem metricCore_smooth : ContDiff ℝ ∞ metricCore :=
  metricSix_smooth (Metric10.f_smooth.comp (contDiff_const.sub contDiff_id)) Metric10.f_smooth

theorem metric_core {ε r t : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hl : r ≤ t) (hu : r ≤ Real.pi-t) (x y : Six) :
    metricBoth ε r (t,x,y) = metricCore (t,x,y) := by
  simp only [metricBoth,metricCore,metricSix,Metric10.coeff,FamCollar.χ_one he hr hl,
    FamCollar.χ_one he hr hu,defect,mul_one,sub_sub_cancel]

theorem metric_ref {t : ℝ} (ht : regular t) (q : Label) (i j : Idx) :
    metricCore (t,sixUnit i,sixUnit j) = atR ht q (back i j) := by
  have hf : fSquared t = PolarCalculation.f₁ t ^ 2 := (PolarCalculation.f₁_orbit ht).symm
  have hg : fSquared (Real.pi-t) = PolarCalculation.f₂ t ^ 2 :=
    (PolarCalculation.f₁_orbit (Gauge9.reflected_regular ht)).symm
  fin_cases i <;> fin_cases j <;> simp [metricCore,metricSix,sixUnit,unitFrame,back,hf,hg] <;> poly_close

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def metricAt (n : ℕ) (ε r : ℝ) (i j : Idx) (x : Domain) :=
  metricBoth ε r (x.1,sixAt Y n i x,sixAt Y n j x)

theorem metricAt_smooth (n : ℕ) {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) (i j : Idx) :
    ContDiff ℝ ∞ (metricAt Y n ε r i j) :=
  (metricBoth_smooth he hr).comp (contDiff_fst.prodMk
    ((sixAt_smooth Y n i).prodMk (sixAt_smooth Y n j)))

theorem metricAt_eq (n : ℕ) (ε r t : ℝ) (q : Label) (i j : Idx) :
    metricAt Y n ε r i j (t,q.val) = Metric10.forms
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) ε r (t,q.val)
        (frameVelocity q i) (frameVelocity q j) := by
  simp only [metricAt,metricBoth,metricSix,sixAt,six,evalSix,
    show velocity i (t,q.val) = frameVelocity q i from rfl,
    show velocity j (t,q.val) = frameVelocity q j from rfl,
    rightMap_eq,rightMap_deriv,Metric10.forms_apply,vert,Gluing.restrict]
  rfl
end

/-! Interior two-jet convergence for the actual background in every finite chart.
The positive flattening width can shrink at an arbitrary rate. -/
section
open Geo Geo.Koszul

theorem jet_eq_of_germ {z : J Domain} {f g : Domain → ℝ}
    (h : f =ᶠ[𝓝 z.1.1] g) : jet f z = jet g z := by
  have he : tan f =ᶠ[𝓝 z.1] tan g := by
    have hs := (continuous_fst.tendsto z.1).eventually (eventually_eventually_nhds.mpr h)
    filter_upwards [hs] with w hw
    change f =ᶠ[𝓝 w.1] g at hw
    rw [tan,tan,hw.eq_of_nhds,hw.fderiv_eq]
  change (tan f z.1, fderiv ℝ (tan f) z.1 z.2) = (tan g z.1, fderiv ℝ (tan g) z.1 z.2)
  rw [he.eq_of_nhds,he.fderiv_eq]

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)
    {ε r : ℕ → ℝ} (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0))

def metricBase (a : ℝ) (i j : Idx) (w : Domain) :=
  metricCore (w.1,sixBase a i w,sixBase a j w)

def metricField (he : ∀ n, 0 < ε n) (hr : ∀ n, 0 < r n) (n : ℕ) : Form :=
  fun i j => liftR (f:=fun t q => metricAt Y n (ε n) (r n) i j (t,q.val))
    (show Kernel9.RegularField _ from ⟨metricAt Y n (ε n) (r n) i j,
    fun _ _ => (metricAt_smooth Y n (he n) (hr n) i j).contDiffAt,fun _ _ _ => rfl⟩)

theorem metricField_eq (n : ℕ) {t : ℝ} (ht : regular t) (q : Label) (i j : Idx) :
    atR ht q (metricField Y he hr n i j) = Metric10.forms
      ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (ε n) (r n) (t,q.val)
        (frameVelocity q i) (frameVelocity q j) :=
  metricAt_eq Y _ _ _ _ _ _ _

theorem metricField_atlas (e : Y.Active) (n : ℕ) {t : ℝ} (ht : regular t) (q : Label)
    (i j : Idx) (x y : Atlas.X)
    (hx : Glide.pull (e.A n) t q x = frameVelocity q i)
    (hy : Glide.pull (e.A n) t q y = frameVelocity q j) :
    Atlas.eval (e.background n (ε n) (r n)) ((e.chart n).chart t q)
      ((e.chart n).point t q) x y = atR ht q (metricField Y he hr n i j) := by
  rw [metricField_eq]
  have h := Metric10.read (sq_pos_of_pos Y.hu)
    ((Y.x n).tiltData (Adaptive.Active.bound Y n)) (e.diffeo n).1 (e.diffeo n).2
    (ε n) (r n) ht q x y
  rw [hx,hy] at h
  exact h

variable {t : ℝ} (ht : regular t) (q : Label)

include he hr hr₀ ht in
theorem metric_moves (i j a b : Idx) :
    Moves (atTop ×ˢ 𝓝 q) (fun z : ℕ × Label => tangentAt a b (t,z.2.val))
      (tangentAt a b (t,q.val))
      (fun z => metricAt Y z.1 (ε z.1) (r z.1) i j) (metricBase (u^2) i j) := by
  have hz := moving_tangent (t:=t) q a b
  have hs (z : ℕ × Label) : ∃ p : Label, (tangentAt a b (t,z.2.val)).1.1.2 = p.val := ⟨z.2,rfl⟩
  have hx (k : Idx) := six_moves Y tendsto_fst hz hs k
  have hT := moves_fixed hz (show ContDiff ℝ 2 (Prod.fst : Domain → ℝ) from contDiff_fst)
  have h := (hT.prod ((hx i).prod (hx j))).map (contDiff_infty.mp metricCore_smooth 2)
  refine ⟨fun z => contDiff_infty.mp (metricAt_smooth Y z.1 (he _) (hr _) i j) 2,h.limit,?_⟩
  apply h.tends.congr'
  have hr' : Tendsto (fun z : ℕ × Label => r z.1) (atTop ×ˢ 𝓝 q) (𝓝 0) := hr₀.comp tendsto_fst
  have hu : 0 < Real.pi - t := sub_pos.mpr ht.2
  filter_upwards [hr'.eventually (gt_mem_nhds ht.1),hr'.eventually (gt_mem_nhds hu)]
    with z hl hh
  apply jet_eq_of_germ
  change _ =ᶠ[𝓝 (t,z.2.val)] _
  have h₁ : Continuous (fun w : Domain => Real.pi-w.1) := continuous_const.sub continuous_fst
  filter_upwards [(continuous_fst.tendsto (t,z.2.val)).eventually (lt_mem_nhds hl),
    (h₁.tendsto (t,z.2.val)).eventually (lt_mem_nhds hh)] with w hL hH
  exact (metric_core (he z.1) (hr z.1) hL.le hH.le _ _).symm

include hr₀ in
theorem metric_scalar (i j : Idx) :
    ScalarJet ht q (fun n => metricField Y he hr n i j) (back i j) := by
  apply scalar_of_moves (G:=fun n => metricAt Y n (ε n) (r n) i j)
    (g:=metricBase (u^2) i j)
  · exact fun _ _ _ _ => rfl
  · intro s hs p
    rw [metricBase,sixBase_eq Y,sixBase_eq Y,metric_ref hs]
  · exact metric_moves Y he hr hr₀ ht q i j

include hr₀ in
theorem background_limit : TwoJet ht q (metricField Y he hr) back := by
  have h := metric_scalar Y he hr hr₀ ht q
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩
end

/-! The two physical label maps used by the first variation, with the
differential of each normal rotation evaluated before taking the limit. -/

open Geo Geo.Koszul

def turn (w : Domain) := End8.rotateI (-w.1) w.2
def spun (h : Atlas.X → ℝ) (P : Atlas.X → Atlas.X) (x : Atlas.X) :=
  turn (h (P x),P x)

theorem turn_smooth : ContDiff ℝ ∞ turn := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [turn,End8.rotateI] <;> fun_prop

theorem spun_zero (P : Atlas.X → Atlas.X) : spun (fun _ => 0) P = P := by
  funext x
  simp [spun,turn,End8.rotateI]

theorem spun_smooth {h : Atlas.X → ℝ} {P : Atlas.X → Atlas.X}
    (hh : ContDiff ℝ ∞ h) (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (spun h P) :=
  turn_smooth.comp ((hh.comp hP).prodMk hP)

theorem spun_push {h : Atlas.X → ℝ} {P : Atlas.X → Atlas.X}
    (hh : Differentiable ℝ h) (hP : Differentiable ℝ P) (x v : Atlas.X) :
    fderiv ℝ (spun h P) x v = fderiv ℝ turn (h (P x),P x)
      (fderiv ℝ h (P x) (fderiv ℝ P x v),fderiv ℝ P x v) := by
  have hc := ((hh _).hasFDerivAt.comp x (hP x).hasFDerivAt).prodMk (hP x).hasFDerivAt
  have he := ((turn_smooth.differentiable (by simp) _).hasFDerivAt.comp x hc)
  exact congrArg (fun L : Atlas.X →L[ℝ] Atlas.X => L v) he.fderiv

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def branch (s : Side) (n : ℕ) : Atlas.X → Atlas.X :=
  match s with
  | .minus => id
  | .plus => rightMap Y n

def branchBase (a : ℝ) (s : Side) : Atlas.X → Atlas.X :=
  match s with
  | .minus => id
  | .plus => rightBase a

def poleMap (s : Side) (n : ℕ) :=
  spun ((Y.x n).normShift s (Y.τ n)) (branch Y s n)

theorem shift_smooth (s : Side) (n : ℕ) :
    ContDiff ℝ ∞ ((Y.x n).normShift s (Y.τ n)) := by
  let G := (Y.x n).tiltData (Adaptive.Active.bound Y n)
  cases s
  · exact contDiff_infty.mpr G.leftSmooth
  · exact contDiff_infty.mpr G.rightSmooth

theorem branch_smooth (s : Side) (n : ℕ) : ContDiff ℝ ∞ (branch Y s n) := by
  cases s
  · exact contDiff_id
  · exact contDiff_infty.mpr (rightMap_smooth Y n)

theorem poleMap_smooth (s : Side) (n : ℕ) : ContDiff ℝ ∞ (poleMap Y s n) :=
  spun_smooth (shift_smooth Y s n) (branch_smooth Y s n)

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Domain} {p : J Domain}
    (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
    (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val)

include hN hz hs in
theorem branch_moves (s : Side) :
    Moves l z p (fun i w => branch Y s (N i) w.2) (fun w => branchBase (u^2) s w.2) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  cases s
  · exact hx
  · exact (right_moves Y hN hx.tends hs).comp hx

include hN hz hs in
theorem dbranch_moves (s : Side) (k : Idx) :
    Moves l z p (fun i w => fderiv ℝ (branch Y s (N i)) w.2 (velocity k w).2)
      (fun w => fderiv ℝ (branchBase (u^2) s) w.2 (velocity k w).2) := by
  have hx := moves_fixed hz (show ContDiff ℝ 2 (Prod.snd : Domain → Atlas.X) from contDiff_snd)
  have hv := moves_fixed hz (velocity_smooth k).snd
  cases s
  · simp only [branch,branchBase,fderiv_id,ContinuousLinearMap.id_apply]
    exact hv
  · exact dright_moves Y hN hx hv hs

include hs in
theorem branch_label (s : Side) (i : I) : ∃ q : Label,
    branch Y s (N i) (z i).1.1.2 = q.val := by
  obtain ⟨q,hq⟩ := hs i
  rw [hq]
  cases s
  · exact ⟨q,rfl⟩
  · exact ⟨(Y.x (N i)).glue 2 q, rightMap_eq _ _ _⟩

include hN hz hs in
theorem pole_moves (s : Side) :
    Moves l z p (fun i w => poleMap Y s (N i) w.2) (fun w => branchBase (u^2) s w.2) := by
  have hy := branch_moves Y hN hz hs s
  have hl := (shift_moves Y hN hy.tends (branch_label Y (N:=N) hs s) s).comp hy
  have h := (hl.prod hy).map (contDiff_infty.mp turn_smooth 2)
  rw [← spun_zero (branchBase (u^2) s)]
  exact h

include hN hz hs in
theorem dpole_moves (s : Side) (k : Idx) :
    Moves l z p (fun i w => fderiv ℝ (poleMap Y s (N i)) w.2 (velocity k w).2)
      (fun w => fderiv ℝ (branchBase (u^2) s) w.2 (velocity k w).2) := by
  have hy := branch_moves Y hN hz hs s
  have hv := dbranch_moves Y hN hz hs s k
  have hl := (shift_moves Y hN hy.tends (branch_label Y (N:=N) hs s) s).comp hy
  have hd := dshift_moves Y hN hy hv (branch_label Y (N:=N) hs s) s
  have ht := (contDiff_infty.mp turn_smooth 3).fderiv_right (m:=2) (by norm_num)
  have h := ((hl.prod hy).map ht).apply (hd.prod hv)
  have hP : Differentiable ℝ (branchBase (u^2) s) := by
    cases s
    · exact differentiable_id
    · have h₀ : Differentiable ℝ projection := by
        rw [← contact_zero Y 0]
        exact (contact_smooth Y 0 _ 1).differentiable le_rfl
      exact (quarter_zero_diff (sq_pos_of_pos Y.hu)).comp h₀
  have he (x : Atlas.X) : fderiv ℝ (fun _ : Atlas.X => (0:ℝ)) x = 0 :=
    (hasFDerivAt_const _ x).fderiv
  have hl' n := (shift_smooth Y s n).differentiable (by simp)
  have hb' n := (branch_smooth Y s n).differentiable (by simp)
  rw [← spun_zero (branchBase (u^2) s)]
  simp only [poleMap,spun_push (hl' _) (hb' _),spun_push (differentiable_const _) hP,
    he,ContinuousLinearMap.zero_apply]
  exact h
end Twisted.Pass

/-! Tangential lift in the two end charts. The square-root stretch, tilted
label and differentiated tilt are retained at every finite deformation. -/
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Return7.Jets
open Geo Geo.Koszul Pole End8

def profile : Side → ℝ → ℝ
  | .minus => Kernel9.bMinus
  | .plus => Kernel9.bPlus

def pole : Side → Label → Pole.Tensor
  | .minus => tensorMinus
  | .plus => tensorPlus

theorem profile_smooth (s : Side) : ContDiff ℝ ∞ (profile s) := by
  cases s
  · exact Kernel9.bMinus_smooth
  · exact Kernel9.bPlus_smooth

theorem pole_smooth (s : Side) :
    ∃ H : Atlas.X → CTensor, ContDiff ℝ ∞ H ∧
      ∀ q : Label, H q.val = asContinuous (pole s q) := by
  cases s
  · exact tensorMinus_smooth
  · exact tensorPlus_smooth

def poleTensor (s : Side) := Classical.choose (pole_smooth s)

theorem poleTensor_smooth (s : Side) : ContDiff ℝ ∞ (poleTensor s) :=
  (Classical.choose_spec (pole_smooth s)).1

theorem poleTensor_eq (s : Side) (q : Label) :
    poleTensor s q.val = asContinuous (pole s q) := (Classical.choose_spec (pole_smooth s)).2 q

def distorted (a p : ℝ) (x y : Atlas.X) := warp a p x (Core.tangent x y)

theorem distorted_smooth {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (fun w : ℝ × Atlas.X × Atlas.X => distorted a w.1 w.2.1 w.2.2) := by
  have ht : ContDiff ℝ ∞ (fun w : ℝ × Atlas.X × Atlas.X => Core.tangent w.2.1 w.2.2) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [Core.tangent,Hopf.σ₂,Hopf.σ₃] <;> fun_prop
  have hz : ContDiff ℝ ∞ (fun r : ℝ × Atlas.X × Atlas.X => quotient a (1-Glide.z r.2.1^2)) :=
    (contDiff_infty.mpr (quotient_smooth ha)).comp
      (f:=fun r : ℝ × Atlas.X × Atlas.X => 1-Glide.z r.2.1^2) (by unfold Glide.z; fun_prop)
  have hu : ContDiff ℝ ∞ (fun r : ℝ × Atlas.X × Atlas.X => axisPair r.2.1) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [axisPair,Glide.m,Glide.y] <;> fun_prop
  have hd : ContDiff ℝ ∞ (fun r : ℝ × Atlas.X × Atlas.X =>
      axisPair r.2.1 ⬝ᵥ Core.tangent r.2.1 r.2.2) := by
    unfold dotProduct
    apply ContDiff.sum
    intro i _
    exact (contDiff_pi.mp hu i).mul (contDiff_pi.mp ht i)
  exact ht.add ((((contDiff_fst.pow 2).mul hz).mul hd).smul hu)

abbrev PoleArgs := ℝ × ℝ × Atlas.X × Atlas.X × Atlas.X

def evalPole (a : ℝ) (s : Side) (w : PoleArgs) :=
  profile s w.1 * poleTensor s w.2.2.1 axis
    (distorted a w.2.1 w.2.2.1 w.2.2.2.1)
    (distorted a w.2.1 w.2.2.1 w.2.2.2.2)

theorem evalPole_smooth {a : ℝ} (ha : 0 < a) (s : Side) :
    ContDiff ℝ ∞ (evalPole a s) := by
  have h₁ := (distorted_smooth ha).comp (f:=fun w : PoleArgs => (w.2.1,w.2.2.1,w.2.2.2.1))
    (by fun_prop)
  have h₂ := (distorted_smooth ha).comp (f:=fun w : PoleArgs => (w.2.1,w.2.2.1,w.2.2.2.2))
    (by fun_prop)
  exact ((profile_smooth s).comp contDiff_fst).mul
    (((((poleTensor_smooth s).comp contDiff_snd.snd.fst).clm_apply contDiff_const).clm_apply h₁).clm_apply h₂)

def lifted (a p : ℝ) (s : Side) (P : Atlas.X → Atlas.X) (i j : Idx) (w : Domain) :=
  evalPole a s (w.1,p,P w.2,fderiv ℝ P w.2 (velocity i w).2,fderiv ℝ P w.2 (velocity j w).2)

theorem lifted_smooth {a : ℝ} (ha : 0 < a) (p : ℝ) (s : Side)
    {P : Atlas.X → Atlas.X} (hP : ContDiff ℝ ∞ P) (i j : Idx) :
    ContDiff ℝ ∞ (lifted a p s P i j) := by
  have hd := (hP.fderiv_right (m:=∞) (by simp)).comp (f:=(Prod.snd : Domain → Atlas.X)) contDiff_snd
  have hv k := hd.clm_apply (contDiff_infty.mpr (velocity_all k)).snd
  exact (evalPole_smooth ha s).comp (contDiff_fst.prodMk
    (contDiff_const.prodMk ((hP.comp contDiff_snd).prodMk ((hv i).prodMk (hv j)))))

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} (Y : Adaptive u ρ B Q)

def liftAt (n : ℕ) (s : Side) := lifted (u^2) (amplitude n) s (poleMap Y s n)
def liftBase (a : ℝ) (s : Side) := lifted a 0 s (branchBase a s)

theorem liftAt_smooth (n : ℕ) (s : Side) (i j : Idx) : ContDiff ℝ ∞ (liftAt Y n s i j) :=
  lifted_smooth (sq_pos_of_pos Y.hu) _ s (poleMap_smooth Y s n) i j

variable {I : Type*} {l : Filter I} {N : I → ℕ} {z : I → J Domain} {p : J Domain}
    (hN : Tendsto N l atTop) (hz : Tendsto z l (𝓝 p))
    (hs : ∀ i, ∃ q : Label, (z i).1.1.2 = q.val)

include hN hz hs in
theorem lift_moves (s : Side) (i j : Idx) :
    Moves l z p (fun k => liftAt Y (N k) s i j) (liftBase (u^2) s i j) := by
  have ht := moves_fixed hz (show ContDiff ℝ 2 (Prod.fst : Domain → ℝ) from contDiff_fst)
  have hx := pole_moves Y hN hz hs s
  have hv := dpole_moves Y hN hz hs s
  exact (ht.prod ((moves_const (decays.comp hN)).prod
    (hx.prod ((hv i).prod (hv j))))).map
      (contDiff_infty.mp (evalPole_smooth (sq_pos_of_pos Y.hu) s) 2)

end Twisted.Pass

/-! The differential of the chosen chart on both physical collars, applied
to all four frame vectors. The identities are in the selected affine chart. -/
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Hopf.AngularCharts
open Geo Geo.Koszul Pole End8

def frameCurve (q : Label) (i : Idx) (s : ℝ) : Label :=
  Classical.choose (path_label q i s)

theorem frameCurve_eq (t : ℝ) (q : Label) (i : Idx) (s : ℝ) :
    (frameCurve q i s).val = (framePath t q i s).2 := by
  rw [frameCurve,← Classical.choose_spec (path_label q i s)]
  fin_cases i <;> rfl

theorem curve_zero (q : Label) (i : Idx) : frameCurve q i 0 = q :=
  Subtype.ext ((frameCurve_eq 0 q i 0).trans (congrArg Prod.snd (framePath_zero _ _ _)))

theorem curve_hasDerivAt (t : ℝ) (q : Label) (i : Idx) :
    HasDerivAt (fun s => ((framePath t q i s).1,(frameCurve q i s).val))
      (frameVelocity q i) 0 := by
  simp_rw [frameCurve_eq t]
  exact framePath_hasDerivAt t q i

variable {a p t : ℝ} {A : ℝ → Label ≃ Label}
  (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
  (ht : regular t) (q : Label)

include hf hi ht in
theorem read_push (i : Idx) : Glide.pull A t q (Glide.push A t q (frameVelocity q i)) =
    frameVelocity q i :=
  (along_path hf hi (τ:=fun s => (framePath t q i s).1) (σ:=frameCurve q i)
    (curve_hasDerivAt t q i) ht (congrArg Prod.fst (framePath_zero _ _ _)) (curve_zero q i)).2

local notation "Cyl" => Glide.cylinder ha p hf hi

include ht in
theorem read_angular (i : Idx) {P : Atlas.X → Atlas.X}
    (hP : Differentiable ℝ P)
    (he : ∀ᶠ r in 𝓝 t, ∀ y : Label, (A r y).val = P y.val) :
    Lift.angular a p ((Cyl).chart t q) ((Cyl).point t q)
      (Glide.push A t q (frameVelocity q i)) =
        distorted a p (P q.val) (fderiv ℝ P q.val (frameVelocity q i).2) := by
  let τ s := (framePath t q i s).1
  have hτ : τ 0 = t := congrArg Prod.fst (framePath_zero _ _ _)
  have hq : A (τ 0) (frameCurve q i 0) = A t q := by rw [hτ,curve_zero]
  have hp := (along_path hf hi (τ:=τ) (σ:=frameCurve q i)
    (curve_hasDerivAt t q i) ht hτ (curve_zero q i)).1
  have hd : HasDerivAt (fun s => (τ s,(A (τ s) (frameCurve q i s)).val))
      ((frameVelocity q i).1, fderiv ℝ P q.val (frameVelocity q i).2) 0 := by
    apply ((framePath_hasDerivAt t q i).fst.prodMk (path_deriv q i hP)).congr_of_eventuallyEq
    have hc : Tendsto τ (𝓝 0) (𝓝 t) := by
      have h := (framePath_hasDerivAt t q i).continuousAt.fst
      exact hτ ▸ (show Tendsto τ (𝓝 0) (𝓝 (τ 0)) from h)
    filter_upwards [hc.eventually he] with s hs
    rw [hs,← frameCurve_eq 0]
    rw [hq,hτ,framePath_zero,framePath_zero,he.self_of_nhds]
  have hu := Lift.ambient_path (τ:=τ) (σ:=fun s => A (τ s) (frameCurve q i s))
    ht hτ hq hd hp
  have hv : Hopf.labelValue (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q)) =
      P q.val := (congrArg Prod.snd (Hopf.ambient_recover (q:=A t q) ht (.refl _ _))).trans
    (he.self_of_nhds q)
  change warp a p (Hopf.labelValue (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q)))
    (Core.tangent (Hopf.labelValue (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q)))
    (fderiv ℝ (Hopf.ambientCoords (Hopf.chart (A t q))) (Hopf.point (Hopf.ρ t) (A t q))
      (Glide.push A t q (frameVelocity q i))).2) = _
  rw [hu,hv]
  rfl

include ht in
theorem read_lift (s : Side) (i j : Idx) {P : Atlas.X → Atlas.X}
    (hP : Differentiable ℝ P)
    (he : profile s t ≠ 0 → ∀ᶠ r in 𝓝 t, ∀ y : Label, (A r y).val = P y.val) :
    Atlas.eval (Lift.lift a p (profile s) (pole s)) ((Cyl).chart t q) ((Cyl).point t q)
      (Glide.push A t q (frameVelocity q i)) (Glide.push A t q (frameVelocity q j)) =
        lifted a p s P i j (t,q.val) := by
  rw [Lift.eval_selected ha hf hi _ _ ht,lifted,evalPole]
  by_cases h : profile s t = 0
  · simp [h]
  rw [read_angular ha hf hi ht q i hP (he h),read_angular ha hf hi ht q j hP (he h),
    ← (he h).self_of_nhds q,poleTensor_eq,asContinuous_apply]
  rfl

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

include ht in
theorem poleMap_germ (n : ℕ) (s : Side) (h : profile s t ≠ 0) :
    ∀ᶠ r in 𝓝 t, ∀ y : Label, (e.A n r y).val = poleMap Y s n y.val := by
  have he := (Y.x n).tiltEnds (Adaptive.Active.bound Y n) (e.rot n .minus) (e.rot n .plus)
  cases s
  · have hl : t < 1/2 := lt_of_not_ge fun h' => h (Kernel9.bMinus_zero h')
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,Iio_mem_nhds hl] with r hr hl'
    intro y
    exact congrArg Subtype.val (he.left r hr hl' y)
  · have hu : Real.pi-1/2 < t := lt_of_not_ge fun h' => h (Kernel9.bPlus_zero h')
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioi_mem_nhds hu] with r hr hu'
    intro y
    simp only [poleMap,spun,branch,rightMap_eq]
    exact congrArg Subtype.val (he.right r hr hu' y)

def axisVector (e : Y.Active) (n : ℕ) (t : ℝ) (q : Label) (i : Idx) :=
  Glide.push (e.A n) t q (frameVelocity q i)

include ht in
theorem axis_read (n : ℕ) (i : Idx) :
    Glide.pull (e.A n) t q (axisVector e n t q i) = frameVelocity q i :=
  read_push (e.diffeo n).1 (e.diffeo n).2 ht q i

include ht in
theorem pole_read (n : ℕ) (s : Side) (i j : Idx) :
    Atlas.eval (Lift.lift (u^2) (amplitude n) (profile s) (pole s))
      ((e.chart n).chart t q) ((e.chart n).point t q)
      (axisVector e n t q i) (axisVector e n t q j) = liftAt Y n s i j (t,q.val) :=
  read_lift (sq_pos_of_pos Y.hu) (e.diffeo n).1 (e.diffeo n).2 ht q s i j
    ((poleMap_smooth Y s n).differentiable (by simp)) (poleMap_germ ht e n s)

end Twisted.Pass

/-! Product rules for moving directional jets and the ring of fixed smooth
fields. Singular behavior of an ambient formula at the poles is irrelevant. -/
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology

variable {t : ℝ} {ht : regular t} {q : Label}
    {F G : ℕ → R} {f g : R}

theorem Converges.mul (hf : Converges ht q F f) (hg : Converges ht q G g) :
    Converges ht q (fun n => F n * G n) (f*g) := by
  simpa only [Converges,map_mul] using Tendsto.mul hf hg

theorem dir_add (i : Idx) (f g : R) : dir i (f + g) = dir i f + dir i g := by
  fin_cases i <;> simp [dir]

theorem dir_mul (i : Idx) (f g : R) : dir i (f*g) = dir i f * g + f * dir i g := by
  fin_cases i <;> simp [dir]

theorem ScalarJet.add (hf : ScalarJet ht q F f) (hg : ScalarJet ht q G g) :
    ScalarJet ht q (fun n => F n + G n) (f+g) := by
  constructor
  · exact hf.val.add hg.val
  · intro i
    simp only [dir_add]
    exact (hf.one i).add (hg.one i)
  · intro i j
    simp only [dir_add]
    exact (hf.two i j).add (hg.two i j)

theorem ScalarJet.mul (hf : ScalarJet ht q F f) (hg : ScalarJet ht q G g) :
    ScalarJet ht q (fun n => F n * G n) (f*g) := by
  constructor
  · exact hf.val.mul hg.val
  · intro i
    simp only [dir_mul]
    exact ((hf.one i).mul hg.val).add (hf.val.mul (hg.one i))
  · intro i j
    simp only [dir_add,dir_mul]
    exact (((hf.two i j).mul hg.val).add ((hf.one j).mul (hg.one i))).add
      (((hf.one i).mul (hg.one j)).add (hf.val.mul (hg.two i j)))

theorem fixed_converges (ht : regular t) (q : Label) (f : R) :
    Converges ht q (fun _ => f) f := by
  obtain ⟨g,hg,rfl⟩ := exists_liftR f
  obtain ⟨G,hG,he⟩ := hg
  have h : Tendsto (fun z : ℕ × Label => (t,z.2.val)) (atTop ×ˢ 𝓝 q) (𝓝 (t,q.val)) :=
    tendsto_const_nhds.prodMk_nhds ((continuous_subtype_val.tendsto q).comp tendsto_snd)
  have hh := (hG (t,q.val) ht).continuousAt.tendsto.comp h
  simp only [Function.comp_def,he t _ ht] at hh
  exact hh

theorem fixed_scalar (ht : regular t) (q : Label) (f : R) :
    ScalarJet ht q (fun _ => f) f :=
  ⟨fixed_converges ht q f,fun _ => fixed_converges ht q _,fun _ _ => fixed_converges ht q _⟩

def smoothR {f : Domain → ℝ} (hf : ContDiff ℝ ∞ f) : R :=
  liftR (f:=fun t q => f (t,q.val))
    (show Kernel9.RegularField _ from ⟨f,fun _ _ => hf.contDiffAt,fun _ _ _ => rfl⟩)

theorem read_smoothR {f : Domain → ℝ} (hf : ContDiff ℝ ∞ f) (ht : regular t) (q : Label) :
    atR ht q (smoothR hf) = f (t,q.val) := rfl

end Twisted.Pass

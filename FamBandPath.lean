import FamBand

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-!
# Smooth composition on the Banach space of continuous paths

The differential acts at each point of the path. Uniform control follows
by testing the derivative on constant translates of the entire path.
-/
set_option synthInstance.maxHeartbeats 200000
namespace Twisted.Resonant.Flow
open Metric Filter Topology Set Asymptotics

variable {I E B : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

def applyPath : C(I,E →L[ℝ] B) →L[ℝ] C(I,E) →L[ℝ] C(I,B) := by
  let l : C(I,E →L[ℝ] B) →ₗ[ℝ] C(I,E) →ₗ[ℝ] C(I,B) :=
    { toFun := fun A => {
        toFun := fun x => ⟨fun i => A i (x i),A.continuous.clm_apply x.continuous⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun r x => by ext; simp }
      map_add' := fun A B => by ext; rfl
      map_smul' := fun r A => by ext; rfl }
  refine l.mkContinuous₂ (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) (E := C(I,E →L[ℝ] B)) (F := C(I,E)) (G := C(I,B)) 1 ?_
  intro A x
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  exact ((A i).le_opNorm (x i)).trans (mul_le_mul
    (A.norm_coe_le_norm i) (x.norm_coe_le_norm i) (norm_nonneg (x i)) (norm_nonneg A))

theorem post_deriv (f : C(E,B)) (hf : Differentiable ℝ f)
    (hc : Continuous (fderiv ℝ f)) (x : C(I,E)) :
    HasFDerivAt f.comp
      (applyPath (I := I) (E := E) (B := B) ((⟨fderiv ℝ f,hc⟩ : C(E,E →L[ℝ] B)).comp x)) x := by
  let D : C(E,E →L[ℝ] B) := ⟨_,hc⟩
  let c : E →L[ℝ] C(I,E) := ContinuousLinearMap.const ℝ I
  have hd : Continuous (fun y : E => D.comp (x+c y)) :=
    D.continuous_postcomp.comp (continuous_const.add c.continuous)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have hb : ∀ᶠ y in 𝓝 (0:E), ‖D.comp (x+c y) - D.comp x‖ < ε := by
    have hcont : Continuous (fun y : E => ‖D.comp (x+c y) - D.comp x‖) :=
      (continuous_norm (E := C(I,E →L[ℝ] B))).comp (hd.sub continuous_const)
    have he : ‖D.comp (x + c 0) - D.comp x‖ < ε := by rw [map_zero,add_zero,sub_self]; exact lt_of_eq_of_lt (@norm_zero C(I,E →L[ℝ] B) _) hε
    exact hcont.continuousAt.eventually_lt continuousAt_const he
  obtain ⟨δ,hδ,hd'⟩ := Metric.mem_nhds_iff.mp hb
  have hbound (i : I) (y : E) (hy : y ∈ ball (x i) δ) :
      ‖fderiv ℝ f y - fderiv ℝ f (x i)‖ ≤ ε := by
    have hdist : dist (y - x i) 0 < δ := by
      simpa [mem_ball,dist_eq_norm] using hy
    have h : ‖D.comp (x+c (y-x i)) - D.comp x‖ < ε := hd' hdist
    have he := ((D.comp (x+c (y-x i)) - D.comp x).norm_coe_le_norm i).trans h.le
    change ‖D (x i + (y-x i)) - D (x i)‖ ≤ ε at he
    rw [add_sub_cancel] at he
    exact he
  filter_upwards [ball_mem_nhds (0:C(I,E)) hδ] with h hh
  have hnorm : ‖h‖ < δ := by simpa [mem_ball,dist_eq_norm] using hh
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  have hmem : x i + h i ∈ ball (x i) δ := by
    simpa [mem_ball,dist_eq_norm] using (h.norm_coe_le_norm i).trans_lt hnorm
  have he := (convex_ball (x i) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hf x) (hbound i) (mem_ball_self hδ) hmem
  rw [add_sub_cancel_left] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm i) hε.le)

theorem smooth_post (n : ℕ) (f : C(E,B)) (hf : ∀ k : ℕ, ContDiff ℝ k f) :
    ContDiff ℝ n (fun g : C(I,E) => f.comp g) := by
  induction n generalizing B with
  | zero => simpa [contDiff_zero] using (f.continuous_postcomp (X := I))
  | succ n ih =>
    have hd := (hf 1).differentiable le_rfl
    have hc := (hf 1).continuous_fderiv le_rfl
    let D : C(E,E →L[ℝ] B) := ⟨_,hc⟩
    have hD : ∀ k : ℕ, ContDiff ℝ k D := fun k =>
      (hf (k+1)).fderiv_right (by exact_mod_cast le_rfl)
    have he (x : C(I,E)) := post_deriv f hd hc x
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (he x).differentiableAt,by simp,?_⟩
    have hE : fderiv ℝ (fun g : C(I,E) => f.comp g) =
        fun g => applyPath (I := I) (E := E) (B := B) (D.comp g) := funext fun g => (he g).fderiv
    rw [hE]
    exact (applyPath (I := I) (E := E) (B := B)).contDiff.comp (ih D hD)

end Twisted.Resonant.Flow

set_option synthInstance.maxHeartbeats 200000
namespace Twisted.Resonant.Flow
open Set MeasureTheory Topology Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E}

abbrev Segment (E : Type) [TopologicalSpace E] := C(Icc (0:ℝ) 1,E)

def extend (x : Segment E) (s : ℝ) : E := x (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extend_continuous (x : Segment E) : Continuous (extend x) :=
  x.continuous.comp continuous_projIcc

def integrate : Segment E →L[ℝ] Segment E := by
  let i : Segment E →ₗ[ℝ] Segment E :=
    { toFun := fun x => ⟨fun t => ∫ s in (0:ℝ)..t.val, extend x s,
        (intervalIntegral.continuous_primitive
          (fun a b => (extend_continuous x).intervalIntegrable a b) 0).comp
            continuous_subtype_val⟩
      map_add' := fun x y => by
        ext t
        exact intervalIntegral.integral_add ((extend_continuous x).intervalIntegrable _ _)
          ((extend_continuous y).intervalIntegrable _ _)
      map_smul' := fun a x => by ext t; exact intervalIntegral.integral_smul a (extend x) }
  refine i.mkContinuous 1 ?_
  intro x
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  have h : ‖∫ s in (0:ℝ)..t.val, extend x s‖ ≤ ‖x‖ * |t.val - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => x.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

def path (F : Flow v) (q : ℝ × E) : Segment E :=
  ⟨fun s => F.G (q.1*s.val) q.2,
    F.joint.comp (continuous_const.prodMk (continuous_const.mul continuous_subtype_val))⟩

omit [CompleteSpace E] in
theorem path_continuous (F : Flow v) : Continuous F.path := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact F.joint.comp (continuous_fst.snd.prodMk
    (continuous_fst.fst.mul (continuous_subtype_val.comp continuous_snd)))

theorem path_integral (F : Flow v) (hv : Continuous v) (q : ℝ × E) :
    F.path q - q.1 • integrate ((⟨v,hv⟩ : C(E,E)).comp (F.path q)) =
      (ContinuousLinearMap.const ℝ (Icc (0:ℝ) 1)) q.2 := by
  ext t
  let g := fun s => v (F.G (q.1*s) q.2)
  have hg : Continuous g :=
    hv.comp (F.joint.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
  have hd (s : ℝ) : HasDerivAt (fun r => F.G (q.1*r) q.2) (q.1 • g s) s := by
    simpa [g,Function.comp_def] using
      (F.ode q.2 (q.1*s)).scomp s ((hasDerivAt_id' s).const_mul q.1)
  have he : (∫ s in (0:ℝ)..t.val, extend ((⟨v,hv⟩ : C(E,E)).comp (F.path q)) s) =
      ∫ s in (0:ℝ)..t.val, g s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.property.1]
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.property.2⟩
    unfold extend
    rw [projIcc_of_mem _ hs']
    rfl
  change F.G (q.1*t.val) q.2 - q.1 •
    (∫ s in (0:ℝ)..t.val, extend ((⟨v,hv⟩ : C(E,E)).comp (F.path q)) s) = q.2
  rw [he,← intervalIntegral.integral_smul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((continuous_const.smul hg).intervalIntegrable _ _)]
  simp [F.start]

end Twisted.Resonant.Flow

/-!
# Smooth dependence of the complete autonomous flow

Solve on [0,1] after rescaling time. The path equation has invertible
linearization at time zero. The group law then gives smoothness at all
times without any uniformity assumption on the local inverse theorem.
-/
set_option synthInstance.maxHeartbeats 200000
namespace Twisted.Resonant.Flow
open Set Filter Topology

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private theorem undo {g : B → B} {u : E → B} (a : E) (hu : Continuous u)
    (hg : ContDiff ℝ ∞ g) (hd : HasFDerivAt g (ContinuousLinearMap.id ℝ B) (u a))
    (h : ContDiff ℝ ∞ (g ∘ u)) : ContDiffAt ℝ ∞ u a := by
  have hd' : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ B) : B →L[ℝ] B) (u a) := hd
  have h₀ : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hg' := hg.contDiffAt (x := u a)
  have hi := hg'.to_localInverse hd' h₀
  apply (hi.comp a h.contDiffAt).congr_of_eventuallyEq
  have he := (hg'.hasStrictFDerivAt' hd' h₀).eventually_left_inverse
  exact (hu.continuousAt (x := a)).eventually (he.mono (fun _ hx => hx.symm))

private theorem implicit_path {V : B → B} (hV : ContDiff ℝ ∞ V)
    {U : ℝ × E → B} (hc : Continuous U)
    {A : E → B} (ha : ContDiff ℝ ∞ A)
    (he : ∀ q, U q - q.1 • V (U q) = A q.2) (x : E) :
    ContDiffAt ℝ ∞ U (0,x) := by
  let b := U (0,x)
  let g := fun q : ℝ × B => (q.1,q.2 - q.1 • (V q.2 - V b))
  let u := fun q : ℝ × E => (q.1,U q)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk (contDiff_snd.sub
      (contDiff_fst.smul ((hV.comp contDiff_snd).sub contDiff_const)))
  have hu : Continuous u := continuous_fst.prodMk hc
  have hf : ContDiff ℝ ∞ (g ∘ u) := by
    have hfun : g ∘ u = fun q => (q.1,A q.2 + q.1 • V b) := by
      funext q
      simp only [Function.comp_apply,g,u,smul_sub,← he q]
      congr 1
      abel
    rw [hfun]
    exact contDiff_fst.prodMk ((ha.comp contDiff_snd).add (contDiff_fst.smul contDiff_const))
  have hd : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × B)) (u (0,x)) := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ B).hasFDerivAt (x := ((0:ℝ),b))
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ B).hasFDerivAt (x := ((0:ℝ),b))
    have h₃ := ((hV.differentiable (by simp) b).hasFDerivAt.comp ((0:ℝ),b) (f := ContinuousLinearMap.snd ℝ ℝ B) h₂).sub_const (V b)
    have hd' := h₁.prodMk (h₂.sub (h₁.smul h₃))
    convert hd' using 1
    ext z <;> simp
  exact (undo (0,x) hu hg hd hf).snd

variable {v : E → E} [CompleteSpace E]

theorem smooth_zero (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) (x : E) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => F.G q.1 q.2) (0,x) := by
  let f : C(E,E) := ⟨v,(hv 0).continuous⟩
  have h : ContDiff ℝ ∞ (fun y : Segment E => f.comp y) :=
    contDiff_infty.mpr (fun k => smooth_post k f hv)
  have hpath := implicit_path (V := (integrate (E := E)) ∘ f.comp)
    (A := ContinuousLinearMap.const ℝ (M := E) (Icc (0:ℝ) 1))
    ((integrate (E := E)).contDiff.comp h) F.path_continuous
    (ContinuousLinearMap.const ℝ (M := E) (Icc (0:ℝ) 1)).contDiff
    (F.path_integral f.continuous) x
  let e : Icc (0:ℝ) 1 := ⟨1,by simp⟩
  have he : (fun q : ℝ × E => F.G q.1 q.2) =
      (ContinuousMap.evalCLM ℝ e) ∘ F.path := by
    funext q
    change F.G q.1 q.2 = F.G (q.1*1) q.2
    rw [mul_one]
  rw [he]
  exact (ContinuousMap.evalCLM ℝ e).contDiff.contDiffAt.comp _ hpath

theorem smooth_fixed (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) (t : ℝ) (n : ℕ) :
    ContDiff ℝ n (F.G t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let S := {s : ℝ | ContDiffAt ℝ n (F.G s) x}
  let G := fun q : ℝ × E => F.G q.1 q.2
  have hG : Continuous G := F.joint.comp (continuous_snd.prodMk continuous_fst)
  have hf {s t : ℝ} (h : ContDiffAt ℝ n G (s-t,F.G t x)) (ht : t ∈ S) : s ∈ S := by
    have he : F.G s = G ∘ fun y => (s-t,F.G t y) := by
      funext y
      simp [G, ← F.add]
    change ContDiffAt ℝ n (F.G s) x
    rw [he]
    exact h.comp x (contDiffAt_const.prodMk ht)
  have hnear (r : ℝ) : ∀ᶠ s in 𝓝 r, s ∈ S ↔ r ∈ S := by
    have hr : ContDiffAt ℝ n G (0,F.G r x) :=
      (F.smooth_zero hv _).of_le (by exact_mod_cast (show (n:ℕ∞) ≤ ⊤ from le_top))
    have he := hr.eventually (by simp)
    have h₁ : Tendsto (fun s => (s-r,F.G r x)) (𝓝 r) (𝓝 (0,F.G r x)) := by
      have hh : Continuous (fun s : ℝ => (s-r,F.G r x)) :=
        (continuous_id.sub continuous_const).prodMk continuous_const
      simpa using hh.tendsto r
    have h₂ : Tendsto (fun s => (r-s,F.G s x)) (𝓝 r) (𝓝 (0,F.G r x)) := by
      have hh : Continuous (fun s => (r-s,F.G s x)) :=
        (continuous_const.sub continuous_id).prodMk (hG.comp (continuous_id.prodMk continuous_const))
      simpa using hh.tendsto r
    filter_upwards [h₁.eventually he,h₂.eventually he] with s hs hs'
    exact ⟨hf hs',hf hs⟩
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun r hr =>
    (hnear r).mono (fun _ hh => hh.mpr hr)
  have hc : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun r hr =>
    (hnear r).mono (fun _ hh => mt hh.mp hr))
  have h₀ : 0 ∈ S := by
    change ContDiffAt ℝ n (F.G 0) x
    rw [show F.G 0 = id from funext F.start]
    exact contDiffAt_id
  have he := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨0,h₀⟩
  exact show t ∈ S by rw [he]; trivial

theorem smooth (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) :
    ContDiff ℝ ∞ (fun q : ℝ × E => F.G q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  have hs := F.smooth_zero hv (F.G t x)
  have hc : ContDiff ℝ ∞ (F.G t) := contDiff_infty.mpr (F.smooth_fixed hv t)
  have he : (fun q : ℝ × E => F.G q.1 q.2) =
      (fun q : ℝ × E => F.G q.1 q.2) ∘ fun q => (q.1-t,F.G t q.2) := by
    funext q; simp [← F.add]
  have hh : ContDiff ℝ ∞ (fun q : ℝ × E => (q.1-t,F.G t q.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk (hc.comp contDiff_snd)
  have hG : ContDiffAt ℝ ∞ (fun q : ℝ × E => F.G q.1 q.2) (t-t,F.G t x) := by simpa using hs
  rw [he]
  exact hG.comp (t,x) hh.contDiffAt
end Twisted.Resonant.Flow

/-! Variation of the flow with respect to the initial value. -/
namespace Twisted.Resonant.Flow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E}

theorem variation (F : Flow v) (hv : ∀ k : ℕ, ContDiff ℝ k v) (x a : E) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (F.G s) x a)
      (fderiv ℝ v (F.G t x) (fderiv ℝ (F.G t) x a)) t := by
  let g := fun q : ℝ × E => F.G q.1 q.2
  have hg : ContDiff ℝ 2 g := contDiff_infty.mp (F.smooth hv) 2
  have dg := hg.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hx (s : ℝ) : fderiv ℝ (F.G s) x a = fderiv ℝ g (s,x) (0,a) := by
    have h : HasFDerivAt (fun y : E => (s,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have he := (dg (s,x)).hasFDerivAt.comp x (f := fun y => (s,y)) h
    exact congrArg (fun l : E →L[ℝ] E => l a) he.fderiv
  have ht (q : ℝ × E) : fderiv ℝ g q (1,0) = v (g q) := by
    have h : HasDerivAt (fun s => (s,q.2)) (1,0) q.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((dg q).hasFDerivAt.comp_hasDerivAt_of_eq _ h rfl).unique (F.ode q.2 q.1)
  have hE (z : ℝ × E) :
      HasFDerivAt (fun q => fderiv ℝ g q z)
        ((ContinuousLinearMap.apply ℝ E z).comp (fderiv ℝ (fderiv ℝ g) (t,x))) (t,x) :=
    (ContinuousLinearMap.apply ℝ E z).hasFDerivAt.comp _ (hD (t,x)).hasFDerivAt
  have h₁ : HasDerivAt (fun s => (s,x)) (1,0) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h₂ := (hE (0,a)).comp_hasDerivAt_of_eq t h₁ rfl
  have h₃ := hE (1,0)
  rw [show (fun q => fderiv ℝ g q (1,0)) = v ∘ g from funext ht] at h₃
  have h₄ := h₃.unique ((((hv 1).differentiable le_rfl) (g (t,x))).hasFDerivAt.comp _ (dg (t,x)).hasFDerivAt)
  have he : fderiv ℝ (fderiv ℝ g) (t,x) (0,a) (1,0) =
      fderiv ℝ v (g (t,x)) (fderiv ℝ g (t,x) (0,a)) :=
    congrArg (fun l : ℝ × E →L[ℝ] E => l (0,a)) h₄
  have hs := hg.contDiffAt.isSymmSndFDerivAt (x := (t,x)) (by simp) (1,0) (0,a)
  simp_rw [hx]
  exact h₂.congr_deriv (hs.trans he)

end Twisted.Resonant.Flow

/-!
# Preservation of the contact form

On the universal cover of each resonant annulus the actual differential
of every time map preserves ds + (m/2) dλ. The proof differentiates
the pullback along the variational equation.
-/
namespace Twisted.Resonant
open Schedule

def form (q a : Cover) : ℝ := a.2.2 + q.1 * a.2.1 / 2

variable {p : Choice} {δ w : ℝ}

theorem form_vector (p : Choice) (δ w : ℝ) (q : Cover) :
    form q (vector p δ w q) = H p δ w q := by
  simp only [vector,form]
  ring

theorem form_deriv {x y : ℝ → Cover} {a b : Cover} {t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    HasDerivAt (fun s => form (x s) (y s)) (form (x t) b + a.1 * (y t).2.1 / 2) t := by
  have h₁ : HasDerivAt (fun s => (x s).1) a.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ hx
  have h₂ : HasDerivAt (fun s => (y s).2) b.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt _ hy
  have h₃ : HasDerivAt (fun s => (y s).2.1) b.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h₂
  have h₄ : HasDerivAt (fun s => (y s).2.2) b.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h₂
  exact (h₄.fun_add ((h₁.fun_mul h₃).div_const 2)).congr_deriv (by unfold form; poly_close)

theorem dH_flow (p : Choice) (hd : 0 < δ) (w : ℝ) (q a : Cover) :
    fderiv ℝ (H p δ w) q a =
      ((vector p δ w q).2.1 * a.1 - (vector p δ w q).1 * a.2.1) / 2 := by
  have hz : fderiv ℝ (H p δ w) q (0,0,1) = 0 := by
    have hg : HasDerivAt (fun s => (q.1,q.2.1,s)) (0,0,1) q.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have h := (smooth_H p hd w).differentiable (by simp) q
    exact (h.hasFDerivAt.comp_hasDerivAt_of_eq _ hg rfl).unique
      (hasDerivAt_const q.2.2 (H p δ w q))
  have he (l : Cover →L[ℝ] ℝ) :
      l a = a.1 * l (1,0,0) + a.2.1 * l (0,1,0) + a.2.2 * l (0,0,1) := by
    have ha : a.1 • ((1,0,0) : Cover) + a.2.1 • ((0,1,0) : Cover) +
        a.2.2 • ((0,0,1) : Cover) = a := by ext <;> simp
    simpa only [map_add,map_smul,smul_eq_mul] using (congrArg l ha).symm
  rw [he,hz]
  simp only [vector]
  poly_close

theorem contact_infinitesimal (p : Choice) (hd : 0 < δ) (w : ℝ) (q a : Cover) :
    form q (fderiv ℝ (vector p δ w) q a) + (vector p δ w q).1 * a.2.1 / 2 = 0 := by
  let x := fun s : ℝ => q + s • a
  have hx : HasDerivAt x a 0 := by
    simpa [x] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add q
  have he : q = x 0 := by simp [x]
  have hv := (smooth_vector p hd w 1).differentiable le_rfl q
  have h₁ := form_deriv hx (hv.hasFDerivAt.comp_hasDerivAt_of_eq _ hx he)
  have hH := (smooth_H p hd w).differentiable (by simp) q
  have h₂ := hH.hasFDerivAt.comp_hasDerivAt_of_eq _ hx he
  simp only [Function.comp_apply,form_vector,← he] at h₁
  have h₃ := h₁.unique h₂
  rw [dH_flow p hd w] at h₃
  linarith

theorem Flow.smooth_contact (F : Flow (vector p δ w)) (hd : 0 < δ) :
    ContDiff ℝ ∞ (fun z : ℝ × Cover => F.G z.1 z.2) := F.smooth (smooth_vector p hd w)

theorem Flow.strict_contact (F : Flow (vector p δ w)) (hd : 0 < δ) (t : ℝ) (x a : Cover) :
    form (F.G t x) (fderiv ℝ (F.G t) x a) = form x a := by
  let u := fun s => form (F.G s x) (fderiv ℝ (F.G s) x a)
  have hu (s : ℝ) : HasDerivAt u 0 s := by
    have h := form_deriv (F.ode x s) (F.variation (smooth_vector p hd w) x a s)
    exact h.congr_deriv (contact_infinitesimal p hd w _ _)
  have h0 : u 0 = form x a := by
    unfold u
    rw [F.start,show F.G 0 = id from funext F.start,fderiv_id]
    rfl
  exact (is_const_of_deriv_eq_zero (fun s => (hu s).differentiableAt)
    (fun s => (hu s).deriv) t 0).trans h0

end Twisted.Resonant

/-!
# Smooth ambient representatives of the annular covering charts
-/
namespace Twisted.Schedule.Spin
open Glide Return7 Filter Topology Real

theorem smooth_meridian {u : ℝ} (hu : |u| < 1) (n : ℕ) :
    ContDiffAt ℝ n (fun x => (meridian x).val) u := by
  have h₁ := (abs_lt.mp hu).1
  have h₂ := (abs_lt.mp hu).2
  have hr : ContDiffAt ℝ n r u :=
    ((contDiffAt_const.add contDiffAt_id).div_const 2).sqrt (by
      change (1+u)/2 ≠ 0; linarith)
  have hs : ContDiffAt ℝ n s u :=
    ((contDiffAt_const.sub contDiffAt_id).div_const 2).sqrt (by
      change (1-u)/2 ≠ 0; linarith)
  have he : (fun x => (meridian x).val) =ᶠ[𝓝 u] fun x => (![r x,0,-s x,0]:Atlas.X) := by
    filter_upwards [continuous_id.abs.continuousAt.eventually (gt_mem_nhds hu)] with x hx
    simp [meridian,clamp_eq (show |x| < 1 from hx)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp <;> first | exact hr | exact hs.neg | exact contDiffAt_const

theorem smooth_point {a : ℝ} (ha : 0 < a) (p : ℝ) {z : Coord} (hz : |z.1| < 1) (n : ℕ) :
    ContDiffAt ℝ n (fun y => (point a p y).val) z := by
  have hs : ContDiffAt ℝ n (fun y : Coord => (flow a p y.2.2 (meridian y.1)).val) z :=
    (flow_smooth ha n).contDiffAt.comp z (f := fun y : Coord => (y.2.2,p,(meridian y.1).val))
      (contDiffAt_snd.snd.prodMk (contDiffAt_const.prodMk
        ((smooth_meridian hz n).comp z contDiffAt_fst)))
  exact (left_smooth n).contDiffAt.comp z (f := fun y : Coord =>
    (y.2.1/2,(flow a p y.2.2 (meridian y.1)).val)) ((contDiffAt_snd.fst.div_const 2).prodMk hs)

theorem smooth_arg {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have hc : ContDiffAt ℝ ∞ Complex.log w :=
    (Complex.contDiffAt_log hw (n := ∞)).restrict_scalars ℝ
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
    (Complex.imCLM.contDiff.contDiffAt.comp w hc)

theorem smooth_phase {w : ℂ} (hw : w ≠ 0) :
    ∃ f : ℂ → ℝ, ContDiffAt ℝ ∞ f w ∧ ∀ z : ℂ,
      ‖z‖ * cos (f z) = z.re ∧ ‖z‖ * sin (f z) = z.im := by
  by_cases hs : w ∈ Complex.slitPlane
  · exact ⟨Complex.arg,smooth_arg hs,fun z =>
      ⟨Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩⟩
  have hn : -w ∈ Complex.slitPlane := by
    change ¬(0 < w.re ∨ w.im ≠ 0) at hs
    push Not at hs
    have hl : w.re ≠ 0 := fun h => hw (Complex.ext h hs.2)
    exact Or.inl (by rw [Complex.neg_re]; linarith [lt_of_le_of_ne hs.1 hl])
  refine ⟨fun z => (-z).arg + π,((smooth_arg hn).comp w (f := fun z => -z)
    contDiffAt_id.neg).add contDiffAt_const,?_⟩
  intro z
  simp only [cos_add_pi,sin_add_pi,mul_neg]
  simpa using And.intro (congrArg Neg.neg (Complex.norm_mul_cos_arg (-z)))
    (congrArg Neg.neg (Complex.norm_mul_sin_arg (-z)))

def XA (x : Atlas.X) : ℂ := ⟨x 0,x 3⟩
def XB (x : Atlas.X) : ℂ := ⟨-x 2,x 1⟩

theorem XA_smooth (n : ℕ) : ContDiff ℝ n XA := by
  unfold XA
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0:Fin 4))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (3:Fin 4))).mul contDiff_const)

theorem XB_smooth (n : ℕ) : ContDiff ℝ n XB := by
  unfold XB
  simp_rw [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (2:Fin 4)).neg).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1:Fin 4))).mul contDiff_const)

def chart (a p : ℝ) (f g : ℂ → ℝ) (x : Atlas.X) : Coord :=
  let t := (f (XA x)-g (XB x))/2
  let params := (p,(meridian (m x)).val)
  (m x,f (XA x)+g (XB x)-2*bend a t params,(clock a).time t params)

theorem smooth_chart {a : ℝ} (ha : 0 < a) (p : ℝ) {f g : ℂ → ℝ} {q : Label}
    (hq : |roundClairaut q| < 1) (hf : ContDiffAt ℝ ∞ f (A q)) (hg : ContDiffAt ℝ ∞ g (B q))
    (n : ℕ) : ContDiffAt ℝ n (chart a p f g) q.val := by
  have hx := (contDiffAt_infty.mp hf n).comp q.val (f := XA) (XA_smooth n).contDiffAt
  have hy := (contDiffAt_infty.mp hg n).comp q.val (f := XB) (XB_smooth n).contDiffAt
  have hm := (smooth_meridian hq n).comp q.val (f := m) (smooth_m n).contDiffAt
  let Z := fun x => ((f (XA x)-g (XB x))/2,p,(meridian (m x)).val)
  have hz : ContDiffAt ℝ n Z q.val :=
    ((hx.sub hy).div_const 2).prodMk (contDiffAt_const.prodMk hm)
  exact (smooth_m n).contDiffAt.prodMk
    (((hx.add hy).sub (contDiffAt_const.mul
      ((elapsed_smooth (drift_smooth ha) n).contDiffAt.comp q.val (f := Z) hz))).prodMk
      ((elapsed_smooth (clock a).smooth n).contDiffAt.comp q.val (f := Z) hz))

theorem exists_chart {a : ℝ} (ha : 0 < a) (p : ℝ) (q : Label)
    (hq : |roundClairaut q| < 1) :
    ∃ U : Atlas.X → Coord, (∀ n : ℕ, ContDiffAt ℝ n U q.val) ∧
      ∀ y : Label, |roundClairaut y| < 1 →
        (U y.val).1 = roundClairaut y ∧ point a p (U y.val) = y := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hq
  have hA : A q ≠ 0 := norm_pos_iff.mp (by
    rw [normA,r]; exact Real.sqrt_pos.mpr (by linarith))
  have hB : B q ≠ 0 := norm_pos_iff.mp (by
    rw [normB,s]; exact Real.sqrt_pos.mpr (by linarith))
  obtain ⟨f,hf,hf'⟩ := smooth_phase hA
  obtain ⟨g,hg,hg'⟩ := smooth_phase hB
  exact ⟨chart a p f g,smooth_chart ha p hq hf hg,
    fun y hy => ⟨rfl,unwrap_point a p hf' hg' y hy⟩⟩

end Twisted.Schedule.Spin

/-!
# The actual descended one-parameter family of diffeomorphisms

This supplies the forward and inverse smoothness in the angular chart
API, also after a smooth change of radial parameter.
-/
namespace Twisted.Schedule
open Resonant Glide Hopf.AngularCharts Filter Topology

namespace Annulus
variable {b : Cylinder} {ρ w : ℝ} {p : Choice} {v : Coord → Coord}
    {F : Flow v} (c : Annulus b ρ w) (g : Generator p ρ w v F)

include g in
theorem descend_add (t u : ℝ) (q : Label) :
    c.descend F (t+u) q = c.descend F t (c.descend F u q) := by
  by_cases h : b.clairaut q ∈ c.W
  · obtain ⟨hx,he⟩ := c.pick_spec h
    conv_lhs => rw [← he,c.lift g hx,F.add]
    conv_rhs => rw [← he,c.lift g hx,c.lift g (c.stays g hx u)]
  · have ho : ¬active ρ (b.clairaut q) := fun hq => h (c.wide _ hq)
    rw [c.stationary g ho,c.stationary g ho,c.stationary g ho]

end Annulus

namespace Spin

theorem smooth_descent {b : Cylinder} {ρ w a P : ℝ} (ha : 0 < a) (c : Annulus b ρ w)
    (hproj : c.project = point a P) (hW : c.W = zone a) (hm : b.clairaut = roundClairaut)
    {p : Choice} {F : Flow (vector p ρ w)} (g : Generator p ρ w (vector p ρ w) F)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    ContDiffOn ℝ n (onSphere fun t q => (c.descend F (r t) q).val)
      LabelExtension.regularLabels := by
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  have hc : Continuous (fun y : ℝ × Atlas.X => m y.2) :=
    (smooth_m 0).continuous.comp continuous_snd
  by_cases h : roundClairaut q ∈ zone a
  · obtain ⟨U,hsU,hU⟩ := exists_chart ha P q h.2
    have hq : (U x).1 ∈ c.W := by rw [hW,(hU q h.2).1]; exact h
    have hy := c.stays g hq (r t)
    rw [hW] at hy
    let V := fun y : ℝ × Atlas.X => F.G (r y.1) (U y.2)
    have hV : ContDiffAt ℝ n V (t,x) :=
      (contDiff_infty.mp (F.smooth_contact c.pos) n).contDiffAt.comp (t,x)
        (f := fun y : ℝ × Atlas.X => (r y.1,U y.2))
        (((contDiff_infty.mp hr n).comp contDiff_fst).contDiffAt.prodMk
          ((hsU n).comp (t,x) contDiffAt_snd))
    have hT : ContDiffAt ℝ n (fun y => (point a P (V y)).val) (t,x) :=
      (smooth_point ha P (z := V (t,x)) hy.2 n).comp (t,x) hV
    refine hT.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    have he : ∀ᶠ y in 𝓝 (t,x), m y.2 ∈ zone a :=
      (hc.tendsto (t,x)).eventually ((zone_open a).mem_nhds h)
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : (U y.2).1 ∈ c.W := by rw [hW,(hU l h₂.2).1]; exact h₂
    have h₄ : c.project (U y.2) = l := by rw [hproj]; exact (hU l h₂.2).2
    change onSphere _ (y.1,l.val) = _
    rw [onSphere_eq]
    have h₅ := c.lift g h₃ (r y.1)
    rw [h₄,hproj] at h₅
    exact congrArg Subtype.val h₅
  · have hq : ¬active ρ (m x) := fun ha' => h (hW ▸ c.wide _ ha')
    have hga : IsClosed {u : ℝ | active ρ u} :=
      (isClosed_le continuous_const continuous_id.abs).inter
        (isClosed_le continuous_id.abs continuous_const)
    have he : ∀ᶠ y in 𝓝 (t,x), ¬active ρ (m y.2) :=
      (hc.tendsto (t,x)).eventually (hga.isOpen_compl.mem_nhds hq)
    refine contDiffAt_snd.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : ¬active ρ (b.clairaut l) := by rw [hm]; exact h₂
    change onSphere _ (y.1,l.val) = _
    rw [onSphere_eq]
    exact congrArg Subtype.val (c.stationary g h₃ (r y.1))

end Spin
end Twisted.Schedule

/-! Uniform spatial C^k smallness of the contact gluing on the actual
sphere of spin labels. Derivatives are taken in the fixed radial extension
near the sphere, with no parameter-dependent change of coordinates. -/
namespace Twisted.Schedule.Spin
open Glide Resonant Hopf.AngularCharts LabelExtension Filter Topology Weighted

theorem smooth_spatial {H : ℝ → Atlas.X → Atlas.X} {p : ℝ × Atlas.X}
    (h : ∀ n : ℕ, ContDiffAt ℝ n (Function.uncurry H) p) (k n : ℕ) :
    ContDiffAt ℝ n (fun z : ℝ × Atlas.X => iteratedFDeriv ℝ k (H z.1) z.2) p := by
  induction k generalizing n with
  | zero =>
    exact (h n).continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ Atlas.X Atlas.X).symm :
        _ →L[ℝ] Atlas.X [×0]→L[ℝ] Atlas.X)
  | succ k ih =>
    let f := fun z : ℝ × Atlas.X => iteratedFDeriv ℝ k (H z.1)
    let φ := fun z : (ℝ × Atlas.X) × Atlas.X => (z.1.1,z.2)
    have hf : ContDiffAt ℝ (↑n + 1) (Function.uncurry f) (p,p.2) := by
      have he : ContDiffAt ℝ (↑n + 1) (fun z : ℝ × Atlas.X =>
          iteratedFDeriv ℝ k (H z.1) z.2) p := by simpa using ih (n+1)
      exact he.comp (p,p.2) (f := φ) (by unfold φ; fun_prop)
    have hd := ContDiffAt.fderiv (f := f) (g := Prod.snd) hf
      (contDiffAt_snd (n := (n:WithTop ℕ∞))) le_rfl
    exact hd.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Atlas.X) Atlas.X).symm :
        _ →L[ℝ] Atlas.X [×(k+1)]→L[ℝ] Atlas.X)

def extend (G : ℝ → Label → Label) (t : ℝ) (x : Atlas.X) : Atlas.X :=
  onSphere (fun s q => (G (s-Real.pi/2) q).val) (project (t+Real.pi/2,x))

def Close (G : ℝ → Label → Label) (k : ℕ) (ε t : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ q : Label,
    dist (iteratedFDeriv ℝ i (extend G t) q.val)
      (iteratedFDeriv ℝ i (extend G 0) q.val) < ε

theorem eventually_close {G : ℝ → Label → Label}
    (h : ∀ n : ℕ, ContDiffOn ℝ n (onSphere fun t q => (G (t-Real.pi/2) q).val) regularLabels)
    {ε : ℝ} (he : 0 < ε) (k : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), Close G k ε t := by
  have hh (n : ℕ) (q : Label) : ContDiffAt ℝ n (Function.uncurry (extend G)) (0,q.val) := by
    let p := (0+Real.pi/2,q.val)
    have ht : regular p.1 := by
      change 0 < 0 + Real.pi/2 ∧ 0+Real.pi/2 < Real.pi
      constructor <;> linarith [Real.pi_pos]
    have hp : 0 < square p.2 := by
      rw [show square p.2 = 1 from q.property]; norm_num
    have hs := ((h n _ (project_mem ht hp)).comp p (project_smooth n p hp).contDiffWithinAt
      (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hp)
    exact hs.comp (0,q.val) (f := fun z : ℝ × Atlas.X => (z.1 + Real.pi/2,z.2)) (by fun_prop)
  have hi (i : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q : Label,
      dist (iteratedFDeriv ℝ i (extend G t) q.val)
        (iteratedFDeriv ℝ i (extend G 0) q.val) < ε := by
    apply eventually_all_labels
    intro q
    rw [← nhds_prod_eq]
    have hd := (smooth_spatial (fun n => hh n q) i 0).continuousAt
    have h₁ := hd.comp (x := ((0:ℝ),q)) (f := fun z : ℝ × Label => (z.1,z.2.val))
      (by fun_prop)
    have h₂ := hd.comp (x := ((0:ℝ),q)) (f := fun z : ℝ × Label => ((0:ℝ),z.2.val))
      (by fun_prop)
    exact (h₁.dist h₂).eventually (gt_mem_nhds (by simp [he]))
  have hb := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (k+1)))).mpr
    (fun i _ => hi i)
  filter_upwards [hb] with t ht
  exact fun i hle => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

variable {n : ℕ} {u ρ B : ℝ} {p : Choice}

theorem close_gluing {d : Data} (h : Setup n d u) (p : Choice)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), Close (h.isotopy p).G k ε t := by
  apply eventually_close _ he k
  intro j
  let c := h.chart
  exact smooth_descent (P := amplitude n) (sq_pos_of_pos h.positive) c rfl rfl h.level
    (c.contact_generator p (frequency_pos n) (c.flow p (frequency_pos n)))
    (contDiff_id.sub contDiff_const) j

end Twisted.Schedule.Spin

/-! Smooth signed angle changes with a taper independent of the angular
amplitude. The small parameter is to be selected after the frequency. -/
namespace Twisted.Schedule.Spin.Normal
open Glide Filter Topology Real BandRealization

def edge (u ρ : ℝ) := (u+ρ/2)/2
def taper (u ρ a : ℝ) :=
  Real.smoothTransition ((a-edge u ρ)/(ρ/2-edge u ρ)) *
  Real.smoothTransition ((1-a-edge u ρ)/(ρ/2-edge u ρ))

theorem taper_smooth (u ρ : ℝ) (k : ℕ) : ContDiff ℝ k (taper u ρ) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))

variable {u ρ : ℝ}

theorem taper_one (h : u < ρ/2) {m : ℝ} (hm : active ρ m) :
    taper u ρ |m| = 1 := by
  have hd : 0 < ρ/2-edge u ρ := by unfold edge; linarith
  rw [taper,Real.smoothTransition.one_of_one_le
    ((one_le_div hd).mpr (by linarith [hm.1] : ρ/2-edge u ρ ≤ |m|-edge u ρ)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr
      (by linarith [hm.2] : ρ/2-edge u ρ ≤ 1-|m|-edge u ρ)),one_mul]

def support (u ρ m : ℝ) := edge u ρ ≤ |m| ∧ |m| ≤ 1-edge u ρ

theorem taper_zero (h : u < ρ/2) {m : ℝ} (hm : ¬support u ρ m) :
    taper u ρ |m| = 0 := by
  have hd : 0 < ρ/2-edge u ρ := by unfold edge; linarith
  by_cases hl : |m| < edge u ρ
  · rw [taper,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) hd.le),zero_mul]
  · have hx : 1-edge u ρ < |m| := lt_of_not_ge (fun hr => hm ⟨le_of_not_gt hl,hr⟩)
    rw [taper,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : 1-|m|-edge u ρ ≤ 0) hd.le),mul_zero]

theorem support_zone (hu : 0 < u) (h : u < ρ/2) {m : ℝ} (hm : support u ρ m) :
    m ∈ zone (u^2) := by
  unfold support edge at hm
  exact ⟨by nlinarith [hm.1,sq_abs m],by linarith [hm.2]⟩

def argument (i : Side) (u ρ t m ζ : ℝ) :=
  let x := cutoff ρ |m| * Real.cos ζ
  let y := cutoff ρ |m| * Real.sin ζ
  let s := if m < 0 then -(t/8) else t/8
  let c := Real.sqrt (1-(t/8)^2)
  let k := 4*c*s
  let v := taper u ρ |m| * Real.arcsin s
  match i with
  | .minus => -(3*v) + (t/2) * (-(s-k*c)*x + (c-k*s)*y)
  | .plus => v + (t/2) * ((s+k*c)*x + (-c-k*s)*y)

theorem argument_zero (hu : 0 < u) (h : u < ρ/2) {m : ℝ} (hm : ¬support u ρ m)
    (i : Side) (t ζ : ℝ) : argument i u ρ t m ζ = 0 := by
  have hi : ¬active ρ m := fun ha => hm (by
    unfold support edge; constructor <;> linarith [ha.1,ha.2])
  cases i <;> simp [argument,taper_zero h hm,inactive (by linarith) hi]

theorem initial (i : Side) (u ρ m ζ : ℝ) : argument i u ρ 0 m ζ = 0 := by
  cases i <;> simp [argument]

theorem arg_smooth {z : ℝ × Coord} (hz : z.2.1 ≠ 0) (ht : |z.1| < 2)
    (i : Side) (u ρ ω₀ : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun y : ℝ × Coord =>
      argument i u ρ y.1 y.2.1 (ω₀*y.2.2.1)) z := by
  let m : ℝ × Coord → ℝ := fun y => y.2.1
  let t : ℝ × Coord → ℝ := Prod.fst
  let s := fun y => if m y < 0 then -(t y/8) else t y/8
  let a := fun y : ℝ × Coord => ω₀*y.2.2.1
  have hm : ContDiffAt ℝ n m z := contDiffAt_snd.fst
  have hT : ContDiffAt ℝ n t z := contDiffAt_fst
  have hA : ContDiffAt ℝ n a z := contDiffAt_const.mul contDiffAt_snd.snd.fst
  have hs : ContDiffAt ℝ n s z := by
    rcases lt_or_gt_of_ne hz with h|h
    · apply (hT.div_const 8).neg.congr_of_eventuallyEq
      filter_upwards [hm.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact if_pos hy
    · apply (hT.div_const 8).congr_of_eventuallyEq
      filter_upwards [hm.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact if_neg (not_lt.mpr (le_of_lt hy))
  have he : -1 < s z ∧ s z < 1 := by
    unfold s t
    split <;> constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hv := ((taper_smooth u ρ n).contDiffAt.comp z (hm.abs hz)).mul
    ((Real.contDiffAt_arcsin he.1.ne' he.2.ne).comp z hs)
  have hc : ContDiffAt ℝ n (fun y => Real.sqrt (1-(t y/8)^2)) z := by
    refine (contDiffAt_const.sub ((hT.div_const 8).pow 2)).sqrt ?_
    change 1-(z.1/8)^2 ≠ 0
    nlinarith [sq_abs z.1,abs_nonneg z.1]
  have hk := ((contDiffAt_const (c := (4:ℝ))).mul hc).mul hs
  have hr := ((contDiff_infty.mp (cutoff_smooth ρ) n).contDiffAt).comp z (hm.abs hz)
  have hx := hr.mul hA.cos
  have hy := hr.mul hA.sin
  cases i with
  | minus =>
    exact ((contDiffAt_const (c := (3:ℝ))).mul hv).neg.add
      ((hT.div_const 2).mul (((hs.sub (hk.mul hc)).neg.mul hx).add
        ((hc.sub (hk.mul hs)).mul hy)))
  | plus =>
    exact hv.add ((hT.div_const 2).mul
      (((hs.add (hk.mul hc)).mul hx).add ((hc.neg.sub (hk.mul hs)).mul hy)))

variable {n : ℕ} {d : Data} (h : Setup n d u)

def shift (i : Side) (t : ℝ) (q : Label) : ℝ :=
  argument i u d.δ t (d.b.clairaut q) (h.chart.phase q)

theorem shift_chart (i : Side) (t : ℝ) {z : Coord} (hz : z.1 ∈ h.chart.W) :
    shift h i t (h.chart.project z) =
      argument i u d.δ t z.1 (order n/2 * z.2.1) := by
  let c := h.chart
  have hc := c.level z hz
  have hw : d.b.clairaut (c.project z) ∈ c.W := by rw [hc]; exact hz
  obtain ⟨hu,hp⟩ := c.pick_spec hw
  obtain ⟨v,⟨_,hk,hs⟩,he,_⟩ := c.deck z _ hz hu hp.symm
  change argument i u d.δ t (d.b.clairaut (c.project z))
    (order n/2 * (c.pick (c.project z)).2.1) = _
  rw [hc,he]
  simp [argument,mul_add,Real.cos_add,Real.sin_add,hk,hs]

theorem fixed (i : Side) (t s : ℝ) (q : Label) :
    shift h i t (d.b.φ s q) = shift h i t q := by
  by_cases hq : d.b.clairaut q ∈ h.chart.W
  · obtain ⟨hz,he⟩ := h.chart.pick_spec hq
    have h' : (h.chart.pick q + (0,0,s) : Coord).1 ∈ h.chart.W := by simpa using hz
    conv_lhs => rw [← he,← h.chart.spin _ hz,shift_chart h i t h']
    conv_rhs => rw [← he,shift_chart h i t hz]
    simp
  · have hn : ¬support u d.δ (d.b.clairaut q) := fun hs =>
      hq (support_zone h.positive h.small hs)
    rw [shift,shift,d.b.conserved,argument_zero h.positive h.small hn,
      argument_zero h.positive h.small hn]

end Twisted.Schedule.Spin.Normal

/-! Joint smoothness and uniform finite-order control of the two normal
angle shifts. The allowable parameter may depend on the frequency. -/
namespace Twisted.Schedule.Spin.Normal
open Glide Filter Topology Real BandRealization LabelExtension

variable {n : ℕ} {u : ℝ} {d : Data} (h : Setup n d u)

def reprAngle (i : Side) (z : ℝ × Atlas.X) :=
  onLabel (fun t q => shift h i (t-π/2) q) z

theorem smooth_repr (i : Side) (k : ℕ) :
    ContDiffOn ℝ k (reprAngle h i) regularLabels := by
  rintro ⟨t,x⟩ hx
  let q : Label := ⟨x,hx.2⟩
  have hc : Continuous (fun y : ℝ × Atlas.X => m y.2) :=
    (smooth_m 0).continuous.comp continuous_snd
  by_cases hq : roundClairaut q ∈ zone (u^2)
  · obtain ⟨U,hsU,hU⟩ := exists_chart (sq_pos_of_pos h.positive) (amplitude n) q hq.2
    let V := fun y : ℝ × Atlas.X => (y.1-π/2,U y.2)
    have hV : ContDiffAt ℝ k V (t,x) :=
      (contDiffAt_fst.sub contDiffAt_const).prodMk ((hsU k).comp (t,x) contDiffAt_snd)
    have hz : (V (t,x)).2.1 ≠ 0 := by
      change (U q.val).1 ≠ 0
      rw [(hU q hq.2).1]
      exact h.chart.avoids _ hq
    have ht : |(V (t,x)).1| < 2 := by
      change |t-π/2| < 2
      exact abs_lt.mpr (by constructor <;> linarith [hx.1.1,hx.1.2,Real.pi_lt_four])
    have hs := (arg_smooth hz ht i u d.δ (order n/2) k).comp (t,x) hV
    refine hs.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    have he : ∀ᶠ y in 𝓝 (t,x), m y.2 ∈ zone (u^2) :=
      (hc.tendsto (t,x)).eventually ((zone_open _).mem_nhds hq)
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : (U y.2).1 ∈ h.chart.W := by rw [(hU l h₂.2).1]; exact h₂
    have h₄ : h.chart.project (U y.2) = l := (hU l h₂.2).2
    have hu := shift_chart h i (y.1-π/2) h₃
    rw [h₄] at hu
    exact (onLabel_eq _ y.1 l).trans hu
  · have hn : ¬support u d.δ (m x) := fun hs => hq (support_zone h.positive h.small hs)
    have hs : IsClosed {a : ℝ | support u d.δ a} :=
      (isClosed_le continuous_const continuous_id.abs).inter
        (isClosed_le continuous_id.abs continuous_const)
    have he : ∀ᶠ y in 𝓝 (t,x), ¬support u d.δ (m y.2) :=
      (hc.tendsto (t,x)).eventually (hs.isOpen_compl.mem_nhds hn)
    refine (contDiffAt_const (c := (0:ℝ))).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y h₁ h₂
    let l : Label := ⟨y.2,h₁.2⟩
    have h₃ : ¬support u d.δ (d.b.clairaut l) := by rw [h.level]; exact h₂
    exact (onLabel_eq _ y.1 l).trans (argument_zero h.positive h.small h₃ _ _ _)

def pair (t : ℝ) (x : Atlas.X) : Atlas.X :=
  let z := project (t+π/2,x)
  ![reprAngle h .minus z,reprAngle h .plus z,0,0]

theorem pair_zero : pair h 0 = fun _ => (0:Atlas.X) := by
  funext x i
  fin_cases i <;> simp [pair,reprAngle,project,onLabel,shift,initial]

theorem smooth_pair (j : ℕ) (q : Label) :
    ContDiffAt ℝ j (Function.uncurry (pair h)) (0,q.val) := by
  let p := (0+π/2,q.val)
  have ht : regular p.1 := by
    change 0 < 0 + π/2 ∧ 0+π/2 < π
    constructor <;> linarith [Real.pi_pos]
  have hp : 0 < square p.2 := by
    rw [show square p.2 = 1 from q.property]; norm_num
  have hh (i : Side) : ContDiffAt ℝ j
      (fun z : ℝ × Atlas.X => reprAngle h i (project (z.1+π/2,z.2))) (0,q.val) := by
    have hs := ((smooth_repr h i j _ (project_mem ht hp)).comp p
      (project_smooth j p hp).contDiffWithinAt
      (Set.mapsTo_preimage project regularLabels)).contDiffAt (project_nhds ht hp)
    exact hs.comp (0,q.val) (f := fun z : ℝ × Atlas.X => (z.1+π/2,z.2)) (by fun_prop)
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp only [Function.uncurry,pair] <;>
    first | exact hh .minus | exact hh .plus | exact contDiffAt_const

def Small (k : ℕ) (ε t : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ q : Label, ‖iteratedFDeriv ℝ i (pair h t) q.val‖ < ε

theorem eventually_small {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Small h k ε t := by
  have hi (i : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q : Label,
      ‖iteratedFDeriv ℝ i (pair h t) q.val‖ < ε := by
    apply eventually_all_labels
    intro q
    rw [← nhds_prod_eq]
    have hd := (smooth_spatial (fun j => smooth_pair h j q) i 0).continuousAt
    have hc := hd.comp (x := ((0:ℝ),q)) (f := fun z : ℝ × Label => (z.1,z.2.val))
      (by fun_prop)
    refine hc.norm.eventually (gt_mem_nhds (show ‖iteratedFDeriv ℝ i (pair h 0) q.val‖ < ε from ?_))
    change ‖iteratedFDeriv ℝ i (pair h 0) q.val‖ < ε
    rw [pair_zero]
    cases i <;> simp [he]
  have hb := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (k+1)))).mpr
    (fun i _ => hi i)
  filter_upwards [hb] with t ht
  exact fun i hle => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

end Twisted.Schedule.Spin.Normal

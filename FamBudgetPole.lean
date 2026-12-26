import FamBudget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! The two-sided cutoff construction in formula (2). A single profile gives
the prescribed endpoint values, the inward jets, and zero linear term on the
open central interval and the two small collars. -/
namespace Twisted.Schedule
open BandRealization Filter Topology

structure Pole where
  K : Atlas.X → ℝ
  J : Atlas.X → ℝ
  smoothK : ∀ (n : ℕ) (q : Label), ContDiffAt ℝ n K q.val
  smoothJ : ∀ (n : ℕ) (q : Label), ContDiffAt ℝ n J q.val

structure Width where
  ρ : ℝ
  pos : 0 < ρ
  small : 4*ρ < Real.pi

namespace Width
variable (w : Width)

def χ (t : ℝ) : ℝ := Real.smoothTransition ((2*w.ρ - t) / w.ρ)

theorem smoothχ (n : ℕ) : ContDiff ℝ n w.χ :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const w.ρ)

theorem near {t : ℝ} (h : t ≤ w.ρ) : w.χ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div w.pos).mpr (by linarith))

theorem far {t : ℝ} (h : 2*w.ρ ≤ t) : w.χ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) w.pos.le)

def radial (l r : Pole) : SmoothField where
  F := fun p => w.χ p.1 * (l.K p.2 + p.1*l.J p.2) +
    w.χ (Real.pi-p.1) * (r.K p.2 + (Real.pi-p.1)*r.J p.2)
  smooth := by
    intro n t q
    have ht : ContDiffAt ℝ n (fun p : ℝ × Atlas.X => Real.pi-p.1) (t,q.val) :=
      contDiffAt_const.sub contDiffAt_fst
    have hK (z : Pole) : ContDiffAt ℝ n (fun p : ℝ × Atlas.X => z.K p.2) (t,q.val) :=
      (z.smoothK n q).comp (t,q.val) contDiffAt_snd
    have hJ (z : Pole) : ContDiffAt ℝ n (fun p : ℝ × Atlas.X => z.J p.2) (t,q.val) :=
      (z.smoothJ n q).comp (t,q.val) contDiffAt_snd
    exact (((w.smoothχ n).comp contDiff_fst).contDiffAt.mul
      ((hK l).add (contDiffAt_fst.mul (hJ l)))).add
      (((w.smoothχ n).contDiffAt.comp (t,q.val) ht).mul
        ((hK r).add (ht.mul (hJ r))))

variable (l r : Pole)

theorem left {t : ℝ} (ht : t ≤ w.ρ) (q : Label) :
    (w.radial l r).value t q = l.K q.val + t*l.J q.val := by
  have h : 2*w.ρ ≤ Real.pi-t := by linarith [w.small,w.pos]
  simp [SmoothField.value,radial,w.near ht,w.far h]

theorem right {t : ℝ} (ht : Real.pi-t ≤ w.ρ) (q : Label) :
    (w.radial l r).value t q = r.K q.val + (Real.pi-t)*r.J q.val := by
  have h : 2*w.ρ ≤ t := by linarith [w.small,w.pos]
  simp [SmoothField.value,radial,w.near ht,w.far h]

theorem left_value (q : Label) : (w.radial l r).value 0 q = l.K q.val := by
  simpa using w.left l r w.pos.le q

theorem right_value (q : Label) : (w.radial l r).value Real.pi q = r.K q.val := by
  simpa using w.right l r (show Real.pi-Real.pi ≤ w.ρ by linarith [w.pos]) q

theorem left_derivative {t : ℝ} (h : t < w.ρ) (q : Label) :
    (w.radial l r).D.value t q = l.J q.val := by
  have he : (fun s => (w.radial l r).value s q) =ᶠ[𝓝 t]
      fun s => l.K q.val + s*l.J q.val := by
    filter_upwards [gt_mem_nhds h] with s hs
    exact w.left l r (le_of_lt hs) q
  change deriv (fun s => (w.radial l r).value s q) t = _
  rw [he.deriv_eq]
  simp

theorem right_derivative {t : ℝ} (h : Real.pi-t < w.ρ) (q : Label) :
    (w.radial l r).D.value t q = -r.J q.val := by
  have he : (fun s => (w.radial l r).value s q) =ᶠ[𝓝 t]
      fun s => r.K q.val + (Real.pi-s)*r.J q.val := by
    filter_upwards [lt_mem_nhds (by linarith : Real.pi-w.ρ < t)] with s hs
    exact w.right l r (by change Real.pi-w.ρ < s at hs; linarith) q
  change deriv (fun s => (w.radial l r).value s q) t = _
  rw [he.deriv_eq]
  simpa using ((((hasDerivAt_id' t).const_sub Real.pi).mul_const
    (r.J q.val)).const_add (r.K q.val)).deriv

/-- The only assumption about the atlas representative is its pullback
in the three tangential entries on the open cylinder. -/
structure Pulls (d : Data) : Prop where
  xx : ∀ t q, regular t → d.b.pull d.kBand d.b.X d.b.X t q =
    w.χ t * (l.K q.val + t*l.J q.val) +
      w.χ (Real.pi-t) * (r.K q.val + (Real.pi-t)*r.J q.val)
  tt : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.T t q = 0
  tx : ∀ t q, regular t → d.b.pull d.kBand d.b.T d.b.X t q = 0

namespace Pulls
variable {w : Width} {l r : Pole} {d : Data} (h : Pulls w l r d)

def raw : RawBand d := ⟨w.radial l r,h.xx,h.tt,h.tx⟩

theorem left_jet (q : Label) : h.raw.tensor.jet .minus q = l.J q.val :=
  w.left_derivative l r w.pos q

theorem right_jet (q : Label) : h.raw.tensor.jet .plus q = r.J q.val := by
  change -(w.radial l r).D.value Real.pi q = _
  rw [w.right_derivative l r (by linarith [w.pos]),neg_neg]

include h

end Pulls
end Width

def fromPoles {d : Data} {a : Choice} {C R : ℝ} {ζ : Label → ℝ}
    {g : Isotopy d.b (a.angles d.δ d.b ζ)} (s : Speeds g a C R)
    {w : Width} {l r : Pole} (h : w.Pulls l r d)
    (hl : ∀ q : Label, l.K q.val = s.L * d.b.clairaut q ^ 2)
    (hr : ∀ q : Label, r.K q.val = s.L * d.b.clairaut (g.G (1/s.L) q) ^ 2)
    (pl : ∀ q, PoleData .minus (g.source s.L .minus q)
      (fun t => l.J (d.b.φ t q).val))
    (pr : ∀ q, PoleData .plus (g.source s.L .plus q)
      (fun t => r.J (d.b.φ t q).val)) :
    EndJets d a C where
  ζ := ζ
  g := g
  R := R
  s := s
  r := h.raw
  left := fun q => (w.left_value l r q).trans (hl q)
  right := fun q => (w.right_value l r q).trans (hr q)
  poles := by
    intro i q
    cases i with
    | minus => simp_rw [h.left_jet]; exact pl q
    | plus => simp_rw [h.right_jet]; exact pr q

end Twisted.Schedule

/-!
# The strict-contact vector field in annulus coordinates

Coordinates are (m, λ, s) with contact form ds + (m/2) dλ.
The longitude origin absorbs the constant westward phase shift.
-/
namespace Twisted.Resonant
open Schedule BandRealization Filter Topology Set
open scoped ContDiff NNReal

abbrev Cover := ℝ × ℝ × ℝ

def H (p : Choice) (δ w : ℝ) (q : Cover) : ℝ :=
  hamiltonian (p.orient q.1) (cutoff δ |q.1| * Real.cos (w*q.2.1))
    (cutoff δ |q.1| * Real.sin (w*q.2.1)) p.ε q.1 w

def vector (p : Choice) (δ w : ℝ) (q : Cover) : Cover :=
  let du := fderiv ℝ (H p δ w) q
  (-2 * du (0,1,0), 2 * du (1,0,0), H p δ w q - q.1 * du (1,0,0))

variable {δ w : ℝ} {p : Choice}

theorem H_zero (p : Choice) (hd : 0 < δ) (w : ℝ) {q : Cover}
    (h : |q.1| ≤ δ/2 ∨ 1-δ/2 ≤ |q.1|) : H p δ w q = 0 := by
  have he := h.elim (cutoff_left hd) (cutoff_right hd)
  simp [H, he, hamiltonian, phasePrimitive_zero]

theorem H_eventually_zero (p : Choice) (hd : 0 < δ) (w : ℝ) {q : Cover}
    (h : |q.1| < δ/2 ∨ 1-δ/2 < |q.1|) :
    H p δ w =ᶠ[𝓝 q] fun _ => 0 := by
  have hh : ContinuousAt (fun x : Cover => |x.1|) q := continuous_fst.abs.continuousAt
  rcases h with h|h
  · filter_upwards [hh.eventually_lt continuousAt_const h] with y hy
    exact H_zero p hd w (Or.inl hy.le)
  · filter_upwards [continuousAt_const.eventually_lt hh h] with y hy
    exact H_zero p hd w (Or.inr hy.le)

theorem vector_zero (p : Choice) (hd : 0 < δ) (w : ℝ) {q : Cover}
    (h : |q.1| < δ/2 ∨ 1-δ/2 < |q.1|) : vector p δ w q = 0 := by
  have he := H_eventually_zero p hd w h
  simp [vector,he.eq_of_nhds,he.fderiv_eq]

theorem smooth_H (p : Choice) (hd : 0 < δ) (w : ℝ) :
    ContDiff ℝ ∞ (H p δ w) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hw : w = 0
  · subst w
    have hz : H p δ 0 = fun _ => 0 := by ext; simp [H,hamiltonian]
    rw [hz]; exact contDiffAt_const
  by_cases hm : q.1 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (H_eventually_zero p hd w
      (Or.inl (by rw [hm,abs_zero]; positivity)))
  have hor : ∀ᶠ x : Cover in 𝓝 q, p.orient x.1 = p.orient q.1 := by
    rcases lt_or_gt_of_ne hm with h|h
    · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const h] with y hy
      simp [Choice.orient,show y.1 < 0 from hy,h]
    · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt h] with y hy
      simp [Choice.orient,(show 0 < y.1 from hy).not_gt,h.not_gt]
  let f : Cover → ℝ := fun x =>
    hamiltonian (p.orient q.1) (cutoff δ |x.1| * Real.cos (w*x.2.1))
      (cutoff δ |x.1| * Real.sin (w*x.2.1)) p.ε x.1 w
  have he : H p δ w =ᶠ[𝓝 q] f := by
    filter_upwards [hor] with x hx
    unfold H f; rw [hx]
  have hc : ContDiffAt ℝ ∞ (fun x : Cover => cutoff δ |x.1|) q :=
    (cutoff_smooth δ).contDiffAt.comp q (contDiffAt_fst.abs hm)
  have hx : ContDiffAt ℝ ∞ (fun x : Cover => cutoff δ |x.1| * Real.cos (w*x.2.1)) q :=
    hc.mul (by fun_prop)
  have hy : ContDiffAt ℝ ∞ (fun x : Cover => cutoff δ |x.1| * Real.sin (w*x.2.1)) q :=
    hc.mul (by fun_prop)
  have hp : ContDiffAt ℝ ∞ (fun x : Cover => -Real.pi / (4*x.1*w)) q :=
    contDiffAt_const.div (by fun_prop) (by simp [hm,hw])
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  unfold f hamiltonian
  apply hp.mul
  unfold phasePrimitive Band.dp Band.p Band.dq
  fun_prop

theorem smooth_vector (p : Choice) (hd : 0 < δ) (w : ℝ) (n : ℕ) :
    ContDiff ℝ n (vector p δ w) := by
  have hc := smooth_H p hd w
  have h : ContDiff ℝ n (fderiv ℝ (H p δ w)) := (contDiff_infty.mp hc (n+1)).fderiv_right (by exact_mod_cast le_rfl)
  have hc' : ContDiff ℝ n (H p δ w) := contDiff_infty.mp hc n
  unfold vector
  fun_prop

theorem longitude_deriv (p : Choice) (hd : 0 < δ) (hw : 0 < w) (q : Cover)
    (hm : q.1 ≠ 0) :
    fderiv ℝ (H p δ w) q (0,1,0) =
    -Real.pi * longitude (p.angular δ q.1 (w*q.2.1)) / (4*q.1) := by
  let X := fun t => cutoff δ |q.1| * Real.cos (w*t)
  let Y := fun t => cutoff δ |q.1| * Real.sin (w*t)
  have h₀ := (hasDerivAt_id' q.2.1).const_mul w
  have hx : HasDerivAt X (-w * Y q.2.1) q.2.1 :=
    (h₀.cos.const_mul _).congr_deriv (by unfold Y; poly_close)
  have hy : HasDerivAt Y (w * X q.2.1) q.2.1 :=
    (h₀.sin.const_mul _).congr_deriv (by unfold X; poly_close)
  have hg : HasDerivAt (fun t => (q.1,t,q.2.2)) (0,1,0) q.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hH := (smooth_H p hd w).differentiable (by simp) q
  exact (hH.hasFDerivAt.comp_hasDerivAt_of_eq q.2.1 hg rfl).unique
    (hamiltonian_deriv (p.orient q.1) p.ε hw.ne' hm hx hy)

theorem vector_level (p : Choice) (hd : 0 < δ) (hw : 0 < w) (q : Cover) :
    2 * q.1 * (vector p δ w q).1 =
    Real.pi * longitude (p.angular δ q.1 (w*q.2.1)) := by
  by_cases hm : q.1 = 0
  · have hz := cutoff_left (m := 0) hd (by linarith)
    simp [hm,longitude,Choice.angular,hz,Band.transfer,Band.p,Band.dp,Band.dq]
  simp only [vector,longitude_deriv p hd hw q hm]
  field_simp
  poly_close

theorem Flow.level (F : Flow (vector p δ w)) (hd : 0 < δ) (hw : 0 < w)
    (q : Cover) (t : ℝ) :
    HasDerivAt (fun u => (F.G u q).1^2)
      (Real.pi * longitude (p.angular δ (F.G t q).1 (w*(F.G t q).2.1))) t := by
  have he : HasDerivAt (fun u => (F.G u q).1) (vector p δ w (F.G t q)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (F.ode q t)
  apply (he.pow 2).congr_deriv
  simpa using vector_level p hd hw (F.G t q)

theorem H_translate (p : Choice) (δ w : ℝ) (d : Cover) (hm : d.1 = 0)
    (hc : Real.cos (w*d.2.1) = 1) (hs : Real.sin (w*d.2.1) = 0) (q : Cover) :
    H p δ w (q+d) = H p δ w q := by simp [H,mul_add,hm,Real.cos_add,Real.sin_add,hc,hs]

private theorem df_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cover → E} (d : Cover) (h : ∀ q, f (q+d) = f q) (q : Cover) :
    fderiv ℝ f (q+d) = fderiv ℝ f q := by
  rw [← fderiv_comp_add_right,show (fun q => f (q+d)) = f from funext h]

theorem vector_translate (p : Choice) (δ w : ℝ) (d : Cover) (hm : d.1 = 0)
    (hc : Real.cos (w*d.2.1) = 1) (hs : Real.sin (w*d.2.1) = 0) (q : Cover) :
    vector p δ w (q+d) = vector p δ w q := by
  have h := H_translate p δ w d hm hc hs
  simp only [vector,df_translate d h,h,Prod.fst_add,hm,add_zero]

private theorem bound_periodic {E : Type*} [NormedAddCommGroup E]
    (hw : 0 < w) {f : Cover → E} (hc : Continuous f)
    (hs : ∀ x : Cover, 1 < |x.1| → f x = 0)
    (ht : ∀ d : Cover, d.1 = 0 → Real.cos (w*d.2.1) = 1 →
      Real.sin (w*d.2.1) = 0 → ∀ q, f (q+d) = f q) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C := by
  let T := 2*Real.pi/w
  have hT : 0 < T := by unfold T; positivity
  have hcpt : IsCompact (Icc (-1:ℝ) 1 ×ˢ (Icc (0:ℝ) T ×ˢ ({0}:Set ℝ))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  obtain ⟨C,hC⟩ := hcpt.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨|C|,abs_nonneg _⟩,?_⟩
  intro q
  by_cases h : 1 < |q.1|
  · rw [hs q h,norm_zero]; exact abs_nonneg _
  have ha : w*T = 2*Real.pi := by unfold T; field_simp
  have hp : Function.Periodic (fun t => f (q.1,t,0)) T := by
    intro t
    simpa using ht (0,T,0) rfl (by simp [ha]) (by simp [ha]) (q.1,t,0)
  have hz : f q = f (q.1,q.2.1,0) := by
    simpa using ht (0,0,q.2.2) rfl (by simp) (by simp) (q.1,q.2.1,0)
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico hT q.2.1 0
  rw [zero_add] at hy
  rw [hz,he]
  exact (hC (q.1,y,0) ⟨abs_le.mp (le_of_not_gt h),⟨hy.1,hy.2.le⟩,rfl⟩).trans (le_abs_self _)

theorem contact_flow (p : Choice) (hd : 0 < δ) (hw : 0 < w) :
    Nonempty (Flow (vector p δ w)) := by
  have hc := smooth_vector p hd w 1
  have ht := vector_translate p δ w
  have hv (x : Cover) (h : 1 < |x.1|) : vector p δ w x = 0 :=
    vector_zero p hd w (Or.inr (by linarith))
  have hdv (x : Cover) (h : 1 < |x.1|) : fderiv ℝ (vector p δ w) x = 0 := by
    have he : vector p δ w =ᶠ[𝓝 x] fun _ => 0 := by
      have hh : ContinuousAt (fun x : Cover => |x.1|) x := continuous_fst.abs.continuousAt
      filter_upwards [continuousAt_const.eventually_lt hh h] with y hy
      exact hv y hy
    rw [he.fderiv_eq]; simp
  obtain ⟨B,hB⟩ := bound_periodic hw hc.continuous hv ht
  obtain ⟨K,hK⟩ := bound_periodic hw (hc.continuous_fderiv le_rfl) hdv
    (fun d hm hcos hsin => df_translate d (ht d hm hcos hsin))
  exact Flow.exists_flow (lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable le_rfl)
    (C := K) hK) hB

end Twisted.Resonant

namespace Twisted.Resonant
open Schedule

theorem Flow.sign {δ : ℝ} {v : Cover → Cover} (F : Flow v) (hd : 0 < δ)
    (hs : ∀ z : Cover, ¬active δ z.1 → v z = 0) (t : ℝ) (z : Cover) (hz : z.1 ≠ 0) :
    0 < (F.G t z).1 * z.1 := by
  have hc : Continuous (fun u => (F.G u z).1 * z.1) :=
    (F.joint.comp (continuous_const.prodMk continuous_id)).fst.mul continuous_const
  by_contra! h
  obtain ⟨s,hzero⟩ := intermediate_value_univ t 0 hc
    (show (0:ℝ) ∈ Set.Icc ((F.G t z).1 * z.1) ((F.G 0 z).1 * z.1) from
      ⟨h,by rw [F.start]; exact mul_self_nonneg _⟩)
  have he : (F.G s z).1 = 0 := (mul_eq_zero.mp hzero).resolve_right hz
  have hv := hs (F.G s z) (fun ha => by have h := ha.1; rw [he,abs_zero] at h; linarith)
  have hf := F.stationary hv (-s)
  rw [← F.add,neg_add_cancel,F.start] at hf
  exact hz ((congrArg Prod.fst hf).trans he)

end Twisted.Resonant

/-! The concrete contact Hamiltonian, its descended isotopy, and simultaneous
selection of gluing time and moment bounds. -/
namespace Twisted.Schedule
open BandRealization Filter Topology Resonant

namespace Annulus
variable {b : Cylinder} {δ ω : ℝ} (c : Annulus b δ ω)
  (p : Choice) (hw : 0 < ω)

include c hw in
theorem contact_generator (F : Flow (vector p δ ω)) :
    Generator p δ ω (vector p δ ω) F := by
  have hs (z : Coord) (h : ¬active δ z.1) : vector p δ ω z = 0 := by
    apply vector_zero p c.pos
    by_cases h₀ : δ/2 ≤ |z.1|
    · exact Or.inr (lt_of_not_ge (fun hu => h ⟨h₀,hu⟩))
    · exact Or.inl (lt_of_not_ge h₀)
  exact ⟨(smooth_vector p c.pos ω 0).continuous,hs,
    fun z hz t => F.sign c.pos hs t z hz,
    fun d hd => vector_translate p δ ω d hd.1 hd.2.1 hd.2.2,F.level c.pos hw⟩

def flow (c : Annulus b δ ω) (p : Choice) (hw : 0 < ω) : Flow (vector p δ ω) :=
  Classical.choice (contact_flow p c.pos hw)

def contact (c : Annulus b δ ω) (p : Choice) (hw : 0 < ω) :
    Isotopy b (p.angles δ b c.phase) :=
  c.isotopy (c.contact_generator p hw (c.flow p hw))

theorem uniform_time {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, dist ((c.contact p hw).G t q) q < ε := by
  apply eventually_all_labels
  intro q
  have hg : Continuous (fun x : ℝ × Label => dist ((c.contact p hw).G x.1 x.2) x.2) :=
    (c.joint (c.contact_generator p hw (c.flow p hw))).dist continuous_snd
  have h : dist ((c.contact p hw).G 0 q) q < ε := by
    rw [(c.contact p hw).start,dist_self]
    exact he
  rw [← nhds_prod_eq]
  exact (hg.continuousAt (x := (0,q))).eventually (gt_mem_nhds h)

theorem scheduled (C R : ℝ) {ε : ℝ} (he : 0 < ε)
    {Q : ℝ → Prop} (hQ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Q t) :
    ∃ R' : ℝ, ∃ s : Speeds (c.contact p hw) p C R',
      R < s.L ∧ Q (1/s.L) ∧ ∀ q, dist ((c.contact p hw).G (1/s.L) q) q < ε := by
  have ht : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (hQ.and (c.uniform_time p hw he)))
  obtain ⟨s⟩ := c.select (c.contact_generator p hw (c.flow p hw)) C (max R B)
  have hh := hB s.L ((le_max_right _ _).trans s.large.le)
  exact ⟨max R B,s,lt_of_le_of_lt (le_max_left _ _) s.large,
    hh.1 (one_div_pos.mpr s.positive),hh.2⟩

end Annulus
end Twisted.Schedule

/-! A global smooth parametric time change. The parameter may include the
deformation size, so smoothness holds through the round limit. -/
set_option linter.unusedSectionVars false
namespace Twisted.Glide
open Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def elapsed (f : ℝ × E → ℝ) (u : ℝ) (x : E) := ∫ s in (0:ℝ)..u, f (s,x)

theorem elapsed_smooth {f : ℝ × E → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × E => elapsed f p.1 p.2) := by
  let F := fun p : ℝ × ℝ × E => f (p.1 * p.2.1,p.2.2) * p.2.1
  have hF (k : ℕ) : ContDiff ℝ k F :=
    ((h k).comp ((contDiff_fst.mul contDiff_snd.fst).prodMk contDiff_snd.snd)).mul contDiff_snd.fst
  convert smooth_label_integral 0 1 n hF using 1
  funext p
  have hc : Continuous (fun s => f (s,p.2)) :=
    (h 0).continuous.comp (Continuous.prodMk_left p.2)
  simpa [F,elapsed,Function.comp_def] using
    (intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
      (f:=fun s : ℝ => s*p.1) (f':=fun _ => p.1)
      (fun s _ => by simpa using (hasDerivAt_id' s).mul_const p.1)
      continuousOn_const hc).symm

theorem elapsed_deriv {f : ℝ × E → ℝ} (h : Continuous f) (u : ℝ) (x : E) :
    HasDerivAt (fun s => elapsed f s x) (f (u,x)) u := by
  have hc : Continuous (fun s => f (s,x)) := h.comp (Continuous.prodMk_left x)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

structure Clock (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  rate : ℝ × V → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n rate
  lower : ∀ p, 1 ≤ rate p

namespace Clock
variable (c : Clock E)
def time := elapsed c.rate

@[simp] theorem zero (x : E) : c.time 0 x = 0 := by simp [time, elapsed]

theorem derivTime (u : ℝ) (x : E) :
    HasDerivAt (fun s => c.time s x) (c.rate (u,x)) u :=
  elapsed_deriv (c.smooth 0).continuous u x

theorem increasing (x : E) : StrictMono (fun u => c.time u x) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(c.derivTime t x).deriv]
  exact lt_of_lt_of_le zero_lt_one (c.lower _)

theorem onto (t : ℝ) (x : E) : ∃ u, c.time u x = t := by
  have h (s : ℝ) := (c.derivTime s x).sub (hasDerivAt_id' s)
  have hm : Monotone (fun s => c.time s x - s) := by
    apply monotone_of_deriv_nonneg (fun s => (h s).differentiableAt)
    intro s
    rw [(h s).deriv]
    exact sub_nonneg.mpr (c.lower _)
  have hc : Continuous (fun s => c.time s x) := continuous_iff_continuousAt.mpr
    fun s => (c.derivTime s x).continuousAt
  rcases le_total 0 t with h0 | h0
  · obtain ⟨u,_,hu⟩ := intermediate_value_Icc h0 hc.continuousOn (show
      t ∈ Icc (c.time 0 x) (c.time t x) from
      ⟨by simpa using h0, by simpa [sub_nonneg] using hm h0⟩)
    exact ⟨u,hu⟩
  · obtain ⟨u,_,hu⟩ := intermediate_value_Icc h0 hc.continuousOn (show
      t ∈ Icc (c.time t x) (c.time 0 x) from
      ⟨by simpa [sub_nonpos] using hm h0, by simpa using h0⟩)
    exact ⟨u,hu⟩

def read (t : ℝ) (x : E) : ℝ := (c.onto t x).choose

@[simp] theorem time_read (t : ℝ) (x : E) : c.time (c.read t x) x = t :=
  (c.onto t x).choose_spec

@[simp] theorem read_time (u : ℝ) (x : E) : c.read (c.time u x) x = u :=
  (c.increasing x).injective (c.time_read _ _)

@[simp] theorem read_zero (x : E) : c.read 0 x = 0 := by simpa using c.read_time 0 x

def map (p : ℝ × E) := (c.time p.1 p.2,p.2)
def inv (p : ℝ × E) := (c.read p.1 p.2,p.2)
theorem map_smooth (n : ℕ) : ContDiff ℝ n c.map :=
  (elapsed_smooth c.smooth n).prodMk contDiff_snd

theorem left_inv (p : ℝ × E) : c.inv (c.map p) = p := by simp [inv,map]
theorem right_inv (p : ℝ × E) : c.map (c.inv p) = p := by simp [inv,map]

theorem nonsingular (p : ℝ × E) :
    ∃ L : (ℝ × E) ≃L[ℝ] (ℝ × E), HasFDerivAt c.map (L : (ℝ × E) →L[ℝ] (ℝ × E)) p := by
  have hf := ((c.map_smooth 1).differentiable (by simp) p).hasFDerivAt
  let D := fderiv ℝ c.map p
  have hs : (ContinuousLinearMap.snd ℝ ℝ E).comp D = ContinuousLinearMap.snd ℝ ℝ E :=
    hf.snd.unique hasFDerivAt_snd
  have ht : D (1,0) = (c.rate p,0) :=
    ((show HasFDerivAt c.map D (p.1,p.2) from hf).comp_hasDerivAt (l := c.map) (l' := D) (f := fun r => (r,p.2)) p.1 ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).unique
      ((c.derivTime p.1 p.2).prodMk (hasDerivAt_const p.1 p.2))
  have hi : LinearMap.ker D.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨r,x⟩ h
    change D (r,x) = 0 at h
    have hx : (D (r,x)).2 = x := DFunLike.congr_fun hs (r,x)
    rw [h] at hx
    change (0 : E) = x at hx
    subst x
    rw [show (r,(0:E)) = r • ((1:ℝ),(0:E)) by simp, map_smul, ht] at h
    have hr : r * c.rate p = 0 := congrArg Prod.fst h
    have hh := (mul_eq_zero.mp hr).resolve_right (ne_of_gt (lt_of_lt_of_le zero_lt_one (c.lower _)))
    simp [hh]
  have hu := (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp hi)
  exact ⟨ContinuousLinearEquiv.ofBijective D hi (LinearMap.range_eq_top.mpr hu), hf⟩

theorem inv_smooth (n : ℕ) : ContDiff ℝ n c.inv := by
  rw [contDiff_iff_contDiffAt]
  intro y
  suffices ∀ p, ContDiffAt ℝ (↑(n+1:ℕ)) c.inv (c.map p) by
    exact ((c.right_inv y) ▸ this (c.inv y) : ContDiffAt ℝ (↑(n+1:ℕ)) c.inv y).of_le
      (by exact_mod_cast Nat.le_succ n)
  intro p
  obtain ⟨D,hD⟩ := c.nonsingular p
  have h := (c.map_smooth (n+1)).contDiffAt (x:=p)
  have hn : (1 : WithTop ℕ∞) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  apply (h.to_localInverse hD hn).congr_of_eventuallyEq
  filter_upwards [(h.hasStrictFDerivAt' hD hn).eventually_right_inverse] with z hz
  exact (congrArg c.inv hz).symm.trans (c.left_inv _)

theorem read_smooth (n : ℕ) : ContDiff ℝ n (fun p : ℝ × E => c.read p.1 p.2) :=
  (c.inv_smooth n).fst

end Clock
end Twisted.Glide

import FamBudgetFamily

/-! The two-sided cutoff construction in formula (2). A single profile gives
the prescribed endpoint values, the inward jets, and zero linear term on the
open central interval and the two small collars. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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

theorem center {t : ℝ} (h : 2*w.ρ ≤ t) (ht : 2*w.ρ ≤ Real.pi-t) (q : Label) :
    (w.radial l r).value t q = 0 := by
  simp [SmoothField.value,radial,w.far h,w.far ht]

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

theorem flat_ends {t : ℝ} (ht : regular t) (he : t < w.ρ ∨ Real.pi-t < w.ρ)
    (q : Label) : d.band t q = 0 := by
  rw [h.raw.regular_band ht]
  change -(deriv (fun s => (w.radial l r).D.value s q) t) / 2 = 0
  rcases he with hl | hr
  · have heq : (fun s => (w.radial l r).D.value s q) =ᶠ[𝓝 t] fun _ => l.J q.val := by
      filter_upwards [gt_mem_nhds hl] with s hs
      exact w.left_derivative l r hs q
    rw [heq.deriv_eq]
    simp
  · have heq : (fun s => (w.radial l r).D.value s q) =ᶠ[𝓝 t] fun _ => -r.J q.val := by
      filter_upwards [lt_mem_nhds (by linarith : Real.pi-w.ρ < t)] with s hs
      exact w.right_derivative l r (by change Real.pi-w.ρ < s at hs; linarith) q
    rw [heq.deriv_eq]
    simp

theorem flat_center {t : ℝ} (ht : regular t) (hl : 2*w.ρ < t) (hr : 2*w.ρ < Real.pi-t)
    (q : Label) : d.band t q = 0 := by
  have heq : (fun s => (w.radial l r).value s q) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hl (by linarith : t < Real.pi-2*w.ρ)] with s hs
    exact w.center l r hs.1.le (by linarith [hs.2]) q
  rw [h.raw.regular_band ht]
  change -(deriv (deriv (fun s => (w.radial l r).value s q)) t) / 2 = 0
  rw [heq.deriv.deriv_eq]
  simp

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

import FamReturnCartesian

/-! Evaluation on the radial and flowing tangent vectors. The final
    angle can depend on the spin label and need not have finite weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace Twisted.Glide.Lift
open End8 Pole Atlas Hopf AngularCharts Kernel9 Filter Topology Return7

theorem ambient_path {s t : ℝ} {q : Label} {v : ℝ × Atlas.X} {w : Atlas.X}
    {τ : ℝ → ℝ} {σ : ℝ → Label}
    (ht : regular t) (hτ : τ s = t) (hσ : σ s = q)
    (h : HasDerivAt (fun u => (τ u,(σ u).val)) v s)
    (hd : HasDerivAt (fun u => parameter (chart q) (τ u,(σ u).val)) w s) :
    fderiv ℝ (ambientCoords (chart q)) (point (ρ t) q) w = v := by
  let c := chart q
  let x := point (ρ t) q
  have hw : Atlas.w x ≠ 0 := point_nonzero (ρ_pos ht) q
  have he : ambientCoords c x = (t,q.val) := ambient_recover ht (.refl _ _)
  have hu : parameter c (τ s,(σ s).val) = x := by
    rw [hτ,hσ,← he]; exact parameter_ambientCoords c hw
  have hD : HasFDerivAt (ambientCoords c) (fderiv ℝ (ambientCoords c) x)
      (parameter c (τ s,(σ s).val)) := by
    rw [hu]
    exact ((coord_smooth c hw).differentiableAt (by simp)).hasFDerivAt
  have hn : primary c.1 (σ s).val ≠ 0 := by
    rw [hσ,← show labelValue c x = q.val from congrArg Prod.snd he]
    exact primary_ne c hw
  have h₁ := ((primary_smooth c.1).continuous.continuousAt.comp
    h.continuousAt.snd).eventually_ne hn
  have hs : regular (τ s) := hτ.symm ▸ ht
  apply HasDerivAt.unique _ h
  apply (hD.comp_hasDerivAt s hd).congr_of_eventuallyEq
  filter_upwards [h.continuousAt.fst.eventually (Ioo_mem_nhds hs.1 hs.2),h₁] with u hu' hn'
  exact (ambient_recover (q:=σ u) hu' (parameter_rep (c:=c) hu' hn')).symm

theorem turn_observe {T : Label → Pole.Tensor} {f : Label → ℝ}
    (evalT : ∀ q, T q axis axis axis = f q)
    (equivT : ∀ u q n x y, T (spinI u q) n x y =
      T q (Pole.rotate u n) (Pole.rotate (2*u) x) (Pole.rotate (2*u) y))
    (q : Label) (θ : ℝ) :
    T (spinI (-θ) q) axis (Pole.rotate (-(2*(-θ))) axis) (Pole.rotate (-(2*(-θ))) axis) =
      Real.cos θ * f q - Real.sin θ * f (spinI (Real.pi/2) q) := by
  have ht : Pole.rotate (-θ) axis = Real.cos θ • axis + Real.sin θ • perp := by
    funext i; fin_cases i <;> simp [Pole.rotate,axis,perp]
  have hp : Pole.rotate (Real.pi/2) axis = -perp := by
    funext i; fin_cases i <;> simp [Pole.rotate,axis,perp]
  have hπ : Pole.rotate (2*(Real.pi/2)) axis = -axis := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    funext i; fin_cases i <;> simp [Pole.rotate,axis]
  rw [equivT,rotate_add,add_neg_cancel,rotate_zero,← evalT,← evalT,equivT,hp,hπ,ht]
  simp [sub_eq_add_neg]

variable {a p : ℝ} (ha : 0 < a) {A : ℝ → Label ≃ Label}
    (hf : SmoothForward A) (hi : SmoothInverse A)

local notation "B" => Glide.cylinder ha p hf hi

/-- A fixed physical label on a radial interval. -/
theorem angular_T {t : ℝ} (ht : regular t) (q : Label)
    (h : ∀ᶠ s in 𝓝 t, A s q = A t q) :
    angular a p ((B).chart t q) ((B).point t q) ((B).T t q) = 0 := by
  have hd : HasDerivAt (fun s => (s,(A s q).val)) ((1:ℝ),(0:Atlas.X)) t := by
    apply ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (A t q).val)).congr_of_eventuallyEq
    filter_upwards [h] with s hs; rw [hs]
  have he := ambient_path (τ:=id) (σ:=fun s => A s q) ht rfl rfl hd
    (velocities ha p hf hi t q ht).1
  change warp a p (labelValue _ _) (Core.tangent _ (fderiv ℝ (ambientCoords
    (chart (A t q))) (point (ρ t) (A t q)) ((B).T t q)).2) = 0
  rw [he]
  simp [Core.tangent,σ₃,σ₂,warp]

theorem angular_X {t : ℝ} (ht : regular t) {q r : Label} {θ : ℝ}
    (h : ∀ s, A t (flow a p s q) = spinI (-θ) (flow a p s r)) :
    angular a p ((B).chart t q) ((B).point t q) ((B).X t q) =
      Pole.rotate (-(2*(-θ))) axis := by
  have hd : HasDerivAt (fun s => (t,(A t (flow a p s q)).val))
      ((0:ℝ),rotateI (-θ) (field a p r.val)) 0 := by
    simp only [h]
    exact (hasDerivAt_const (0:ℝ) t).prodMk (rotateI_deriv (flow_deriv ha p r) _)
  have he := ambient_path (τ:=fun _ => t) (σ:=fun s => A t (flow a p s q))
    ht rfl (congrArg (A t) (start _ _ _)) hd (velocities ha p hf hi t q ht).2
  have he' : labelValue (chart (A t q)) (point (ρ t) (A t q)) =
      rotateI (-θ) r.val := by
    have h0 := h 0
    rw [start,start] at h0
    exact (congrArg Prod.snd (ambient_recover (q := A t q) ht (.refl _ _))).trans
      (congrArg Subtype.val h0)
  change warp a p (labelValue (chart (A t q)) (point (ρ t) (A t q)))
    (Core.tangent (labelValue (chart (A t q)) (point (ρ t) (A t q)))
      (fderiv ℝ (ambientCoords (chart (A t q))) (point (ρ t) (A t q)) ((B).X t q)).2) = _
  rw [he,he',tangent_rotateI,warp_frame,warp_field ha]

end Twisted.Glide.Lift

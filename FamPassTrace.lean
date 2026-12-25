import FamPassRadial

/-! Read directional derivatives of cylinder fields from ambient jets.
The derivative of the moving frame is included in the fourth component. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Pass
open Return7.Jets Geo Geo.Koszul Kernel9 Filter Topology
open scoped ContDiff

abbrev Domain := ℝ × Atlas.X

def velocity (i : Idx) (x : Domain) : Domain :=
  ![(1,0),(0,Hopf.generator x.2),(0,End8.generatorI x.2),(0,Gauge9.generatorJ x.2)] i

theorem velocity_smooth (i : Idx) : ContDiff ℝ 2 (velocity i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk ((Hopf.generator_smooth 2).comp contDiff_snd)
  · apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [End8.generatorI] <;> fun_prop
  · apply contDiff_const.prodMk
    apply contDiff_pi.mpr
    intro j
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
  intro t ht q
  exact frameVelocity_dir ht q i hu (hs _) (fun s r hr => h s hr r)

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
end

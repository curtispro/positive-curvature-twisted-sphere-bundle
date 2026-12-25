import GeoConnection
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.Geo.Koszul
open Filter Topology
variable {t : ℝ} (ht : regular t) (q : Label)

/-- To differentiate a raised coefficient, solve the differentiated
    linear system g Γ′ = (g Γ)′ − g′ Γ. -/
def raisedDir (g : Form) (i j l : Idx) : PointVec :=
  (atMat ht q g)⁻¹.mulVec (fun k => atR ht q (dir i (first g j l k)) -
    ∑ m, atR ht q (dir i (g k m)) * raised ht q g j l m)

theorem lower_raisedDir {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    lower ht q g (raisedDir ht q g i j l) k =
      atR ht q (dir i (first g j l k)) -
      ∑ m, atR ht q (dir i (g k m)) * raised ht q g j l m := by
  unfold lower raisedDir
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

/-- This derivative is independent of which smooth path represents the
    specified first derivatives of the metric and the lower symbols. -/
theorem raisedDir_derivative {g : Form} (hd : (atMat ht q g).det ≠ 0) (i j l : Idx)
    {x : ℝ} {A : ℝ → Matrix Idx Idx ℝ} {v : ℝ → PointVec}
    (hA : A x = atMat ht q g) (hv : ∀ k, v x k = atR ht q (first g j l k))
    (hs : ∀ k m, ContDiffAt ℝ 1 (fun s => A s k m) x)
    (hA' : ∀ k m, HasDerivAt (fun s => A s k m) (atR ht q (dir i (g k m))) x)
    (hv' : ∀ k, HasDerivAt (fun s => v s k) (atR ht q (dir i (first g j l k))) x)
    (k : Idx) :
    HasDerivAt (fun s => (A s)⁻¹.mulVec (v s) k) (raisedDir ht q g i j l k) x := by
  let w := fun s => (A s)⁻¹.mulVec (v s)
  have hx : (A x).det ≠ 0 := hA.symm ▸ hd
  have he : w x = raised ht q g j l := by
    unfold w raised
    rw [hA,show v x = fun m => atR ht q (first g j l m) from funext hv]
  have hm : ContDiffAt ℝ 1 (fun s => (A s).det) x := by
    simp only [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.mul contDiffAt_const
    apply contDiffAt_prod
    exact fun m _ => hs (σ m) m
  have hw : ∀ a, DifferentiableAt ℝ (fun s => w s a) x := by
    intro a
    unfold w Matrix.mulVec dotProduct
    apply DifferentiableAt.fun_sum
    intro m _
    exact ((Atlas.inverse_contDiffAt (n:=1) hs hx a m).differentiableAt (by simp)).mul
      (hv' m).differentiableAt
  let d := fun a => deriv (fun s => w s a) x
  have hdw : d = raisedDir ht q g i j l := by
    apply lower_injective ht q hd
    funext a
    rw [lower_raisedDir ht q hd]
    have H : HasDerivAt (fun s => ∑ m, A s a m * w s m)
        (∑ m, (atR ht q (dir i (g a m)) * w x m + A x a m * d m)) x := by
      apply HasDerivAt.fun_sum
      exact fun m _ => (hA' a m).fun_mul (hw m).hasDerivAt
    have H' : (fun s => ∑ m, A s a m * w s m) =ᶠ[𝓝 x] (fun s => v s a) := by
      filter_upwards [hm.continuousAt.eventually (isOpen_ne.mem_nhds hx)] with s h
      change (A s).mulVec ((A s)⁻¹.mulVec (v s)) a = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
        Matrix.one_mulVec]
    have e := (H.congr_of_eventuallyEq H'.symm).unique (hv' a)
    rw [Finset.sum_add_distrib,hA,he] at e
    exact eq_sub_of_add_eq' e
  rw [← hdw]
  exact (hw k).hasDerivAt


def nested (g : Form) (i j l : Idx) : PointVec :=
  raisedDir ht q g i j l + ∑ m, raised ht q g j l m • raised ht q g i m

/-- R(eᵢ,eⱼ)eₗ computed by iterated covariant derivatives in the moving frame. -/
def connectionCurvature (g : Form) (i j l : Idx) : PointVec :=
  nested ht q g i j l - nested ht q g j i l -
    ∑ m, structureCoeff i j m • raised ht q g m l

theorem metricPair_swap {g : Form} (hg : ∀ i j, g i j = g j i) (u v : PointVec) :
    metricPair ht q g u v = metricPair ht q g v u := by
  simp only [metricPair,lower,Matrix.mulVec,dotProduct,atMat,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hg i j]
  ring

theorem lower_nested {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j l k : Idx) :
    lower ht q g (nested ht q g i j l) k =
      atR ht q (dir i (first g j l k)) -
      metricPair ht q g (raised ht q g j l) (raised ht q g i k) := by
  rw [metricPair_swap ht q hg]
  have h : lower ht q g (nested ht q g i j l) k =
      lower ht q g (raisedDir ht q g i j l) k +
      ∑ m, raised ht q g j l m * lower ht q g (raised ht q g i m) k := by
    simp only [lower,nested,Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_smul,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,lower_raisedDir ht q hd,metricPair,dotProduct,show ∀ x y z : ℝ, x - y + z = x - (y - z) by intros; ring,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [← raised_metric ht q hg hd i k m]
  ring


theorem lower_curvature {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) (i j k l : Idx) :
    lower ht q g (connectionCurvature ht q g i j l) k = curvature ht q g i j k l := by
  have h : lower ht q g (connectionCurvature ht q g i j l) k =
      lower ht q g (nested ht q g i j l) k - lower ht q g (nested ht q g j i l) k -
      ∑ m, structureCoeff i j m * lower ht q g (raised ht q g m l) k := by
    simp only [lower,connectionCurvature,Matrix.mulVec_sub,Matrix.mulVec_sum,Matrix.mulVec_smul,
      Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h,lower_nested ht q hg hd,lower_nested ht q hg hd,
    ← firstCurvature_eq ht q hd,firstCurvature]
  ring


def IsLeviCivita (g : Form) (C : Idx → Idx → PointVec) : Prop :=
  (∀ i j, C i j - C j i = structureCoeff i j) ∧
  (∀ i j k, lower ht q g (C i j) k + lower ht q g (C i k) j = atR ht q (dir i (g j k)))

theorem raised_leviCivita {g : Form} (hg : ∀ i j, g i j = g j i)
    (hd : (atMat ht q g).det ≠ 0) :
    IsLeviCivita ht q g (raised ht q g) :=
  ⟨raised_torsion ht q hg hd, raised_metric ht q hg hd⟩

theorem leviCivita_unique {g : Form} (hd : (atMat ht q g).det ≠ 0)
    {p r : Idx → Idx → PointVec}
    (hp : IsLeviCivita ht q g p) (hr : IsLeviCivita ht q g r) : p = r := by
  have h (i j k : Idx) : lower ht q g (p i j) k - lower ht q g (p j i) k =
      lower ht q g (r i j) k - lower ht q g (r j i) k := by
    simpa only [lower,Matrix.mulVec_sub,Pi.sub_apply] using
      congrArg (fun v => lower ht q g v k) ((hp.1 i j).trans (hr.1 i j).symm)
  funext i j
  apply lower_injective ht q hd
  funext k
  linarith only [h i j k,h i k j,h j k i,
    hp.2 i j k,hp.2 j i k,hp.2 k i j, hr.2 i j k,hr.2 j i k,hr.2 k i j]


/-- The actual regular family has the unique Levi-Civita symbols above.
    The neighborhood in the parameter can depend on the orbit point. -/
theorem physical_connection (δ : ℝ) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      let g := family (variation (physical δ) normalBlock) s
      (atMat ht q g).PosDef ∧
      (∀ C, IsLeviCivita ht q g C ↔ C = raised ht q g) ∧
      (∀ i j k, lower ht q g (raised ht q g i j) k = atR ht q (gamma g i j k) / 2) ∧
      (∀ i j k l, lower ht q g (connectionCurvature ht q g i j l) k =
        curvature ht q g i j k l) := by
  filter_upwards [family_posDef ht q (physical δ) normalBlock] with s hs
  let g := family (variation (physical δ) normalBlock) s
  have hg : ∀ i j, g i j = g j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : (atMat ht q g).det ≠ 0 := hs.det_pos.ne'
  have hc := raised_leviCivita ht q hg hd
  refine ⟨hs,fun C => ⟨fun h => leviCivita_unique ht q hd h hc,?_⟩,?_,
    lower_curvature ht q hg hd⟩
  · rintro rfl
    exact hc
  · intro i j k
    exact (lower_raised ht q hd i j k).trans (first_at ht q g i j k)

end Twisted.Geo.Koszul
end


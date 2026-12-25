import FamCoreRowSmooth
/- Express the inverse metric in terms of its orthonormal inverse coframe.
   This gives a nonsingular formula even away from the selected parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


abbrev Axes := I4 → X
def axes (A : X →ₗ[ℝ] X) : Axes := fun i => A (Atlas.e i)
def contr (v : Axes) : Atlas.Tensor := fun _ _ i j => ∑ k, v k i * v k j

lemma dual_inverse {g : Atlas.Tensor} {c : Chart} {x : X} {a p : ℝ} {A : X →ₗ[ℝ] X}
    (ha : Dual g a p c x A)
    (hm : ∀ u v, PureTrace.dot (coreBasis a p c x u) (coreBasis a p c x v) = eval g c x u v) :
    inverseField g c x = contr (axes A) c x := by
  let B := coreBasis a p c x
  have hi : Function.Injective B := Function.LeftInverse.injective ha.left
  have hr (v : X) : B (A v) = v := by
    obtain ⟨w,rfl⟩ := LinearMap.injective_iff_surjective.mp hi v
    rw [ha.left]
  have hdot (i k : I4) : (∑ j, g c x i j * axes A k j) = B (Atlas.e i) k := by
    have he := hm (Atlas.e i) (axes A k)
    rw [show coreBasis a p c x (axes A k) = Atlas.e k from hr (Atlas.e k)] at he
    have h (v : X) : PureTrace.dot v (Atlas.e k)=v k := by
      fin_cases k <;> simp [PureTrace.dot,Atlas.e]
    rw [h] at he
    simpa [eval,Atlas.e,mul_ite] using he.symm
  have hM : matrixAt g c x * matrixAt (contr (axes A)) c x = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k, g c x i k * (∑ l, axes A l k * axes A l j)) = _
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hdot]
    have he : ∑ l, B (Atlas.e i) l • Atlas.e l = B (Atlas.e i) := by
      ext; simp [Finset.sum_apply,Atlas.e]
    have hv := congrArg (fun w => A w j) he
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
    rw [ha.left] at hv
    exact hv
  have hi := Matrix.inv_eq_right_inv hM
  exact funext fun i => funext fun j => congrArg (fun M : Matrix I4 I4 ℝ => M i j) hi

def pencil (a p s : ℝ) := family (conn a p) (tang a p) 0 s

def cross (a : ℝ) (c : Chart) (t : Param × Axes) : Four :=
  fun i j k l =>
    (curvature (pencil a t.1.1 1) (contr t.2) c t.1.2 i j k l -
     curvature (pencil a t.1.1 (-1)) (contr t.2) c t.1.2 i j k l) / 2

def entries (a : ℝ) (c : Chart) (t : Param × Axes) (i j : Six) :=
  quad (cross a c t) (t.2 (lead i)) (t.2 (tail i)) (t.2 (lead j)) (t.2 (tail j))

lemma pencil_jets {g h : Atlas.Tensor} {a p : ℝ} {c : Chart} {x : X} (ha : 0 < a)
    (d : Parity g h c x) (hg : Jets g (conn a p) c x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = Lift.tangential a p c y i j) (s : ℝ) :
    Jets (family g h 0 s) (pencil a p s) c x := by
  intro i j
  have hs : ContDiff ℝ ∞ (fun y => tang a p c y i j) :=
    (tang_joint ha c i j).comp (f:=fun y => (p,y)) (contDiff_const.prodMk contDiff_id)
  have ht : JetEq x (fun y => h c y i j) (fun y => tang a p c y i j) := by
    refine (JetEq.refl x hs).congr (contDiff_infty.mpr (d.variation.smooth c i j)) ?_
    filter_upwards [he,tang_germ a p c d.core] with y hy hz
    rw [hy,hz]
  exact ((hg i j).add ((JetEq.refl x (contDiff_const (c:=s))).mul ht)).add
    (JetEq.refl x (contDiff_const (c:=s^2*0)))

lemma entries_eq {g h : Atlas.Tensor} {a p : ℝ} {c : Chart} {x : X} {A : X →ₗ[ℝ] X}
    (ha : 0 < a) (d : Parity g h c x) (hg : Jets g (conn a p) c x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, h c y i j = Lift.tangential a p c y i j)
    (hu : Dual g a p c x A)
    (hm : ∀ u v, PureTrace.dot (coreBasis a p c x u) (coreBasis a p c x v) = eval g c x u v) :
    matrix (changeR g h c x) A = entries a c ((p,x),axes A) := by
  have hR (s : ℝ) : R g h c x s = curvature (pencil a p s) (contr (axes A)) c x := by
    obtain ⟨_,hd,hdd⟩ := (pencil_jets ha d hg he s).matrices
    ext i j k l
    simp only [R,curvature,contract,christoffel,hd,hdd,d.inv_frozen,dual_inverse hu hm]
  have hT : changeR g h c x = cross a c ((p,x),axes A) := by
    unfold changeR
    rw [hR,hR]
    rfl
  rw [hT]
  rfl

end Twisted.Metric10.CoreRow
end

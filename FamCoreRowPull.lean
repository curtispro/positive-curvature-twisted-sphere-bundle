import FamCoreRowParity
/- Pullback of first and second jets through the constant reflection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Twisted.Metric10.CoreRow
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Weighted
open scoped ContDiff ComplexConjugate


variable {x : X} {f k g : X → ℝ}

lemma pd_flip (hf : ContDiff ℝ ∞ f) (s : ℝ) (i : I4) (v : X) :
    partialD i (fun y => s * f (flip y)) v = s * sign i * partialD i f (flip v) := by
  have h := ((hf.differentiable (by simp)) (flip v)).hasFDerivAt.comp v (flip.hasFDerivAt)
  unfold partialD
  change fderiv ℝ (fun y => s * (f ∘ flip) y) v (Atlas.e i) = _
  rw [(h.const_mul s).fderiv]
  simp [flip_e,smul_eq_mul,mul_assoc]

lemma pd_cont (hf : ContDiff ℝ ∞ f) (i : I4) :
    ContDiff ℝ ∞ (partialD i f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=Atlas.e i))

lemma dd_flip (hf : ContDiff ℝ ∞ f) (s : ℝ) (i j : I4) (v : X) :
    partialD j (partialD i (fun y => s*f (flip y))) v =
      s * sign i * sign j * partialD j (partialD i f) (flip v) := by
  rw [funext (pd_flip hf s i),pd_flip (pd_cont hf i)]

lemma pull (hx : Atlas.w x=0) (a : JetEq x f g) (s : ℝ) :
    JetEq x (fun y => s*f (flip y)) (fun y => s*g (flip y)) := by
  refine ⟨contDiff_const.mul (a.left.comp flip.contDiff),
    contDiff_const.mul (a.right.comp flip.contDiff),by rw [flip_at_core hx,a.eq],?_,?_⟩
  · intro i
    rw [pd_flip a.left,pd_flip a.right,flip_at_core hx,a.d]
  · intro i j
    rw [dd_flip a.left,dd_flip a.right,flip_at_core hx,a.dd]

lemma joined (a : JetEq x f g) (b : JetEq x k g) : JetEq x f k :=
  ⟨a.left,b.left,a.eq.trans b.eq.symm,fun i => (a.d i).trans (b.d i).symm,
    fun i j => (a.dd i j).trans (b.dd i j).symm⟩

def reflT (g : Atlas.Tensor) : Atlas.Tensor :=
  fun c x i j => sign i * sign j * g c (flip x) i j

lemma reflected_length (g : Atlas.Tensor) (c : Chart) (x v : X) :
    eval (reflT g) c x v v = eval g c (flip x) (flip v) (flip v) := by
  simp only [eval,reflT,flip_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma reflected_sym {T : Atlas.Tensor} (c : Chart)
    (ht : ∀ x i j, T c x i j = T c x j i) (x : X) (i j : I4) :
    reflT T c x i j = reflT T c x j i := by rw [reflT,ht _ i j,reflT,mul_comm (sign i)]

lemma reflect_diag {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}
    (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) (hx : Atlas.w x = 0) (v : X) :
    JetEq x (fun y => eval (reflT (metric G A ε b)) c y v v)
      (fun y => eval (metric G A ε b) c y v v) := by
  have H := length_jet ha hi he hg hε hb c hx
  have h := pull hx (H (flip v)) 1
  simp only [one_mul] at h
  simp_rw [reflected_length]
  apply joined h
  refine (joined (H v) ((JetEq.refl x (H v).right).congr h.right ?_))
  filter_upwards [(depth_cont c).continuousAt.eventually
    (gt_mem_nhds (show chartDepth c x < 1 by rw [chartDepth_zero c hx]; norm_num))] with y hy
  exact flip_conn a p c hy v

lemma diagonal_jets {g k : Atlas.Tensor} (c : Chart)
    (sg : ∀ y i j, g c y i j = g c y j i) (sk : ∀ y i j, k c y i j = k c y j i)
    (h : ∀ v, JetEq x (fun y => eval g c y v v) (fun y => eval k c y v v)) :
    Jets g k c x := by
  intro i j
  let u := Atlas.e i
  let v := Atlas.e j
  let w := frameMix u v 1 1
  have basis_eval (T : Atlas.Tensor) (y : X) (i j : I4) :
      eval T c y (Atlas.e i) (Atlas.e j) = T c y i j := by simp [eval,Atlas.e,mul_ite]
  have eq (T : Atlas.Tensor) (hs : ∀ y i j, T c y i j = T c y j i) (y : X) :
      (eval T c y w w - eval T c y u u - eval T c y v v) * (2:ℝ)⁻¹ = T c y i j := by
    unfold w u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,hs y j i]
    ring
  have hu := (((h w).sub (h u)).sub (h v)).mul (JetEq.refl x (contDiff_const (c := (2:ℝ)⁻¹)))
  simpa only [eq g sg,eq k sk] using hu

end Twisted.Metric10.CoreRow
end

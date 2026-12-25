import FamPoleProfile

/- The two base tensors and the normal covector terms are lifted
   in spin frames. The profile width is fixed for the band tensor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Schedule.Spin.BandJet
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Kernel9
open Twisted.Pole (Pair axis perp)
open scoped ContDiff

structure Bundle where
  F : Side → Atlas.X → ℂ
  hs : ∀ i, ContDiff ℝ ∞ (F i)
  equiv : ∀ i t q, F i (rotateI t q) = wave t * F i q

def bundle {n : ℕ} {p : Choice} {ρ u : ℝ} (hu : 0 < u) (hd : 0 < ρ)
    (P : Profiles (n+3) p ρ u) : Bundle :=
  ⟨field P, smooth hu hd P, spin P⟩

def zonal (q : Atlas.X) : Pair := ![m q,y q]

lemma zonal_rotate (s : ℝ) (x : Atlas.X) :
    zonal (rotateI s x) = Twisted.Pole.rotate (-(2*s)) (zonal x) := by
  funext i
  fin_cases i <;> simp [zonal,y,m,rotateI,Twisted.Pole.rotate,Real.cos_two_mul',Real.sin_two_mul] <;> ring

def width : Width := ⟨1/8,by norm_num,by linarith [Real.pi_gt_three]⟩

lemma width_smooth : ContDiff ℝ ∞ width.χ := contDiff_infty.mpr width.smoothχ

def form (L : ℝ) (q : Atlas.X) (j : ℝ) : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ where
  toFun a := {
    toFun := fun b => L * (zonal q ⬝ᵥ a) * (zonal q ⬝ᵥ b) + j * (a ⬝ᵥ b)
    map_add' := by intro v w; rw [dotProduct_add,dotProduct_add]; ring
    map_smul' := by intro s v; simp [dotProduct_smul]; ring }
  map_add' := by
    intro v w; ext b
    simp [dotProduct_add,add_dotProduct]; ring
  map_smul' := by
    intro s v; ext b
    simp [dotProduct_smul,smul_dotProduct]; ring

lemma form_eq (L : ℝ) (q : Atlas.X) (j : ℝ) (a b : Pair) :
    form L q j a b = L * (zonal q ⬝ᵥ a) * (zonal q ⬝ᵥ b) + j * (a ⬝ᵥ b) := rfl

lemma form_symm (L : ℝ) (q : Atlas.X) (j : ℝ) (a b : Pair) :
    form L q j a b = form L q j b a := by
  rw [form_eq,form_eq,dotProduct_comm a b]; ring

lemma form_rot (L : ℝ) (q : Atlas.X) (j t : ℝ) (a b : Pair) :
    form L (rotateI t q) j (Twisted.Pole.rotate (-(2*t)) a)
      (Twisted.Pole.rotate (-(2*t)) b) = form L q j a b := by
  rw [form_eq,form_eq,zonal_rotate,rot_inner,rot_inner,rot_inner]

lemma form_smooth {q : Atlas.X → Atlas.X} {j : Atlas.X → ℝ} {a b : Atlas.X → Pair}
    {x : Atlas.X} (L : ℝ) (hq : ContDiffAt ℝ ∞ q x) (hj : ContDiffAt ℝ ∞ j x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun v => form L (q v) (j v) (a v) (b v)) x := by
  have hz : ContDiff ℝ ∞ zonal := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [zonal,m,y] <;> fun_prop
  have hd {f g : Atlas.X → Pair} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
      ContDiffAt ℝ ∞ (fun r => f r ⬝ᵥ g r) x := by
    unfold dotProduct
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i)
  have hc := hz.comp_contDiffAt x hq
  exact ((contDiffAt_const.mul (hd hc ha)).mul (hd hc hb)).add (hj.mul (hd ha hb))

namespace Bundle
variable (f : Bundle) (L a p : ℝ)

def pair (t : ℝ) (q : Atlas.X) : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ :=
  width.χ t • form L q (t*(f.F .minus q).re) +
  width.χ (Real.pi-t) • form L q ((Real.pi-t)*(f.F .plus q).re)

lemma pair_eval (t : ℝ) (q : Atlas.X) (u v : Pair) :
    f.pair L t q u v =
    width.χ t * form L q (t*(f.F .minus q).re) u v +
    width.χ (Real.pi-t) * form L q ((Real.pi-t)*(f.F .plus q).re) u v := rfl

def cart (c : Chart) (x u v : Atlas.X) : ℝ :=
  let q := Core.sectionValue c x
  let Z := f.F (if c.2 then .plus else .minus) q
  let w := Core.normal c x
  form L q (w 0 * Z.re + w 1 * Z.im) (Lift.horizontal a p c x u) (Lift.horizontal a p c x v)

def value (c : Chart) (x u v : Atlas.X) : ℝ :=
  if Atlas.w x = 0 then f.cart L a p c x u v
  else f.pair L (time c x) (labelValue c x) (Lift.angular a p c x u) (Lift.angular a p c x v)

def tensor : Atlas.Tensor :=
  fun c x i j => f.value L a p c x (Pi.single i 1) (Pi.single j 1)

lemma symmetric (c : Chart) (x : Atlas.X) (i j : I4) :
    f.tensor L a p c x i j = f.tensor L a p c x j i := by
  simp only [tensor,value,cart,pair_eval]
  rw [form_symm _ _ _ (Lift.horizontal a p c x (Pi.single i 1))]
  simp_rw [form_symm _ _ _ (Lift.angular a p c x (Pi.single i 1)) (Lift.angular a p c x (Pi.single j 1))]

lemma eval_regular (c : Chart) {x : Atlas.X} (hx : Atlas.w x ≠ 0) (u v : Atlas.X) :
    Atlas.eval (f.tensor L a p) c x u v =
    f.pair L (time c x) (labelValue c x) (Lift.angular a p c x u) (Lift.angular a p c x v) := by
  conv_rhs =>
    rw [← Lift.contract (Lift.angular a p c x) u,← Lift.contract (Lift.angular a p c x) v]
  simp only [Atlas.eval,tensor,value,if_neg hx,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

end Bundle
end Twisted.Schedule.Spin.BandJet
end

import FamReturnQuarter

/-! An unconditional family of nonround smooth kernel tensors.
    Here the gluing uses the actual perturbed quarter translation, with
    no extra contact deformation or normal tilt. The positive curvature
    argument requires additional terms beyond this kernel construction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Twisted.Glide
open End8 Return7 Return7.Jets Hopf.AngularCharts Filter Topology
open scoped ContDiff

variable {a : ℝ} (ha : 0 < a) (p : ℝ)

def quarterGlue (t : ℝ) : Label ≃ Label where
  toFun := flow a p (Relabel.θ t)
  invFun := flow a p (-Relabel.θ t)
  left_inv q := by rw [← flow_add ha,neg_add_cancel,start]
  right_inv q := by rw [← flow_add ha,add_neg_cancel,start]

theorem quarterForward : SmoothForward (quarterGlue ha p) := by
  intro n
  have hh := (flow_smooth ha n).comp
    (f := fun z : E => (Relabel.θ z.1,p,z.2))
    (((contDiff_infty.mp Relabel.θ_smooth n).comp contDiff_fst).prodMk
      (contDiff_const.prodMk contDiff_snd))
  apply hh.contDiffOn.congr
  rintro ⟨t,x⟩ hx
  exact onSphere_eq (fun s q => (quarterGlue ha p s q).val) t ⟨x,hx.2⟩

theorem quarterInverse : SmoothInverse (quarterGlue ha p) := by
  intro n
  have hh := (flow_smooth ha n).comp
    (f := fun z : E => (-Relabel.θ z.1,p,z.2))
    (((contDiff_infty.mp Relabel.θ_smooth n).comp contDiff_fst).neg.prodMk
      (contDiff_const.prodMk contDiff_snd))
  apply hh.contDiffOn.congr
  rintro ⟨t,x⟩ hx
  exact onSphere_eq (fun s q => ((quarterGlue ha p s).symm q).val) t ⟨x,hx.2⟩

def quarterData : Gluing a p where
  l _ := 0
  r _ := 0
  Q := flow a p (Real.pi/4)
  R := translateQuarter a p
  leftSmooth _ := contDiff_const
  rightSmooth _ := contDiff_const
  mapSmooth n := (flow_smooth ha n).comp
    (f:=fun x : Atlas.X => (Real.pi/4,p,x)) (by fun_prop)
  restrict := ambient_val _ _ _
  leftInv _ _ := rfl
  rightInv _ _ := rfl
  commutes t q := by rw [← flow_add ha,add_comm,flow_add ha]

theorem quarterEnds : Ends (quarterGlue ha p) (quarterData ha p) := by
  constructor
  · intro t _ ht q
    simp only [quarterGlue,Equiv.coe_fn_mk,quarterData,neg_zero,spinI_zero,
      Relabel.θ_left (by linarith : t ≤ 1),start]
  · intro t _ ht q
    simp only [quarterGlue,Equiv.coe_fn_mk,quarterData,neg_zero,spinI_zero,
      Relabel.θ_right (by linarith [Real.pi_gt_three] : 2 ≤ t)]

def quarterCylinder := cylinder ha p (quarterForward ha p) (quarterInverse ha p)

variable {N : ℕ} (hn : 3 ≤ N)

def quarterFirst : Atlas.Tensor :=
  (quarterData ha (scaled N)).first ha (quarterForward ha (scaled N)) (quarterInverse ha (scaled N)) (N_return ha hn)

theorem quarter_variation : Atlas.Variation (quarterFirst ha hn) :=
  (quarterData ha (scaled N)).first_variation ha (quarterForward ha (scaled N)) (quarterInverse ha (scaled N)) (N_return ha hn)

theorem quarter_kernel (t : ℝ) (q : Label) (ht : regular t) :
    (quarterCylinder ha (scaled N)).lin (quarterFirst ha hn) t q = 0 :=
  (quarterData ha (scaled N)).first_kernel ha (quarterForward ha (scaled N)) (quarterInverse ha (scaled N)) (N_return ha hn) (quarterEnds ha (scaled N)) t q ht

theorem quarter_radial (t : ℝ) (q : Label) (ht : regular t) :
    (quarterCylinder ha (scaled N)).pull (quarterFirst ha hn)
      (quarterCylinder ha (scaled N)).T (quarterCylinder ha (scaled N)).T t q =
      spatialRadial ha (scaled N) (fun _ => 0) (fun _ => 0)
        (translateQuarter a (scaled N)) (t,q.val) :=
  (quarterData ha (scaled N)).first_radial ha (quarterForward ha (scaled N)) (quarterInverse ha (scaled N)) (N_return ha hn) (quarterEnds ha (scaled N)) t q ht

theorem quarter_limit {K : Set (J E)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n => jet (spatialRadial ha (scaled n) (fun _ => 0) (fun _ => 0)
        (translateQuarter a (scaled n))))
      (jet (spatialRadial ha 0 (fun _ => 0) (fun _ => 0) (translateQuarter a 0))) atTop K :=
  (shifted_spatial_limit ha scaled_limit
    (fixed _ (contDiff_const (c := 0))) (fixed _ (contDiff_const (c := 0))) (fixed _ contDiff_id)).uniform hK

end Twisted.Glide

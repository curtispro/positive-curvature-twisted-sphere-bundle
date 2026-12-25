import FamRealMetricJet

/-! Cancellation of the cutoff term to second order at each core,
    with no dependence on the angular isotopy or the flattening width. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Twisted.Metric10
open Atlas Hopf Hopf.AngularCharts Glide End8 Filter Topology Background
open scoped ContDiff
open RoundAtlas (B B_zero denom denom_pos)
open FamCollar (χ)

def connLength (a p : ℝ) (c : Chart) (v x : X) :=
  let z := fiberSquare c x
  let w := spinC a p c x v
  eval RoundAtlas.extended c x v v + stretchTerm a p c x v +
    (z+4)/denom z * (z*w^2 - 2*iB c v x*w) +
    jB c v x ^ 2 / denom z

/-- A chart expression for calculating all sectional curvatures at a core. -/
def conn (a p : ℝ) : Atlas.Tensor := fun c x i j =>
  let u := Atlas.e i
  let v := Atlas.e j
  (connLength a p c (frameMix u v 1 1) x - connLength a p c u x - connLength a p c v x) / 2

variable {a p ε b : ℝ} {A : ℝ → Label ≃ Label} {G : Gluing a p}

theorem flatPart_jet (ha : 0 < a) (G : Gluing a p) (hi : SmoothInverse A)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    JetEq x (flatPart G A ε b c v) (fun _ => 0) := by
  have h := rotBeta_smooth ha G hi c.2 Pole.axis
  have k := rotBeta_smooth ha G hi c.2 Pole.perp
  obtain ⟨_,hj,hk⟩ := smooth_derivatives c v
  have ht {F : X → ℝ} (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (turn ε b F c) :=
    turn_smooth hε hb (fun _ => hf.contDiffAt) c
  have hz (F : X → ℝ) : turn ε b F c x = 0 := by
    simp [turn,χ,Profile.extend,chartDepth_zero c hw]
  have hj₀ : jB c v x = 0 := by simp [jB,B_zero c hw,σ₂]
  have hk₀ : kB c v x = 0 := by simp [kB,B_zero c hw,σ₃]
  have hl := JetEq.triple (ht (h.pow 2)) hk hk (hz _) hk₀ hk₀
  have hm := JetEq.triple ((contDiff_const (c := (2:ℝ))).mul (ht (h.mul k))) hk hj
    (by simp [hz]) hk₀ hj₀
  have hr := JetEq.triple (ht (k.pow 2)) hj hj (hz _) hj₀ hj₀
  unfold flatPart
  simpa only [sq,mul_assoc,zero_add] using (hl.add hm).add hr

theorem length_jet (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0) (v : X) :
    JetEq x (fun y => eval (metric G A ε b) c y v v) (connLength a p c v) := by
  have hz := fiberSquare_smooth c
  have hd : ContDiff ℝ ∞ (fun x => denom (fiberSquare c x)) := by unfold denom; fun_prop
  have hn (x : X) := (denom_pos (fiberSquare_nonneg c x)).ne'
  have hw' := spin_smooth ha p c v
  obtain ⟨hi',hj,_⟩ := smooth_derivatives c v
  have hu := ((RoundAtlas.length_smooth c v).add (stretch_smooth ha p c v)).add
    (((hz.add (contDiff_const (c := (4:ℝ)))).div hd hn).mul ((hz.mul (hw'.pow 2)).sub
      (((contDiff_const (c := (2:ℝ))).mul hi').mul hw')))
  have hf := flatPart_jet ha G hi hε hb c hw v
  have hj' := ((JetEq.refl x (hj.pow 2)).sub hf).mul (JetEq.refl x (hd.inv hn))
  have hcart : JetEq x (cart G A ε b c v) (connLength a p c v) := by
    simpa only [cart,connLength,div_eq_mul_inv,sub_zero] using (JetEq.refl x hu).add hj'
  refine hcart.congr (length_smooth ha hi he hg hε hb c v) ?_
  filter_upwards [(depth_cont c).continuousAt.eventually (gt_mem_nhds
      (show chartDepth c x < 1/2 by rw [chartDepth_zero c hw]; norm_num))] with y hy
  exact cart_eq hi he hg ε b c hy v

theorem core_jets (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0) :
    Jets (metric G A ε b) (conn a p) c x := by
  intro i j
  have l := length_jet ha hi he hg hε hb c hw
  let u := Atlas.e i
  let v := Atlas.e j
  let t := frameMix u v 1 1
  have hu := (((l t).sub (l u)).sub (l v)).mul (JetEq.refl x (contDiff_const (c := (2:ℝ)⁻¹)))
  have basis_eval (g : Atlas.Tensor) (y : X) (i j : I4) :
      eval g c y (Atlas.e i) (Atlas.e j) = g c y i j := by
    simp [eval,Atlas.e,mul_ite]
  have eq (y : X) : (eval (metric G A ε b) c y t t - eval (metric G A ε b) c y u u -
      eval (metric G A ε b) c y v v) * (2:ℝ)⁻¹ = metric G A ε b c y i j := by
    unfold t u v
    rw [eval_frameMix,basis_eval,basis_eval,basis_eval,basis_eval,
      symmetric G A ε b c y j i]
    ring
  simpa only [conn,div_eq_mul_inv,eq] using hu

theorem core_section (ha : 0 < a) (hi : SmoothInverse A) (he : Ends A G) (hg : Strict G)
    (hε : 0 < ε) (hb : 0 < b) (c : Chart) {x : X} (hw : Atlas.w x = 0)
    {h r : Atlas.Tensor} (hh : Variation h) (hr : Variation r) (u v : X) :
    frameSection (metric G A ε b) h r c (x,u,v) = frameSection (conn a p) h r c (x,u,v) :=
  (core_jets ha hi he hg hε hb c hw).section_eq hh hr u v

end Twisted.Metric10
end

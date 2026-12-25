import FamLeafChart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
namespace Twisted.LeafChart
open Atlas Atlas.Leaf Glide Hopf.AngularCharts Filter Topology
open scoped ContDiff
variable {a p t : ℝ} {A : ℝ → Label ≃ Label} {q : Label} {c : Chart}

variable (ha : 0 < a) (hf : SmoothForward A) (hi : SmoothInverse A)
local notation "Cyl" => (Glide.cylinder ha p hf hi)
local notation "F" => (mapAt A c a p t q)
local notation "Z" => (coord a p t q)

include ha in
theorem axis {x v : X} {u : Params}
    (hd : HasDerivAt (fun s : ℝ => Z (x + s • v)) u 0) :
    fderiv ℝ Z x v = u := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact (((smooth ha p t q).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (by simp)).unique hd

include ha in
theorem dt (p t : ℝ) (q : Label) (x : X) :
    fderiv ℝ (coord a p t q) x (e 0) = (1,0) := by
  apply axis ha
  simpa [coord,label,e] using
    (((hasDerivAt_id' (0:ℝ)).const_add (x 0)).const_add t).prodMk
      (hasDerivAt_const (0:ℝ) (label a p q x).val)

include ha in
theorem dx (p t : ℝ) (q : Label) (x : X) :
    fderiv ℝ (coord a p t q) x (e 1) = (0,field a p (label a p q x).val) := by
  apply axis ha
  have hd := flow_deriv_at ha p (x 1) (End8.spinI (x 2) (Gauge9.spinJ (x 3) q))
  have hh := hd.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (x 1)) (by simp)
  simpa [coord,label,e,Function.comp_def] using
    (hasDerivAt_const (0:ℝ) (t+x 0)).prodMk hh

def vec (q : Label) (j : I4) := if j = 2 then End8.generatorI q.val else Gauge9.generatorJ q.val

def turn (q : Label) (j : I4) (r : ℝ) : Label :=
  if j = 2 then End8.spinI r q else Gauge9.spinJ r q

@[simp] theorem turn_zero (q : Label) (j : I4) : turn q j 0 = q := by
  simp [turn,End8.spinI_zero]

theorem turn_deriv (q : Label) (j : I4) :
    HasDerivAt (fun r => (turn q j r).val) (vec q j) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const q.val).fun_add
    ((Real.hasDerivAt_sin 0).smul_const (vec q j))
  simp only [Real.sin_zero,Real.cos_zero,neg_zero,zero_smul,one_smul,zero_add] at h
  by_cases he : j = 2 <;> simpa only [vec,turn,he,if_pos,if_neg] using h

theorem shifted (p t r s : ℝ) (q : Label) (j : I4) (hj : 2 ≤ j.val) (u : ℝ) :
    coord a p t q (sheet r s + u • e j) = (t+r,(flow a p s (turn q j u)).val) := by
  fin_cases j <;> first | exact absurd hj (by decide) |
    simp [coord,label,sheet,e,turn,End8.spinI_zero]

include ha in
theorem transverse (p t r s : ℝ) (q : Label) (j : I4) (hj : 2 ≤ j.val) :
    ∃ v : X, fderiv ℝ (coord a p t q) (sheet r s) (e j) = (0,v) ∧
      alpha a p (flow a p s q).val v = alpha a p q.val (vec q j) := by
  obtain ⟨v,hv,hα⟩ := Schedule.Spin.strict_flow ha p s (γ:=turn q j) (turn_deriv q j)
  refine ⟨v,?_,by simpa only [turn_zero] using hα⟩
  apply axis ha
  simp only [shifted _ _ _ _ _ _ hj]
  exact (hasDerivAt_const _ _).prodMk hv

include ha in
theorem trans_zero (p t : ℝ) (q : Label) (j : I4) (hj : 2 ≤ j.val) :
    fderiv ℝ (coord a p t q) 0 (e j) = (0,vec q j) := by
  rw [← show sheet 0 0 = 0 by simp [sheet]]
  apply axis ha
  simp only [shifted _ _ _ _ _ _ hj,start]
  exact (hasDerivAt_const _ _).prodMk (turn_deriv q j)

end Twisted.LeafChart
end

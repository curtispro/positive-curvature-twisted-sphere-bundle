import FamPoleCompat

/- The first three components of the band tensor on the actual moving
   cylinder. The right endpoint is evaluated after gluing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace Twisted.Schedule.Spin.BandJet.Bundle
open Glide Return7 End8 Filter Topology Resonant Atlas Hopf Hopf.AngularCharts Kernel9
open Twisted.Pole (Pair rotate_add rotate_zero)
open scoped ContDiff

variable (f : Bundle) (L : ℝ) {a p : ℝ} (G : Gluing a p)
    (ha : 0 < a) {A : ℝ → Label ≃ Label} (hf : SmoothForward A) (hi : SmoothInverse A)

def rotated (i : Side) (θ : ℝ) (x : Atlas.X) := (wave (-θ) * f.F i x).re

lemma rotated_smooth (i : Side) :
    ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => f.rotated i z.1 z.2) := by
  have he : ContDiff ℝ ∞ (fun z : ℝ × Atlas.X => wave (-z.1)) := by
    simp_rw [wave_eq]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg.cos).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst.neg.sin))
  exact Complex.reCLM.contDiff.comp (he.mul ((f.hs i).comp contDiff_snd))

def pole (i : Side) (r : Atlas.X → Atlas.X) (θ : Atlas.X → ℝ)
    (hr : ∀ k : ℕ, ContDiff ℝ k r) (hθ : ∀ k : ℕ, ContDiff ℝ k θ) :
    Twisted.Schedule.Pole where
  K x := L * m (r x) ^ 2
  J x := f.rotated i (θ (r x)) (r x)
  smoothK k _ := (contDiff_const.mul (((smooth_m k).comp (hr k)).pow 2)).contDiffAt
  smoothJ k _ := ((contDiff_infty.mp (f.rotated_smooth i) k).comp
    (((hθ k).comp (hr k)).prodMk (hr k))).contDiffAt

def lo := f.pole L .minus id G.l (fun _ => contDiff_id) G.leftSmooth
def hiPole := f.pole L .plus G.R G.r G.mapSmooth G.rightSmooth

lemma left_val (q : Label) : (f.lo L G).K q.val = L * roundClairaut q ^ 2 := rfl

lemma right_val (q : Label) : (f.hiPole L G).K q.val = L * roundClairaut (G.Q q) ^ 2 := by
  change L * m (G.R q.val) ^ 2 = _
  rw [G.restrict]; rfl

lemma left_jet (q : Label) : (f.lo L G).J q.val = f.rotated .minus (G.l q.val) q.val := rfl

lemma right_jet (q : Label) :
    (f.hiPole L G).J q.val = f.rotated .plus (G.r (G.Q q).val) (G.Q q).val := by
  change f.rotated .plus (G.r (G.R q.val)) (G.R q.val) = _
  rw [G.restrict]

local notation "D" => Glide.cylinder ha p hf hi

lemma pull (t : ℝ) (q : Label) (ht : regular t) (Y Z : ℝ → Label → Atlas.X) :
    (D).pull (f.tensor L a p) Y Z t q =
      f.pair L t (A t q).val
        (Lift.angular a p ((D).chart t q) ((D).point t q) (Y t q))
        (Lift.angular a p ((D).chart t q) ((D).point t q) (Z t q)) := by
  have hw : Atlas.w ((D).point t q) ≠ 0 := point_nonzero (ρ_pos ht) (A t q)
  have hr := Hopf.recover ht hw (show SamePoint (Hopf.chart (A t q)) (Hopf.point (Hopf.ρ t) (A t q))
    ((D).chart t q) ((D).point t q) from .refl _ _)
  rw [Cylinder.pull,f.eval_regular _ _ _ _ hw,hr.1,
    show labelValue ((D).chart t q) ((D).point t q) = (A t q).val from congrArg Subtype.val hr.2]

lemma axis_eq (x : Atlas.X) (j : ℝ) :
    form L x j Twisted.Pole.axis Twisted.Pole.axis = L * m x ^ 2 + j := by
  simp [form_eq,dotProduct,Fin.sum_univ_succ,Twisted.Pole.axis,zonal];ring

lemma xx (i : Side) {t : ℝ} (ht : regular t) (x : ℝ) (q r : Label) (θ : ℝ)
    (hh : width.χ x ≠ 0 → ∀ s, A t (flow a p s q) = spinI (-θ) (flow a p s r)) :
    let w := Lift.angular a p ((D).chart t q) ((D).point t q) ((D).X t q)
    width.χ x * form L (A t q).val (x*(f.F i (A t q).val).re) w w =
      width.χ x * (L * roundClairaut r ^ 2 + x*f.rotated i θ r.val) := by
  dsimp only
  by_cases hz : width.χ x = 0
  · simp only [hz,zero_mul]
  have hb := hh hz 0
  rw [start,start] at hb
  rw [Lift.angular_X ha hf hi ht (hh hz)]
  rw [hb]
  simp only [spinI,form_rot,axis_eq,f.equiv]
  rfl

lemma tx (i : Side) {t : ℝ} (ht : regular t) (x : ℝ) (q : Label)
    (hh : width.χ x ≠ 0 → ∀ᶠ s in 𝓝 t, A s q = A t q) (w : Pair) :
    width.χ x * form L (A t q).val (x*(f.F i (A t q).val).re)
      (Lift.angular a p ((D).chart t q) ((D).point t q) ((D).T t q)) w = 0 := by
  by_cases hz : width.χ x = 0
  · simp only [hz,zero_mul]
  rw [Lift.angular_T ha hf hi ht q (hh hz),map_zero]
  simp

lemma supports {t : ℝ} (ht : regular t) (he : Ends A G) (q : Label) :
    (width.χ t ≠ 0 → (∀ᶠ s in 𝓝 t, A s q = A t q) ∧
      ∀ s, A t (flow a p s q) = spinI (-G.l q.val) (flow a p s q)) ∧
    (width.χ (Real.pi-t) ≠ 0 → (∀ᶠ s in 𝓝 t, A s q = A t q) ∧
      ∀ s, A t (flow a p s q) = spinI (-G.r (G.Q q).val) (flow a p s (G.Q q))) := by
  constructor
  · intro h
    have h' : t < 1/2 := by
      by_contra! h'
      exact h (width.far (show 2*(1/8) ≤ t from by linarith))
    constructor
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Iio_mem_nhds h'] with s hs hr
      rw [he.left s hs hr,he.left t ht h']
    · intro s
      rw [he.left t ht h',G.leftInv]
  · intro h
    have h' : Real.pi-1/2 < t := by
      by_contra! h'
      exact h (width.far (show 2*(1/8) ≤ Real.pi-t from by linarith))
    constructor
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2,Ioi_mem_nhds h'] with s hs hh
      rw [he.right s hs hh,he.right t ht h']
    · intro s
      rw [he.right t ht h',G.commutes,G.rightInv]

lemma pulls {d : Data} (hb : d.b = (D)) (hk : d.kBand = f.tensor L a p)
    (he : Ends A G) : width.Pulls (f.lo L G) (f.hiPole L G) d := by
  have h (Y : ℝ → Label → Atlas.X) (t : ℝ) (q : Label) (ht : regular t) :
      (D).pull (f.tensor L a p) (D).T Y t q = 0 := by
    obtain ⟨hl,hr⟩ := supports G ht he q
    rw [f.pull L ha hf hi t q ht,pair_eval,
      f.tx L ha hf hi .minus ht t q (fun h => (hl h).1),
      f.tx L ha hf hi .plus ht (Real.pi-t) q (fun h => (hr h).1),zero_add]
  constructor
  · intro t q ht
    obtain ⟨hl,hr⟩ := supports G ht he q
    rw [hb,hk,f.pull L ha hf hi t q ht,pair_eval,
      f.xx L ha hf hi .minus ht t q q (G.l q.val) (fun h => (hl h).2),
      f.xx L ha hf hi .plus ht (Real.pi-t) q (G.Q q) (G.r (G.Q q).val) (fun h => (hr h).2),
      left_val,left_jet,right_val,right_jet]
  · intro t q ht
    rw [hb,hk]; exact h _ t q ht
  · intro t q ht
    rw [hb,hk]; exact h _ t q ht

end Twisted.Schedule.Spin.BandJet.Bundle
end

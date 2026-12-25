import FamPassAtlas

/-! Product rules for moving directional jets and the ring of fixed smooth
fields. Singular behavior of an ambient formula at the poles is irrelevant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology
open scoped ContDiff

variable {t : ℝ} {ht : regular t} {q : Label}
    {F G : ℕ → R} {f g : R}

theorem Converges.mul (hf : Converges ht q F f) (hg : Converges ht q G g) :
    Converges ht q (fun n => F n * G n) (f*g) := by
  simpa only [Converges,map_mul] using Tendsto.mul hf hg

theorem dir_add (i : Idx) (f g : R) : dir i (f + g) = dir i f + dir i g := by
  fin_cases i <;> simp [dir]

theorem dir_mul (i : Idx) (f g : R) : dir i (f*g) = dir i f * g + f * dir i g := by
  fin_cases i <;> simp [dir]

theorem ScalarJet.add (hf : ScalarJet ht q F f) (hg : ScalarJet ht q G g) :
    ScalarJet ht q (fun n => F n + G n) (f+g) := by
  constructor
  · exact hf.val.add hg.val
  · intro i
    simp only [dir_add]
    exact (hf.one i).add (hg.one i)
  · intro i j
    simp only [dir_add]
    exact (hf.two i j).add (hg.two i j)

theorem ScalarJet.mul (hf : ScalarJet ht q F f) (hg : ScalarJet ht q G g) :
    ScalarJet ht q (fun n => F n * G n) (f*g) := by
  constructor
  · exact hf.val.mul hg.val
  · intro i
    simp only [dir_mul]
    exact ((hf.one i).mul hg.val).add (hf.val.mul (hg.one i))
  · intro i j
    simp only [dir_add,dir_mul]
    exact (((hf.two i j).mul hg.val).add ((hf.one j).mul (hg.one i))).add
      (((hf.one i).mul (hg.one j)).add (hf.val.mul (hg.two i j)))

theorem fixed_converges (ht : regular t) (q : Label) (f : R) :
    Converges ht q (fun _ => f) f := by
  obtain ⟨g,hg,rfl⟩ := exists_liftR f
  obtain ⟨G,hG,he⟩ := hg
  have h : Tendsto (fun z : ℕ × Label => (t,z.2.val)) (atTop ×ˢ 𝓝 q) (𝓝 (t,q.val)) :=
    tendsto_const_nhds.prodMk_nhds ((continuous_subtype_val.tendsto q).comp tendsto_snd)
  have hh := (hG (t,q.val) ht).continuousAt.tendsto.comp h
  simp only [Function.comp_def,he t _ ht] at hh
  exact hh

theorem fixed_scalar (ht : regular t) (q : Label) (f : R) :
    ScalarJet ht q (fun _ => f) f :=
  ⟨fixed_converges ht q f,fun _ => fixed_converges ht q _,fun _ _ => fixed_converges ht q _⟩

def smoothR {f : Domain → ℝ} (hf : ContDiff ℝ ∞ f) : R :=
  liftR (f:=fun t q => f (t,q.val))
    (show Kernel9.RegularField _ from ⟨f,fun _ _ => hf.contDiffAt,fun _ _ _ => rfl⟩)

theorem read_smoothR {f : Domain → ℝ} (hf : ContDiff ℝ ∞ f) (ht : regular t) (q : Label) :
    atR ht q (smoothR hf) = f (t,q.val) := rfl

end Twisted.Pass
end

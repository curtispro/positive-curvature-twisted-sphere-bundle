import FamRealMetricCover

/-! Convergence of directional jets with the radial coordinate and the
angular coordinate both moving. The cylinder is open in the radial variable. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 2048
namespace Twisted.Pass.Band
open Return7.Jets Geo Geo.Koszul Kernel9 Filter Topology
open scoped ContDiff
abbrev Pt := {t : ℝ // regular t} × Label
def loc (p : Pt) : Domain := (p.1.val,p.2.val)
theorem loc_cont : Continuous loc :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
variable (p : Pt)

theorem locations : Tendsto (fun z : ℕ × Pt => loc z.2) (atTop ×ˢ 𝓝 p) (𝓝 (loc p)) :=
  (loc_cont.tendsto p).comp tendsto_snd

theorem moving_tangent (i r : Idx) :
    Tendsto (fun z : ℕ × Pt => tangentAt i r (loc z.2))
      (atTop ×ˢ 𝓝 p) (𝓝 (tangentAt i r (loc p))) :=
  ((tangentAt_cont i r).tendsto _).comp (locations p)

def Converges (g : ℕ → R) (a : R) :=
  Tendsto (fun z : ℕ × Pt => atR z.2.1.2 z.2.2 (g z.1)) (atTop ×ˢ 𝓝 p) (𝓝 (atR p.1.2 p.2 a))

structure TwoJet (g : ℕ → Form) (a : Form) : Prop where
  val : ∀ i j, Converges p (fun n => g n i j) (a i j)
  one : ∀ r i j, Converges p (fun n => dir r (g n i j)) (dir r (a i j))
  two : ∀ r u i j, Converges p (fun n => dir r (dir u (g n i j))) (dir r (dir u (a i j)))

variable {p}

theorem Converges.add {f g : ℕ → R} {a b : R}
    (hf : Converges p f a) (hg : Converges p g b) :
    Converges p (fun n => f n + g n) (a+b) := by
  simpa only [Converges,map_add] using Tendsto.add hf hg

theorem Converges.sub {f g : ℕ → R} {a b : R}
    (hf : Converges p f a) (hg : Converges p g b) :
    Converges p (fun n => f n - g n) (a-b) := by
  simpa only [Converges,map_sub] using Tendsto.sub hf hg

theorem Converges.brackets {f : ℕ → Vec} {a : Vec}
    (h : ∀ i, Converges p (fun n => f n i) (a i)) (i j : Idx) :
    Converges p (fun n => bracket (f n) i j) (bracket a i j) := by
  simp only [Converges,bracket_eval]
  exact tendsto_finset_sum _ fun k _ => (show Tendsto _ _ _ from h k).mul_const _

variable {g : ℕ → Form} {a : Form}

theorem TwoJet.symbols (h : TwoJet p g a) (i j k : Idx) :
    Converges p (fun n => gamma (g n) i j k) (gamma a i j k) := by
  have hb (l r s : Idx) := Converges.brackets (f:=fun n => g n l) (a:=a l) (h.val l) r s
  exact (((((h.one i j k).add (h.one j i k)).sub (h.one k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.dsymbols (h : TwoJet p g a) (r i j k : Idx) :
    Converges p (fun n => dir r (gamma (g n) i j k)) (dir r (gamma a i j k)) := by
  have hb (l u s : Idx) := Converges.brackets (f:=fun n v => dir r (g n l v))
    (a:=fun v => dir r (a l v)) (h.one r l) u s
  simp only [dir_gamma]
  exact (((((h.two r i j k).add (h.two r j i k)).sub (h.two r k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.derivativePart (h : TwoJet p g a) (i j k l : Idx) :
    Converges p (fun n => linear (g n) i j k l) (linear a i j k l) :=
  ((h.dsymbols i j l k).sub (h.dsymbols j i l k)).sub
    (Converges.brackets (f:=fun n m => gamma (g n) m l k) (a:=fun m => gamma a m l k)
      (fun m => h.symbols m l k) i j)

theorem TwoJet.packet (h : TwoJet p g a) :
    Tendsto (fun z : ℕ × Pt => read z.2.1.2 z.2.2 (g z.1))
      (atTop ×ˢ 𝓝 p) (𝓝 (read p.1.2 p.2 a)) := by
  unfold read
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.val i j
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => h.symbols i j k
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => h.derivativePart i j k l

variable (p)

structure ScalarJet (F : ℕ → R) (f : R) : Prop where
  val : Converges p F f
  one : ∀ i, Converges p (fun n => dir i (F n)) (dir i f)
  two : ∀ r i, Converges p (fun n => dir r (dir i (F n))) (dir r (dir i f))

theorem scalar_of_moves {G : ℕ → Domain → ℝ} {g : Domain → ℝ}
    {F : ℕ → R} {f : R}
    (hrep : ∀ n, Represents (G n) (F n)) (hr : Represents g f)
    (hm : ∀ i r, Moves (atTop ×ˢ 𝓝 p) (fun z : ℕ × Pt => tangentAt i r (z.2.1.val,z.2.2.val))
      (tangentAt i r (p.1.val,p.2.val)) (fun z => G z.1) g) :
    ScalarJet p F f := by
  have h (i r : Idx) := (hm i r).tends
  have htend (i r : Idx) :
      Tendsto (fun z : ℕ × Pt =>
        ((atR z.2.1.2 z.2.2 (F z.1),atR z.2.1.2 z.2.2 (dir i (F z.1))),
         (atR z.2.1.2 z.2.2 (dir r (F z.1)),atR z.2.1.2 z.2.2 (dir r (dir i (F z.1))))))
          (atTop ×ˢ 𝓝 p) (𝓝 ((atR p.1.2 p.2 f,atR p.1.2 p.2 (dir i f)),
            (atR p.1.2 p.2 (dir r f),atR p.1.2 p.2 (dir r (dir i f))))) := by
    have he (z : ℕ × Pt) := (hrep z.1).trace ((hm i r).smooth z) i r z.2.1.2 z.2.2
    simpa only [he,hr.trace (hm i r).limit i r p.1.2 p.2] using h i r
  exact ⟨(htend 0 0).fst_nhds.fst_nhds,fun i => (htend i 0).fst_nhds.snd_nhds,
    fun r i => (htend i r).snd_nhds.snd_nhds⟩

variable {p} {F G : ℕ → R} {f g : R}

theorem Converges.mul (hf : Converges p F f) (hg : Converges p G g) :
    Converges p (fun n => F n * G n) (f*g) := by
  simpa only [Converges,map_mul] using Tendsto.mul hf hg

theorem ScalarJet.add (hf : ScalarJet p F f) (hg : ScalarJet p G g) :
    ScalarJet p (fun n => F n + G n) (f+g) := by
  constructor
  · exact hf.val.add hg.val
  · intro i
    simp only [dir_add]
    exact (hf.one i).add (hg.one i)
  · intro i j
    simp only [dir_add]
    exact (hf.two i j).add (hg.two i j)

theorem ScalarJet.mul (hf : ScalarJet p F f) (hg : ScalarJet p G g) :
    ScalarJet p (fun n => F n * G n) (f*g) := by
  constructor
  · exact hf.val.mul hg.val
  · intro i
    simp only [dir_mul]
    exact ((hf.one i).mul hg.val).add (hf.val.mul (hg.one i))
  · intro i j
    simp only [dir_add,dir_mul]
    exact (((hf.two i j).mul hg.val).add ((hf.one j).mul (hg.one i))).add
      (((hf.one i).mul (hg.one j)).add (hf.val.mul (hg.two i j)))

theorem fixed_converges (p : Pt) (f : R) :
    Converges p (fun _ => f) f := by
  have h := (extendR_smooth f (x:=loc p) p.1.2).continuousAt.tendsto.comp (locations p)
  have h' (q : Pt) : extendR f (loc q) = atR q.1.2 q.2 f := extendR_eq f q.1.2 q.2
  simpa only [Function.comp_def,h'] using h

theorem fixed_scalar (p : Pt) (f : R) :
    ScalarJet p (fun _ => f) f :=
  ⟨fixed_converges p f,fun _ => fixed_converges p _,fun _ _ => fixed_converges p _⟩

end Twisted.Pass.Band
end

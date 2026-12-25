import FamPassJet

/-! Convergence of the finite curvature data needs only derivatives
of each scalar metric component along T,K,I,J through order two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Twisted.Pass
open Geo Geo.Koszul Filter Topology

variable {t : ℝ} (ht : regular t) (q : Label)

def Converges (g : ℕ → R) (a : R) :=
  Tendsto (fun z : ℕ × Label => atR ht z.2 (g z.1)) (atTop ×ˢ 𝓝 q) (𝓝 (atR ht q a))

structure TwoJet (g : ℕ → Form) (a : Form) : Prop where
  val : ∀ i j, Converges ht q (fun n => g n i j) (a i j)
  one : ∀ r i j, Converges ht q (fun n => dir r (g n i j)) (dir r (a i j))
  two : ∀ r u i j, Converges ht q (fun n => dir r (dir u (g n i j))) (dir r (dir u (a i j)))

variable {ht q}

theorem Converges.add {f g : ℕ → R} {a b : R}
    (hf : Converges ht q f a) (hg : Converges ht q g b) :
    Converges ht q (fun n => f n + g n) (a+b) := by
  simpa only [Converges,map_add] using Tendsto.add hf hg

theorem Converges.sub {f g : ℕ → R} {a b : R}
    (hf : Converges ht q f a) (hg : Converges ht q g b) :
    Converges ht q (fun n => f n - g n) (a-b) := by
  simpa only [Converges,map_sub] using Tendsto.sub hf hg

theorem Converges.brackets {f : ℕ → Vec} {a : Vec}
    (h : ∀ i, Converges ht q (fun n => f n i) (a i)) (i j : Idx) :
    Converges ht q (fun n => bracket (f n) i j) (bracket a i j) := by
  simp only [Converges,bracket_eval]
  exact tendsto_finset_sum _ fun k _ => (show Tendsto _ _ _ from h k).mul_const _

theorem dir_bracket (r i j : Idx) (v : Vec) :
    dir r (bracket v i j) = bracket (fun k => dir r (v k)) i j := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [dir,bracket]

theorem dir_gamma (g : Form) (r i j k : Idx) :
    dir r (gamma g i j k) =
      dir r (dir i (g j k)) + dir r (dir j (g i k)) - dir r (dir k (g i j)) -
      bracket (fun l => dir r (g i l)) j k + bracket (fun l => dir r (g j l)) k i +
      bracket (fun l => dir r (g k l)) i j := by
  rw [← dir_bracket,← dir_bracket,← dir_bracket]
  fin_cases r <;> simp [dir,gamma]

variable {g : ℕ → Form} {a : Form}

theorem TwoJet.symbols (h : TwoJet ht q g a) (i j k : Idx) :
    Converges ht q (fun n => gamma (g n) i j k) (gamma a i j k) := by
  have hb (l r s : Idx) := Converges.brackets (f:=fun n => g n l) (a:=a l) (h.val l) r s
  exact (((((h.one i j k).add (h.one j i k)).sub (h.one k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.dsymbols (h : TwoJet ht q g a) (r i j k : Idx) :
    Converges ht q (fun n => dir r (gamma (g n) i j k)) (dir r (gamma a i j k)) := by
  have hb (l u s : Idx) := Converges.brackets (f:=fun n v => dir r (g n l v))
    (a:=fun v => dir r (a l v)) (h.one r l) u s
  simp only [dir_gamma]
  exact (((((h.two r i j k).add (h.two r j i k)).sub (h.two r k i j)).sub
    (hb i j k)).add (hb j k i)).add (hb k i j)

theorem TwoJet.derivativePart (h : TwoJet ht q g a) (i j k l : Idx) :
    Converges ht q (fun n => linear (g n) i j k l) (linear a i j k l) :=
  ((h.dsymbols i j l k).sub (h.dsymbols j i l k)).sub
    (Converges.brackets (f:=fun n m => gamma (g n) m l k) (a:=fun m => gamma a m l k)
      (fun m => h.symbols m l k) i j)

theorem TwoJet.packet (h : TwoJet ht q g a) :
    Tendsto (fun z : ℕ × Label => read ht z.2 (g z.1))
      (atTop ×ˢ 𝓝 q) (𝓝 (read ht q a)) := by
  unfold read
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.val i j
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => h.symbols i j k
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => h.derivativePart i j k l

end Twisted.Pass
end

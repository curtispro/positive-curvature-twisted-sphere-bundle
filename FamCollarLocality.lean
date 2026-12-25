import FamCollarModel

/-! Locality in radial time, including the derivative of the raised
symbols on the cylinder. No sign or invertibility is needed here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Twisted.FamCollar
open Geo Geo.Koszul Filter Topology

def Agree (t : ℝ) (g k : Form) : Prop :=
  ∀ᶠ x in 𝓝 t, ∀ hx : regular x, ∀ p : Label, atMat hx p g = atMat hx p k

variable {t : ℝ} {g k : Form} (h : Agree t g k) (ht : regular t) (q : Label)

theorem path_radial (t : ℝ) (q : Label) (i : Idx) :
    Tendsto (fun s => (framePath t q i s).1) (𝓝 0) (𝓝 t) := by
  simpa only [framePath_zero] using (framePath_hasDerivAt t q i).continuousAt.fst.tendsto

include h ht

theorem Agree.entry (i j : Idx) : atR ht q (g i j) = atR ht q (k i j) :=
  congrArg (fun A => A i j) (h.self_of_nhds ht q)

theorem Agree.direction (i j l : Idx) :
    atR ht q (dir i (g j l)) = atR ht q (dir i (k j l)) := by
  have he : pathEntry t q i (g j l) =ᶠ[𝓝 0] pathEntry t q i (k j l) := by
    filter_upwards [path_regular ht q i,(path_radial t q i).eventually h] with s hs hA
    rw [pathEntry,pathEntry,dif_pos hs,dif_pos hs]
    exact congrArg (fun A => A j l) (hA hs (pathLabel q i s))
  exact (pathEntry_jet ht q i _).2.unique
    ((pathEntry_jet ht q i _).2.congr_of_eventuallyEq he)

theorem Agree.symbols (i j l : Idx) :
    atR ht q (gamma g i j l) = atR ht q (gamma k i j l) := by
  simp only [gamma,map_add,map_sub,bracket_eval,h.direction ht q,h.entry ht q]

theorem Agree.raised_eq (i j : Idx) :
    raised ht q g i j = raised ht q k i j := by
  simp only [raised,first_at,h.symbols ht q,h.self_of_nhds ht q]

theorem Agree.path_eq (i j l : Idx) :
    raisedPath t q g i j l =ᶠ[𝓝 0] raisedPath t q k i j l := by
  have he : ∀ᶠ x in 𝓝 t, Agree x g k := eventually_eventually_nhds.mpr h
  filter_upwards [path_regular ht q i,(path_radial t q i).eventually he] with s hs hA
  rw [raisedPath,raisedPath,dif_pos hs,dif_pos hs]
  exact hA.raised_eq hs _ _ _

theorem Agree.twice (i j l : Idx) :
    nablaTwice ht q g i j l = nablaTwice ht q k i j l := by
  simp only [nablaTwice,(h.path_eq ht q i j l).deriv_eq,h.raised_eq ht q]

theorem Agree.riemann_eq : riemann ht q g = riemann ht q k := by
  funext i j l m
  simp only [riemann,h.twice ht q,h.raised_eq ht q,Koszul.lower,h.self_of_nhds ht q]

theorem Agree.values_eq : sectionalValues ht q g = sectionalValues ht q k := by
  simp only [sectionalValues,h.riemann_eq ht q,area,graphPair,h.self_of_nhds ht q]

end Twisted.FamCollar
end

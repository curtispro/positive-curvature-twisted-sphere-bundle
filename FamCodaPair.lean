import FamCodaSymmetry
import FamActualTest
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
namespace Twisted.PacketChart
open Atlas Hopf Hopf.AngularCharts Geo Geo.Koszul Pass Filter Topology

variable {g : Atlas.Tensor}
namespace Link
variable {A : ℝ → Label ≃ Label} {c : Chart} {t : ℝ} {q : Label} {m : Form}
    (L : Link A c g m) (ht : regular t) (hx : Patch A c t q)
    (hs : Function.Surjective (assemble (fixedMap A c) (t,q.val))) (hd : (atMat ht q m).det ≠ 0)
local notation "φ" => (fixedMap A c)
local notation "y" => (t,q.val)
include L ht hx hs hd

theorem plane_pair (a b v w : PointVec) :
    Pass.pairing (read ht q m) a b v w =
      R4 g (inverseField g) c (φ y) (assemble φ y a) (assemble φ y b)
        (assemble φ y v) (assemble φ y w) := by
  let f := R4 g (inverseField g) c (φ y)
  have hh (i j : Idx) :
      wedgeEval v w (curv (read ht q m) i j) =
        f (d i φ y) (d j φ y) (assemble φ y v) (assemble φ y w) := by
    have he : curv (read ht q m) i j = fun k l => f (d i φ y) (d j φ y) (d k φ y) (d l φ y) :=
      funext fun k => funext fun l => L.curvature ht hx hs hd i j k l
    rw [he]
    exact wedge_eval φ y (f (d i φ y) (d j φ y)) (swap₂ _ _ _ _) (fun p l =>
      linear₂ L.metric c _ φ y p _ _ l) v w
  simp only [Pass.pairing,hh]
  exact wedge_eval φ y (fun x u => f x u (assemble φ y v) (assemble φ y w))
    (fun _ _ => swap₁ L.metric _ _ _ _ _ _) (fun _ _ => linear₁ _ _ _ _ _ _ _ _) a b

end Link
end Twisted.PacketChart
end

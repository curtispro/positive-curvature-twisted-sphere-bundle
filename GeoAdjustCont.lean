import GeoAdjust

/-! Joint continuity of the rescaled curvature expression at zero parameter.
No inverse with a vanishing denominator is introduced by this rescaling. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Twisted.Geo.Koszul
open Filter Topology

private theorem sixEval_cont (z : Six) (u : ℝ × Six → Six)
    (A : ℝ × Six → Idx → Idx → ℝ)
    (hu : ∀ i, ContinuousAt (fun p => u p i) (0,z))
    (hA : ∀ i j, ContinuousAt (fun p => A p i j) (0,z)) :
    ContinuousAt (fun p => sixEval (u p) (A p)) (0,z) := by
  unfold sixEval
  repeat' first | apply ContinuousAt.add | exact (hu _).mul (hA _ _)

private theorem sixSquare_cont (z : Six) (u : ℝ × Six → Six)
    (A : ℝ × Six → Components)
    (hu : ∀ i, ContinuousAt (fun p => u p i) (0,z))
    (hA : ∀ i j k l, ContinuousAt (fun p => A p i j k l) (0,z)) :
    ContinuousAt (fun p => sixSquare (u p) (A p)) (0,z) :=
  sixEval_cont z u (fun p i j => sixEval (u p) (A p i j)) hu
    (fun i j => sixEval_cont z u (fun p => A p i j) hu (hA i j))

theorem scaledForm_cont {t : ℝ} (ht : regular t) (q : Label) (v : Form) (c : ℝ) (z : Six) :
    ContinuousAt (fun p : ℝ × Six => scaledForm ht q v c p.1 p.2) (0,z) := by
  have hz (i : Fin 6) : ContinuousAt (fun p : ℝ × Six => p.2 i) (0,z) :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hh : ContinuousAt (fun p : ℝ × Six => flatProfile ht q v p.1) (0,z) :=
    (flat_cont ht q v).comp (f:=fun p : ℝ × Six => p.1) (x:=((0:ℝ),z)) continuousAt_fst
  have hr (k l : Idx) : ContinuousAt (fun p : ℝ × Six => rowProfile ht q v k l p.1) (0,z) :=
    (row_cont ht q v k l).comp (f:=fun p : ℝ × Six => p.1) (x:=((0:ℝ),z)) continuousAt_fst
  have hA (i j k l : Idx) : ContinuousAt
      (fun p : ℝ × Six => curvature ht q (family v p.1) i j k l) (0,z) :=
    (curvature_cont ht q v i j k l).comp (f:=fun p : ℝ × Six => p.1) (x:=((0:ℝ),z)) continuousAt_fst
  have hg (i j : Idx) : ContinuousAt
      (fun p : ℝ × Six => atMat ht q (family v p.1) i j) (0,z) := by
    simp only [atMat,Matrix.of_apply,family,map_add,map_mul,scalar_at]
    fun_prop
  have h₁ := sixSquare_cont z (fun p => flatScale 0 p.2)
    (fun p => curvature ht q (family v p.1))
    (by intro i; fin_cases i <;> simp [flatScale] <;> fun_prop) hA
  have h₂ := sixSquare_cont z (fun p => restScale p.1 p.2)
    (fun p => gramCurv (atMat ht q (family v p.1)))
    (by intro i; fin_cases i <;> simp [restScale] <;> fun_prop)
    (fun i j k l => ((hg i k).mul (hg j l)).sub ((hg i l).mul (hg j k)))
  unfold scaledForm adjust
  refine ContinuousAt.sub (ContinuousAt.sub (ContinuousAt.add
    (ContinuousAt.add (hh.mul ((hz 0).pow 2)) ?_) h₁) ?_) (continuousAt_const.mul h₂)
  · exact (continuousAt_const.mul (hz 0)).mul
      (((((hr 2 1).mul (hz 3)).add ((hr 3 1).mul (hz 4))).sub
        ((hr 2 0).mul (hz 1))).sub ((hr 3 0).mul (hz 2)))
  · exact ((hA 0 1 2 3).add (hA 2 3 0 1)).mul
      (((hz 1).mul (hz 4)).sub ((hz 2).mul (hz 3)))

end Twisted.Geo.Koszul
end

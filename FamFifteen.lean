import FamPointwise

/-! Fifteen slope values determine the minimized coefficient. -/
noncomputable section
set_option autoImplicit false
namespace Twisted.Weighted.Graph
open ScaledBlocks Filter Topology

def axis (i : Fin 4) : schurSpace :=
  ⟨Pi.single (![0,1,2,4] i) 1,by
    change (Pi.single (![0,1,2,4] i) (1:ℝ) : Vec) 3 = 0
    fin_cases i <;> simp⟩

def coords (v : schurSpace) (i : Fin 4) : ℝ := v.val (![0,1,2,4] i)

theorem expansion (v : schurSpace) : ∑ i, coords v i • (axis i).val = v.val := by
  have h : v.val 3 = 0 := v.property
  funext j
  fin_cases j <;> simp [Fin.sum_univ_four,coords,axis,Pi.single_apply,h]

theorem lin_eval (g : Graph) (u : schurSpace) :
    mixedRow g.p.H u.val = (g.poly u - g.poly (-u))/4 := by
  simp [poly]; ring

theorem cross_eval (g : Graph) (u v : schurSpace) :
    g.p.B u.val v.val = (g.poly (u+v) - g.poly u - g.poly v + g.poly 0)/2 := by
  simp [poly,g.symm v.val u.val]
  ring

theorem diag_eval (g : Graph) (u : schurSpace) :
    g.p.B u.val u.val = (g.poly u + g.poly (-u))/2 - g.poly 0 := by
  simp [poly]; ring

theorem reconstruction (g : Graph) (u : schurSpace) :
    g.poly u = g.poly 0 +
        (∑ i, ∑ j, coords u i * coords u j * g.p.B (axis i).val (axis j).val) +
        2 * (∑ i, coords u i * mixedRow g.p.H (axis i).val) := by
  have h : g.poly 0 = g.p.fixed := by simp [poly]
  rw [h,poly,← expansion u]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc]

  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [g.symm (axis i).val (axis j).val]

variable {I : Type*} {l : Filter I} {f : I → Graph} {g : Graph}

def Test (f : I → Graph) (l : Filter I) (g : Graph) (v : schurSpace) :=
  Tendsto (fun i => (f i).poly v) l (𝓝 (g.poly v))

structure Samples (f : I → Graph) (l : Filter I) (g : Graph) : Prop where
  origin : Test f l g 0
  positive : ∀ i, Test f l g (axis i)
  negative : ∀ i, Test f l g (-axis i)
  mixed : ∀ i j, i < j → Test f l g (axis i + axis j)

theorem Samples.cross (h : Samples f l g) (i j : Fin 4) :
    Tendsto (fun r => (f r).p.B (axis i).val (axis j).val) l
      (𝓝 (g.p.B (axis i).val (axis j).val)) := by
  by_cases he : i = j
  · subst j
    simp_rw [diag_eval]
    exact (((h.positive i).add (h.negative i)).div_const 2).sub h.origin
  have hm : Test f l g (axis i + axis j) := by
    rcases lt_or_gt_of_ne he with hi|hi
    · exact h.mixed _ _ hi
    · rw [add_comm]; exact h.mixed _ _ hi
  simp_rw [cross_eval]
  exact (((hm.sub (h.positive i)).sub (h.positive j)).add h.origin).div_const 2

theorem Samples.all (h : Samples f l g) (v : schurSpace) : Test f l g v := by
  unfold Test
  simp_rw [reconstruction _ v]
  refine Tendsto.add (Tendsto.add h.origin ?_) (tendsto_const_nhds.mul ?_)
  · apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    exact fun j _ => tendsto_const_nhds.mul (h.cross i j)
  · apply tendsto_finset_sum
    intro i _
    simp_rw [lin_eval]
    exact tendsto_const_nhds.mul (((h.positive i).sub (h.negative i)).div_const 4)

theorem fifteen (h : Samples f l g) :
    Tendsto (fun i => (f i).p.value) l (𝓝 g.p.value) := tendsto h.all

end Twisted.Weighted.Graph
end

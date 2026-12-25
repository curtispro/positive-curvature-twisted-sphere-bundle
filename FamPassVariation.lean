import FamPassReference

/-! Assembly of the entire first variation in the spin frame, including the
normal block. Both mixed pole terms cancel their profile subtractions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Twisted.Pass
open Schedule Spin Glide Filter Topology Geo Geo.Koszul
open First9 (width)

variable {u ρ B : ℝ} {Q : ℕ → ℝ → Prop} {Y : Adaptive u ρ B Q} (e : Y.Active)

def firstField (n : ℕ) : Form := fun i j =>
  (smoothR (liftAt_smooth Y n .minus i j) + smoothR (liftAt_smooth Y n .plus i j)) +
    liftR (tt_reg e n) * scalar (unitFrame i).dt * scalar (unitFrame j).dt +
    mixForm (sq_pos_of_pos Y.hu) (amplitude n) width i j

def firstBase (Y : Adaptive u ρ B Q) : Form := fun i j =>
  (smoothR (liftBase_smooth Y .minus i j) + smoothR (liftBase_smooth Y .plus i j)) +
    (physical width).h * scalar (unitFrame i).dt * scalar (unitFrame j).dt +
    mixForm (sq_pos_of_pos Y.hu) 0 width i j

theorem firstBase_eq (Y : Adaptive u ρ B Q) :
    firstBase Y = variation (physical width) normalBlock := by
  funext i j
  apply extR
  intro t ht q
  simp only [firstBase,map_add,map_mul,scalar_at,read_smoothR,left_base,right_base Y,mixForm_base,
    Mix.ki,Mix.kj,physical,atR_lift]
  fin_cases i <;> fin_cases j <;>
    simp [unitFrame,variation,normalBlock,First9.ii,First9.jj,Geo.kk,Kernel9.kXX]

variable {t : ℝ} (ht : regular t) (q : Label)

theorem first_scalar (i j : Idx) :
    ScalarJet ht q (fun n => firstField e n i j) (firstBase Y i j) := by
  have hl := pole_limit Y .minus i j ht q
  have hr := pole_limit Y .plus i j ht q
  have hd (k : Idx) := fixed_scalar ht q (scalar (unitFrame k).dt)
  exact ((hl.add hr).add (((TT_limit e ht q).mul (hd i)).mul (hd j))).add
    (mix_limit (sq_pos_of_pos Y.hu) ht q width i j)

theorem first_limit : TwoJet ht q (firstField e) (variation (physical width) normalBlock) := by
  rw [← firstBase_eq Y]
  have h := first_scalar e ht q
  exact ⟨fun i j => (h i j).val,fun k i j => (h i j).one k,
    fun a b i j => (h i j).two a b⟩

end Twisted.Pass
end

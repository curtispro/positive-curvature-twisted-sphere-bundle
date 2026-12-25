import FamRealMetricModel

/-! The background for the chosen data, with the original chart and
    first variation of FamGap.lean, for every positive flattening width. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Twisted.Schedule.Spin.Adaptive.Active
open Glide Metric10
variable {u ρ B ε b : ℝ} {P : ℕ → ℝ → Prop} {Y : Adaptive u ρ B P}

def background (e : Y.Active) (n : ℕ) (ε b : ℝ) : Atlas.Tensor :=
  Metric10.metric ((Y.x n).tiltData (bound Y n)) (e.A n) ε b

theorem background_metric (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b) :
    Atlas.IsMetric (e.background n ε b) (Atlas.inverseField (e.background n ε b)) :=
  Metric10.isMetric (sq_pos_of_pos (Y.x n).hu) (e.diffeo n).1 (e.diffeo n).2
    ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (bound Y n)) hε hb

def background_model (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b)
    (T : Tensors) (hT : T.g n = e.background n ε b) :
    Background.Model (datum e T n) :=
  Metric10.model (G:=(Y.x n).tiltData (bound Y n))
    (sq_pos_of_pos (Y.x n).hu) (e.diffeo n).1 (e.diffeo n).2 (n+3) (by omega)
    hT rfl ((Y.x n).tiltEnds (bound Y n) (e.rot n .minus) (e.rot n .plus))
    (plan_strict (Y.x n) (bound Y n)) hε hb

theorem background_exists (e : Y.Active) (hε : 0 < ε) (hb : 0 < b)
    (k : ℕ → Atlas.Tensor) (Z : ℕ → Weighted.Probe.Domain → Weighted.Probe) :
    ∃ g : ℕ → Atlas.Tensor, ∀ n, Nonempty (Background.Model (datum e ⟨g,k,Z⟩ n)) :=
  ⟨fun n => e.background n ε b,fun n => ⟨e.background_model n hε hb _ rfl⟩⟩

theorem background_open (e : Y.Active) (n : ℕ) (hε : 0 < ε) (hb : 0 < b)
    {k : Atlas.Tensor} (hk : Atlas.Variation k) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ s : ℝ, |s| < radius →
      Atlas.IsMetric (Atlas.family (e.background n ε b) (e.first n) k s)
        (Atlas.inverseField (Atlas.family (e.background n ε b) (e.first n) k s)) :=
  (e.background_metric n hε hb).open_family (e.variation n) hk

end Twisted.Schedule.Spin.Adaptive.Active
end


import FamPassOrdinaryAssembly
import FamPolarRowsResult

/-! The uniform ordinary estimate holds in the actual six by six probe.
    The assembly has no remaining chart or curvature hypotheses. -/
set_option autoImplicit false
namespace Twisted.Inward
open TiltBound (Valid)

theorem ordinary_bound {u ρ ε : ℝ} (hu : 0 < u) (he : Valid ε) : OrdinaryBound u ρ he := by
  obtain ⟨C,_,δ,hd,h⟩ := Metric10.PolarRows.ordinary hu
  exact ordinary_of_chart (C:=C) hd h he

theorem standard_target : Atlas.StandardTarget :=
  standard_of_ordinary ordinary_bound

end Twisted.Inward

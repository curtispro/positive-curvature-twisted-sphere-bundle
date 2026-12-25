import GeoJet
import StepLeft

/-! Cancellation of all singular scalar products in the physical KK component. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Twisted.Boundary5
open Kernel9 Gauge9 First9
open Filter Topology
open scoped ContDiff

def uncancelled (t L M N O F A B U V D E C Z Y H KF IF JF KB : ℝ) :=
  let c := -G₁ t * U + C
  let d := -G₂ t * V
  let kc := -G₁ t * D + Z
  let kd := -G₂ t * E
  let S₁ := t^2*(-Z) + t^3*quadCoeff t L N O D V Z
  let S₂ := t*H + (t*(2*Y) + t^3*linCoeff t M N O E U C)
  A*F + (-t*B)*(t*KF) + c*(t*IF) + d*(t*JF) +
    2*(kc-2*d)*S₁ + 2*(kd+2*c)*S₂ + 2*(-t*KB)*(t*F)

def residue (t L M N O F B U V D E C Z Y H KF IF JF KB : ℝ) :=
  let R := quadCoeff t L N O D V Z
  let S := linCoeff t M N O E U C
  let m := 1+t^2*O
  (-(B*KF)) - N*U*(IF+4*H+8*Y) - m*V*JF
    - 2*(Z-t*N*D)*Z + 2*(D+t*Z-t^2*N*D)*R + 4*t*m*V*(-Z+t*R)
    - 2*m*E*(H+2*Y+t^2*S) + 4*(U+t*C-t^2*N*U)*S - 2*KB*F

theorem cancel_poles {t L M N O : ℝ} (ht : 0 < t) (h₃ : G₁ t = -1/t + t*N)
    (h₄ : G₂ t = t+t^3*O) (F A B U V D E C Z Y H Q KF IF JF KB : ℝ)
    (h : H = (Q-IF)/4) :
    uncancelled t L M N O F A B U V D E C Z Y H KF IF JF KB =
    A*F+U*(Q+8*Y) + t*(C*(Q+8*Y)-2*Z*D) + t^2*residue t L M N O F B U V D E C Z Y H KF IF JF KB := by
  simp only [uncancelled,residue,h₃,h₄]
  rw [show Q = IF+4*H by linarith]
  field_simp
  ring

variable {L M N O : ℝ → ℝ} {F B U V D E C Z Y H KF IF JF KB : Label → ℝ}

theorem residue_smooth
    (hL : ContDiffAt ℝ ∞ L 0) (hM : ContDiffAt ℝ ∞ M 0)
    (hN : ContDiffAt ℝ ∞ N 0) (hO : ContDiffAt ℝ ∞ O 0)
    (hF : SmoothLabel F) (hB : SmoothLabel B) (hU : SmoothLabel U) (hV : SmoothLabel V)
    (hD : SmoothLabel D) (hE : SmoothLabel E) (hC : SmoothLabel C) (hZ : SmoothLabel Z)
    (hY : SmoothLabel Y) (hH : SmoothLabel H) (hKF : SmoothLabel KF) (hIF : SmoothLabel IF)
    (hJF : SmoothLabel JF) (hKB : SmoothLabel KB) :
    SmoothZero (fun t p => residue t (L t) (M t) (N t) (O t)
      (F p) (B p) (U p) (V p) (D p) (E p) (C p) (Z p) (Y p) (H p) (KF p) (IF p) (JF p) (KB p)) := by
  have T := SmoothZero.radial (f:=fun t => t) contDiffAt_id
  have T₂ := T.pow 2
  have T₄ := T.pow 4
  have one := SmoothZero.const 1
  have two := SmoothZero.const 2
  have four := SmoothZero.const 4
  have eight := SmoothZero.const 8
  have sL := SmoothZero.radial hL
  have sM := SmoothZero.radial hM
  have sN := SmoothZero.radial hN
  have sO := SmoothZero.radial hO
  have sF := SmoothZero.label hF
  have sB := SmoothZero.label hB
  have sU := SmoothZero.label hU
  have sV := SmoothZero.label hV
  have sD := SmoothZero.label hD
  have sE := SmoothZero.label hE
  have sC := SmoothZero.label hC
  have sZ := SmoothZero.label hZ
  have sY := SmoothZero.label hY
  have sH := SmoothZero.label hH
  have sKF := SmoothZero.label hKF
  have sIF := SmoothZero.label hIF
  have sJF := SmoothZero.label hJF
  have sKB := SmoothZero.label hKB
  have hR := ((((sN.sub sL).add ((T₂.mul sL).mul sN)).mul sD).add
    ((two.mul (((sO.sub one).sub (T₂.mul (sL.add sO))).sub ((T₄.mul sL).mul sO))).mul sV)).sub
      ((T.mul sL).mul sZ)
  have hS := ((((sO.add (T₂.mul sM)).add ((T₄.mul sM).mul sO)).mul sE).add
    (((two.mul sM).mul (one.neg.add (T₂.mul sN))).mul sU)).sub (((two.mul T).mul sM).mul sC)
  have hm := one.add (T₂.mul sO)
  have q₁ := (((sB.mul sKF).neg).sub
    ((sN.mul sU).mul ((sIF.add (four.mul sH)).add (eight.mul sY)))).sub
    ((hm.mul sV).mul sJF)
  have q₂ := (q₁.sub ((two.mul (sZ.sub ((T.mul sN).mul sD))).mul sZ)).add
    ((two.mul ((sD.add (T.mul sZ)).sub ((T₂.mul sN).mul sD))).mul hR)
  have q₃ := (q₂.add ((((four.mul T).mul hm).mul sV).mul
    (sZ.neg.add (T.mul hR)))).sub
      (((two.mul hm).mul sE).mul ((sH.add (two.mul sY)).add (T₂.mul hS)))
  exact (q₃.add ((four.mul ((sU.add (T.mul sC)).sub ((T₂.mul sN).mul sU))).mul hS)).sub
    ((two.mul sKB).mul sF)

end Twisted.Boundary5
end

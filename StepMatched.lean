import StepRealMoments

noncomputable section
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Matched collar estimates for the Section 5 curvature correction

The leading radial terms are t²A and tB. The two remainders need only
weighted bounds on their jets, allowing their dependence on a shrinking
matching width. All angular derivatives in this file are taken at fixed t.
-/

namespace Twisted.PolarCalculation
open Radial.Scaled Filter Topology

def leftW₁ (A : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (σ t : ℝ) := t^2*A σ + t^3*R σ t
def leftW₂ (B : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (σ t : ℝ) := t*B σ + t^3*S σ t

def dAngle (u : ℝ → ℝ → ℝ) (σ t : ℝ) := deriv (fun z => u z t) σ
def dTime (u : ℝ → ℝ → ℝ) (σ t : ℝ) := deriv (u σ) t

structure CircleJet (D σ : ℝ) (A : ℝ → ℝ) : Prop where
  diff : DifferentiableAt ℝ A σ
  val : |A σ| ≤ D
  ang : |deriv A σ| ≤ D

structure RemainderJet (D σ t : ℝ) (R : ℝ → ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 (Function.uncurry R) (σ,t)
  val : |R σ t| ≤ D
  radial : |t*dTime R σ t| ≤ D
  radial2 : |t^2*dTime (dTime R) σ t| ≤ D
  ang : |dAngle R σ t| ≤ D
  mixed : |t*dTime (dAngle R) σ t| ≤ D

def MetricJet (D t : ℝ) : Prop :=
  ∃ l l' m m' n : ℝ,
    f₁ t = t*(1+t^2*l) ∧ deriv f₁ t = 1+t^2*l' ∧
    f₂ t = 1+t^2*m ∧ deriv f₂ t = t*m' ∧ lam₃ t = t*n ∧
    |l| ≤ D ∧ |l'| ≤ D ∧ |m| ≤ D ∧ |m'| ≤ D ∧ |n| ≤ D

variable {D σ t : ℝ} {u : ℝ → ℝ → ℝ}

private theorem hasT (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) :
    HasDerivAt (u σ) (fderiv ℝ (Function.uncurry u) (σ,t) (0,1)) t :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t σ).prodMk (hasDerivAt_id' t))

private theorem hasK (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) :
    HasDerivAt (fun z => u z t) (fderiv ℝ (Function.uncurry u) (σ,t) (1,0)) σ :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) σ
    ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t))

private theorem hess (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) (v : ℝ × ℝ) :
    HasFDerivAt (fun z => fderiv ℝ (Function.uncurry u) z v)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (σ,t) |>.flip v) (σ,t) := by
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  simpa using hd.clm_apply (hasFDerivAt_const v (σ,t))

theorem second_jet (h : ContDiffAt ℝ 2 (Function.uncurry u) (σ,t)) :
    HasDerivAt (dTime u σ) (dTime (dTime u) σ t) t ∧
    HasDerivAt (dAngle u σ) (dTime (dAngle u) σ t) t ∧
    HasDerivAt (fun z => dTime u z t) (dTime (dAngle u) σ t) σ := by
  have ht := (hasDerivAt_const t σ).prodMk (hasDerivAt_id' t)
  have hk := (hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t)
  have et := ht.continuousAt.eventually (h.eventually (by norm_num))
  have ek := hk.continuousAt.eventually (h.eventually (by norm_num))
  have h₁ := ((hess h (0,1)).comp_hasDerivAt t ht).congr_of_eventuallyEq
    (f₁ := dTime u σ) (by filter_upwards [et] with y hy using (hasT hy).deriv)
  have h₂ := ((hess h (1,0)).comp_hasDerivAt t ht).congr_of_eventuallyEq
    (f₁ := dAngle u σ) (by filter_upwards [et] with y hy using (hasK hy).deriv)
  have h₃ := ((hess h (0,1)).comp_hasDerivAt σ hk).congr_of_eventuallyEq
    (f₁ := fun z => dTime u z t) (by filter_upwards [ek] with y hy using (hasT hy).deriv)
  refine ⟨h₁.differentiableAt.hasDerivAt, h₂.differentiableAt.hasDerivAt, ?_⟩
  unfold dTime
  rw [h₂.deriv]
  exact h₃.congr_deriv (h.isSymmSndFDerivAt (by norm_num) (1,0) (0,1))

private structure SpinJet (w : ℝ → ℝ → ℝ) (σ t d dd k dk : ℝ) : Prop where
  radial : HasDerivAt (w σ) d t
  radial2 : HasDerivAt (dTime w σ) dd t
  ang : dAngle w σ t = k
  tk : HasDerivAt (dAngle w σ) dk t
  kt : HasDerivAt (fun z => dTime w z t) dk σ

private def expansion (A B : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (σ t : ℝ) :=
  t^2*A σ + t*B σ + t^3*R σ t

private theorem expansion_jet {A B : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (ha : DifferentiableAt ℝ A σ) (hb : DifferentiableAt ℝ B σ)
    (h : ContDiffAt ℝ 2 (Function.uncurry R) (σ,t)) :
    SpinJet (expansion A B R) σ t
      (2*t*A σ + B σ + (3*t^2*R σ t + t^3*dTime R σ t))
      (2*A σ + 6*t*R σ t + 6*t^2*dTime R σ t + t^3*dTime (dTime R) σ t)
      (t^2*deriv A σ + t*deriv B σ + t^3*dAngle R σ t)
      (2*t*deriv A σ + deriv B σ + (3*t^2*dAngle R σ t + t^3*dTime (dAngle R) σ t)) := by
  have hi := hasDerivAt_id' t
  have h₁ (z t : ℝ) (hz : ContDiffAt ℝ 2 (Function.uncurry R) (z,t)) :
      HasDerivAt (expansion A B R z)
        (2*t*A z + B z + (3*t^2*R z t + t^3*dTime R z t)) t := by
    have hi := hasDerivAt_id' t
    have du : HasDerivAt (R z) (dTime R z t) t := (hasT hz).differentiableAt.hasDerivAt
    apply ((((hi.fun_pow 2).mul_const (A z)).add (hi.mul_const (B z))).add
      ((hi.fun_pow 3).fun_mul du)).congr_deriv
    norm_num
  have h₂ (r : ℝ) (hr : ContDiffAt ℝ 2 (Function.uncurry R) (σ,r)) :
      dAngle (expansion A B R) σ r =
      r^2*deriv A σ + r*deriv B σ + r^3*dAngle R σ r :=
    (((ha.hasDerivAt.const_mul (r^2)).add (hb.hasDerivAt.const_mul r)).add
      ((hasK hr).differentiableAt.hasDerivAt.const_mul (r^3))).deriv
  obtain ⟨htt,htk,hkt⟩ := second_jet h
  have hu : HasDerivAt (R σ) (dTime R σ t) t := (hasT h).differentiableAt.hasDerivAt
  have hv : HasDerivAt (fun z => R z t) (dAngle R σ t) σ := (hasK h).differentiableAt.hasDerivAt
  have et := ((hasDerivAt_const t σ).prodMk hi).continuousAt.eventually (h.eventually (by norm_num))
  have ek := ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t)).continuousAt.eventually
    (h.eventually (by norm_num))
  refine ⟨h₁ σ t h, ?_, h₂ t h, ?_, ?_⟩
  · have hp := ((((hi.const_mul 2).mul_const (A σ)).add_const (B σ)).add
      ((((hi.fun_pow 2).const_mul 3).fun_mul hu).add ((hi.fun_pow 3).fun_mul htt)))
    apply (hp.congr_deriv _).congr_of_eventuallyEq
    · filter_upwards [et] with y hy
      exact (h₁ σ y hy).deriv
    · norm_num
      poly_close
  · have hp := ((((hi.fun_pow 2).mul_const (deriv A σ)).add (hi.mul_const (deriv B σ))).add
      ((hi.fun_pow 3).fun_mul htk))
    apply (hp.congr_deriv _).congr_of_eventuallyEq
    · filter_upwards [et] with y hy using h₂ y hy
    · norm_num
  · have hp := (((ha.hasDerivAt.const_mul (2*t)).add hb.hasDerivAt).add
      ((hv.const_mul (3*t^2)).add (hkt.const_mul (t^3))))
    apply hp.congr_of_eventuallyEq
    filter_upwards [ek] with y hy using (h₁ y t hy).deriv

/-- The divisions in a left collar cancel against the matching terms
before the inverse block estimate. In particular the spin contribution
to the first G entry vanishes to order one, even when A varies. -/
private theorem collar_formula {v : ℝ → ℝ → ℝ}
    (ht : regular t) (F G L M N U V dU dV a' K J P dP k k' z : ℝ)
    (hf : f₁ t = t*F) (hg : f₂ t = G) (hl : deriv f₁ t = F+t^2*L)
    (hm : deriv f₂ t = t*M) (hn : lam₃ t = t*N)
    (hu : SpinJet u σ t (t*U) (U+t*dU) k (t*(2*a'+t*K)))
    (hv : SpinJet v σ t V (t*dV) k' J)
    (hp : k-2*v σ t = t*P) (hd : t*(2*a'+t*K)-2*V = P+t*(a'+t*dP))
    (hz : k'+2*u σ t = z) :
    spinQ u v σ t = jetQ t (U/(2*F)) (V/(2*G))
      ((dU*F-U*t*L)/(2*F^2))
      (((J+2*t*U)*G-z*t*M)/G^2 - (J/(2*G)+t*N*(U/(2*F))))
      (t*((dV*G-V*M)/(2*G^2)))
      (t*((dP*F-P*L)/F^2 - K/(2*F) + N*(V/(2*G)))) := by
  have h₁ := (f₁_pos ht).ne'
  have h₂ := (f₂_pos ht).ne'
  have h₃ := ht.1.ne'
  have h₄ : F ≠ 0 := right_ne_zero_of_mul (hf ▸ h₁ : t*F ≠ 0)
  have h₅ : G ≠ 0 := hg ▸ h₂
  have hd₁ := (f₁_derivative ht).differentiableAt.hasDerivAt
  have hd₂ := (f₂_derivative ht).differentiableAt.hasDerivAt
  have hB₁ : spinB f₁ u σ t = U/(2*F) := by
    rw [spinB,hu.radial.deriv,hf]
    field_simp
  have hB₂ : spinB f₂ v σ t = V/(2*G) := by
    rw [spinB,hv.radial.deriv,hg]
  have hE₁ : deriv (spinB f₁ u σ) t = (dU*F-U*t*L)/(2*F^2) := by
    have he := (hu.radial2.fun_div (hd₁.const_mul 2) (mul_ne_zero two_ne_zero h₁)).deriv
    change deriv (spinB f₁ u σ) t =
      ((U+t*dU)*(2*f₁ t)-deriv (u σ) t*(2*deriv f₁ t))/(2*f₁ t)^2 at he
    rw [he,hu.radial.deriv,hf,hl]
    field_simp
    poly_close
  have hE₂ : deriv (spinB f₂ v σ) t = t*((dV*G-V*M)/(2*G^2)) := by
    have he := (hv.radial2.fun_div (hd₂.const_mul 2) (mul_ne_zero two_ne_zero h₂)).deriv
    change deriv (spinB f₂ v σ) t =
      ((t*dV)*(2*f₂ t)-deriv (v σ) t*(2*deriv f₂ t))/(2*f₂ t)^2 at he
    rw [he,hv.radial.deriv,hg,hm]
    field_simp
  have hG₁ : spinG₁ u v σ t = t*((dP*F-P*L)/F^2 - K/(2*F) + N*(V/(2*G))) := by
    have hc := ((hu.tk.sub (hv.radial.const_mul 2)).fun_div hd₁ h₁).deriv
    change deriv (spinC₁ u v σ) t = ((t*(2*a'+t*K)-2*V)*f₁ t -
      (dAngle u σ t-2*v σ t)*deriv f₁ t)/(f₁ t)^2 at hc
    have hb : deriv (fun x => spinB f₁ u x t) σ = t*(2*a'+t*K)/(2*f₁ t) :=
      (hu.kt.div_const (2*f₁ t)).deriv
    rw [spinG₁,hc,hb,hu.ang,hB₂,hp,hd,hf,hl,hn]
    field_simp
    poly_close
  have hG₂ : spinG₂ u v σ t = ((J+2*t*U)*G-z*t*M)/G^2 - (J/(2*G)+t*N*(U/(2*F))) := by
    have hc := ((hv.tk.add (hu.radial.const_mul 2)).fun_div hd₂ h₂).deriv
    change deriv (spinC₂ u v σ) t = ((J+2*(t*U))*f₂ t -
      (dAngle v σ t+2*u σ t)*deriv f₂ t)/(f₂ t)^2 at hc
    have hb : deriv (fun x => spinB f₂ v x t) σ = J/(2*f₂ t) :=
      (hv.kt.div_const (2*f₂ t)).deriv
    rw [spinG₂,hc,hb,hv.ang,hB₁,hz,hg,hm,hn]
    poly_close
  rw [spinQ_jetQ,hB₁,hB₂,hE₁,hG₂,hE₂,hG₁]

private structure Pack (D : ℝ) where
  t : ℝ
  l : ℝ
  dl : ℝ
  m : ℝ
  dm : ℝ
  n : ℝ
  a : ℝ
  da : ℝ
  b : ℝ
  db : ℝ
  r : ℝ
  rt : ℝ
  rtt : ℝ
  rk : ℝ
  rkt : ℝ
  s : ℝ
  st : ℝ
  stt : ℝ
  sk : ℝ
  skt : ℝ
  ht : |t| ≤ 1
  hl : |l| ≤ D
  hdl : |dl| ≤ D
  hm : |m| ≤ D
  hdm : |dm| ≤ D
  hn : |n| ≤ D
  ha : |a| ≤ D
  hda : |da| ≤ D
  hb : |b| ≤ D
  hdb : |db| ≤ D
  hr : |r| ≤ D
  hrt : |rt| ≤ D
  hrtt : |rtt| ≤ D
  hrk : |rk| ≤ D
  hrkt : |rkt| ≤ D
  hs : |s| ≤ D
  hst : |st| ≤ D
  hstt : |stt| ≤ D
  hsk : |sk| ≤ D
  hskt : |skt| ≤ D
  lowF : 1/2 ≤ 1+t^2*l
  lowG : 1/2 ≤ 1+t^2*m

namespace Pack
private def F (x : Pack D) := 1+x.t^2*x.l
private def G (x : Pack D) := 1+x.t^2*x.m
private def L (x : Pack D) := x.dl-x.l
private def U (x : Pack D) := 2*x.a+x.t*(3*x.r+x.rt)
private def V (x : Pack D) := x.b+x.t^2*(3*x.s+x.st)
private def dU (x : Pack D) := 3*x.r+5*x.rt+x.rtt
private def dV (x : Pack D) := 6*x.s+6*x.st+x.stt
private def K (x : Pack D) := 3*x.rk+x.rkt
private def J (x : Pack D) := x.db+x.t^2*(3*x.sk+x.skt)
private def P (x : Pack D) := 0-2*x.b+x.t*x.da+x.t^2*(x.rk-2*x.s)
private def dP (x : Pack D) := 2*(x.rk-2*x.s)+x.rkt-2*x.st
private def z (x : Pack D) := x.t*x.db+x.t^3*x.sk+2*(x.t^2*x.a+x.t^3*x.r)
private def B1 (x : Pack D) := x.U/(2*x.F)
private def B2 (x : Pack D) := x.V/(2*x.G)
private def E1 (x : Pack D) := (x.dU*x.F-x.U*x.t*x.L)/(2*x.F^2)
private def E2 (x : Pack D) := (x.dV*x.G-x.V*x.dm)/(2*x.G^2)
private def G1 (x : Pack D) := (x.dP*x.F-x.P*x.L)/x.F^2-x.K/(2*x.F)+x.n*x.B2
private def G2 (x : Pack D) := ((x.J+2*x.t*x.U)*x.G-x.z*x.t*x.dm)/x.G^2-(x.J/(2*x.G)+x.t*x.n*x.B1)

private def Bdd (f : Pack D → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C

private theorem const (a : ℝ) : Bdd (D:=D) (fun _ => a) :=
  ⟨|a|,abs_nonneg _,fun _ => le_rfl⟩

variable {f g : Pack D → ℝ}

private theorem add (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x+g x) := by
  obtain ⟨A,ha,ha'⟩ := hf
  obtain ⟨B,hb,hb'⟩ := hg
  exact ⟨A+B,add_nonneg ha hb,fun x => (abs_add_le _ _).trans (add_le_add (ha' x) (hb' x))⟩

private theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x-g x) := by
  obtain ⟨A,ha,ha'⟩ := hf
  obtain ⟨B,hb,hb'⟩ := hg
  exact ⟨A+B,add_nonneg ha hb,fun x => (abs_sub _ _).trans (add_le_add (ha' x) (hb' x))⟩

private theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x*g x) := by
  obtain ⟨A,ha,ha'⟩ := hf
  obtain ⟨B,hb,hb'⟩ := hg
  refine ⟨A*B,mul_nonneg ha hb,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha' x) (hb' x) (abs_nonneg _) ha

private theorem pow (hf : Bdd f) (n : ℕ) : Bdd (fun x => f x^n) := by
  obtain ⟨A,ha,ha'⟩ := hf
  refine ⟨A^n,pow_nonneg ha _,fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha' x) _

private theorem div (hf : Bdd f) (hg : ∀ x, 1/4 ≤ g x) : Bdd (fun x => f x/g x) := by
  obtain ⟨A,ha,ha'⟩ := hf
  refine ⟨A/(1/4),by positivity,fun x => ?_⟩
  rw [abs_div]
  exact div_le_div₀ ha (ha' x) (by norm_num) ((hg x).trans (le_abs_self _))

private theorem raw {a : ℝ} (hf : ∀ x, |f x| ≤ a) : Bdd f :=
  ⟨|a|,abs_nonneg _,fun x => (hf x).trans (le_abs_self _)⟩

private theorem bt : Bdd (D:=D) Pack.t := raw (a:=1) ht
private theorem bl : Bdd (D:=D) l := raw (a:=D) hl
private theorem bdl : Bdd (D:=D) dl := raw (a:=D) hdl
private theorem bm : Bdd (D:=D) m := raw (a:=D) hm
private theorem bdm : Bdd (D:=D) dm := raw (a:=D) hdm
private theorem bn : Bdd (D:=D) n := raw (a:=D) hn
private theorem ba : Bdd (D:=D) a := raw (a:=D) ha
private theorem bda : Bdd (D:=D) da := raw (a:=D) hda
private theorem bb : Bdd (D:=D) b := raw (a:=D) hb
private theorem bdb : Bdd (D:=D) db := raw (a:=D) hdb
private theorem br : Bdd (D:=D) r := raw (a:=D) hr
private theorem brt : Bdd (D:=D) rt := raw (a:=D) hrt
private theorem brtt : Bdd (D:=D) rtt := raw (a:=D) hrtt
private theorem brk : Bdd (D:=D) rk := raw (a:=D) hrk
private theorem brkt : Bdd (D:=D) rkt := raw (a:=D) hrkt
private theorem bs : Bdd (D:=D) s := raw (a:=D) hs
private theorem bst : Bdd (D:=D) st := raw (a:=D) hst
private theorem bstt : Bdd (D:=D) stt := raw (a:=D) hstt
private theorem bsk : Bdd (D:=D) sk := raw (a:=D) hsk
private theorem bskt : Bdd (D:=D) skt := raw (a:=D) hskt

private theorem bF : Bdd (D:=D) F :=
  (add (const 1) (mul (pow bt 2) bl))

private theorem bG : Bdd (D:=D) G :=
  (add (const 1) (mul (pow bt 2) bm))

private theorem bL : Bdd (D:=D) L :=
  (sub bdl bl)

private theorem bU : Bdd (D:=D) U :=
  (add (mul (const 2) ba) (mul bt (add (mul (const 3) br) brt)))

private theorem bV : Bdd (D:=D) V :=
  (add bb (mul (pow bt 2) (add (mul (const 3) bs) bst)))

private theorem bdU : Bdd (D:=D) dU :=
  (add (add (mul (const 3) br) (mul (const 5) brt)) brtt)

private theorem bdV : Bdd (D:=D) dV :=
  (add (add (mul (const 6) bs) (mul (const 6) bst)) bstt)

private theorem bK : Bdd (D:=D) K :=
  (add (mul (const 3) brk) brkt)

private theorem bJ : Bdd (D:=D) J :=
  (add bdb (mul (pow bt 2) (add (mul (const 3) bsk) bskt)))

private theorem bP : Bdd (D:=D) P :=
  (add (add (sub (const 0) (mul (const 2) bb)) (mul bt bda)) (mul (pow bt 2) (sub brk (mul (const 2) bs))))

private theorem bdP : Bdd (D:=D) dP :=
  (sub (add (mul (const 2) (sub brk (mul (const 2) bs))) brkt) (mul (const 2) bst))

private theorem bz : Bdd (D:=D) z :=
  (add (add (mul bt bdb) (mul (pow bt 3) bsk)) (mul (const 2) (add (mul (pow bt 2) ba) (mul (pow bt 3) br))))

private theorem bB1 : Bdd (D:=D) B1 :=
  (div (g := fun x => 2*x.F) bU (fun x => by have h : 1/2 ≤ x.F := x.lowF; nlinarith))

private theorem bB2 : Bdd (D:=D) B2 :=
  (div (g := fun x => 2*x.G) bV (fun x => by have h : 1/2 ≤ x.G := x.lowG; nlinarith))

private theorem bE1 : Bdd (D:=D) E1 :=
  (div (g := fun x => 2*x.F^2) (sub (mul bdU bF) (mul (mul bU bt) bL)) (fun x => by have h : 1/2 ≤ x.F := x.lowF; nlinarith))

private theorem bE2 : Bdd (D:=D) E2 :=
  (div (g := fun x => 2*x.G^2) (sub (mul bdV bG) (mul bV bdm)) (fun x => by have h : 1/2 ≤ x.G := x.lowG; nlinarith))

private theorem bG1 : Bdd (D:=D) G1 :=
  (add (sub (div (g := fun x => x.F^2) (sub (mul bdP bF) (mul bP bL)) (fun x => by have h : 1/2 ≤ x.F := x.lowF; nlinarith)) (div (g := fun x => 2*x.F) bK (fun x => by have h : 1/2 ≤ x.F := x.lowF; nlinarith))) (mul bn bB2))

private theorem bG2 : Bdd (D:=D) G2 :=
  (sub (div (g := fun x => x.G^2) (sub (mul (add bJ (mul (mul (const 2) bt) bU)) bG) (mul (mul bz bt) bdm)) (fun x => by have h : 1/2 ≤ x.G := x.lowG; nlinarith)) (add (div (g := fun x => 2*x.G) bJ (fun x => by have h : 1/2 ≤ x.G := x.lowG; nlinarith)) (mul (mul bt bn) bB1)))

end Pack

private def width (D : ℝ) := min 1 (1/(2*(|D|+1)))

private theorem low {l : ℝ} (ht : regular t) (hs : t ≤ width D) (hl : |l| ≤ D) :
    1/2 ≤ 1+t^2*l := by
  have ht₁ : t ≤ 1 := hs.trans (min_le_left _ _)
  have ht₂ : t*(2*(|D|+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2*(|D|+1))).mp (hs.trans (min_le_right _ _))
  have ht₃ : t^2 ≤ t := by nlinarith [ht.1]
  have h₄ := mul_le_mul ht₃ (hl.trans (le_abs_self _)) (abs_nonneg _) ht.1.le
  nlinarith only [ht.1, ht₂, h₄, mul_le_mul_of_nonneg_left (neg_le_abs l) (sq_nonneg t)]

set_option maxHeartbeats 800000 in
private theorem matched_pack {A B : ℝ → ℝ} {R S : ℝ → ℝ → ℝ}
    (ht : regular t) (hs : t ≤ width D) (hf : MetricJet D t)
    (ha : CircleJet D σ A) (hb : CircleJet D σ B)
    (hr : RemainderJet D σ t R) (hv : RemainderJet D σ t S) :
    ∃ x : Pack D, x.t = t ∧
      spinQ (leftW₁ A R) (leftW₂ B S) σ t =
        jetQ t x.B1 x.B2 x.E1 x.G2 (t*x.E2) (t*x.G1) := by
  obtain ⟨l,dl,m,dm,n,h₁,h₂,h₃,h₄,h₅,hl,hdl,hm,hdm,hn⟩ := hf
  have ht₁ : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact hs.trans (min_le_left _ _)
  let x : Pack D := ⟨t,l,dl,m,dm,n,A σ,deriv A σ,B σ,deriv B σ,
    R σ t,t*dTime R σ t,t^2*dTime (dTime R) σ t,dAngle R σ t,t*dTime (dAngle R) σ t,
    S σ t,t*dTime S σ t,t^2*dTime (dTime S) σ t,dAngle S σ t,t*dTime (dAngle S) σ t,
    ht₁,hl,hdl,hm,hdm,hn,ha.val,ha.ang,hb.val,hb.ang,
    hr.val,hr.radial,hr.radial2,hr.ang,hr.mixed,
    hv.val,hv.radial,hv.radial2,hv.ang,hv.mixed,low ht hs hl,low ht hs hm⟩
  refine ⟨x,rfl,?_⟩
  refine collar_formula ht x.F x.G x.L dm n x.U x.V x.dU x.dV x.da x.K x.J x.P x.dP
    (t^2*deriv A σ+t^3*dAngle R σ t) (t*deriv B σ+t^3*dAngle S σ t) x.z
    h₁ h₃ ?_ h₄ h₅ ?_ ?_ ?_ ?_ ?_
  · rw [h₂]
    simp only [Pack.F,Pack.L,x]
    poly_close
  · have hu : leftW₁ A R = expansion A (fun _ => 0) R := by
      ext y z
      simp [leftW₁,expansion]
    rw [hu]
    convert expansion_jet ha.diff (differentiableAt_const (0 : ℝ)) hr.smooth using 1 <;>
      simp [Pack.U,Pack.dU,Pack.K,x] <;> poly_close
  · have hw : leftW₂ B S = expansion (fun _ => 0) B S := by
      ext y z
      simp [leftW₂,expansion]
    rw [hw]
    convert expansion_jet (differentiableAt_const (0 : ℝ)) hb.diff hv.smooth using 1 <;>
      simp [Pack.V,Pack.dV,Pack.J,x] <;> poly_close
  · simp only [leftW₂,Pack.P,x]
    poly_close
  · simp only [Pack.K,Pack.V,Pack.P,Pack.dP,x]
    poly_close
  · rfl

theorem MetricJet.mono {D' : ℝ} (h : MetricJet D t) (hD : D ≤ D') : MetricJet D' t := by
  obtain ⟨l,dl,m,dm,n,h₁,h₂,h₃,h₄,h₅,hl,hdl,hm,hdm,hn⟩ := h
  exact ⟨l,dl,m,dm,n,h₁,h₂,h₃,h₄,h₅,hl.trans hD,hdl.trans hD,hm.trans hD,hdm.trans hD,hn.trans hD⟩

/-- A single bound for all matching widths. The inputs may depend on
the width, the orbit and the spin angle. No radial derivative of an
unscaled remainder needs to be uniformly bounded. -/
theorem matched_bound (D : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (σ t : ℝ) (A B : ℝ → ℝ) (R S : ℝ → ℝ → ℝ), regular t → t ≤ ε →
        MetricJet D t → CircleJet D σ A → CircleJet D σ B →
        RemainderJet D σ t R → RemainderJet D σ t S →
        |spinQ (leftW₁ A R) (leftW₂ B S) σ t| ≤ C := by
  obtain ⟨a,ha,fa⟩ := Pack.bB1 (D:=D)
  obtain ⟨b,hb,fb⟩ := Pack.bB2 (D:=D)
  obtain ⟨c,hc,fc⟩ := Pack.bE1 (D:=D)
  obtain ⟨d,hd,fd⟩ := Pack.bG2 (D:=D)
  obtain ⟨e,he,fe⟩ := Pack.bE2 (D:=D)
  obtain ⟨f,hf,ff⟩ := Pack.bG1 (D:=D)
  let M := a+b+c+d+e+f
  obtain ⟨C,hC,hq⟩ := uniform_collars M
  refine ⟨width D,C,by unfold width; positivity,hC,?_⟩
  intro σ t A B R S ht hs hj hA hB hR hS
  obtain ⟨x,_,hx⟩ := matched_pack ht hs hj hA hB hR hS
  rw [hx]
  have hab (v m : ℝ) (h : |v| ≤ m) (hm : m ≤ M) : |t*v| ≤ M*t := by
    rw [abs_mul,abs_of_pos ht.1,mul_comm t]
    exact mul_le_mul_of_nonneg_right (h.trans hm) ht.1.le
  exact hq _ _ _ _ _ _ _ ht ((fa x).trans (by unfold M; linarith only [hb,hc,hd,he,hf]))
    ((fb x).trans (by unfold M; linarith only [ha,hc,hd,he,hf])) (Or.inl
      ⟨hs.trans (min_le_left _ _), (fc x).trans (by unfold M; linarith only [ha,hb,hd,he,hf]),
       (fd x).trans (by unfold M; linarith only [ha,hb,hc,he,hf]),
       hab _ _ (fe x) (by unfold M; linarith only [ha,hb,hc,hd,hf]),
       hab _ _ (ff x) (by unfold M; linarith only [ha,hb,hc,hd,he])⟩)

end Twisted.PolarCalculation

/-! Weighted derivatives under a shrinking radial cutoff.
We keep z=t/δ as an independent compact variable. -/
namespace Twisted.Rescale9
open Filter Topology Set

abbrev E := ℝ × ℝ × ℝ × Atlas.X
def point (δ : ℝ) (q : Label) (s t : ℝ) : E := (s,t,t/δ,q.val)
def atWidth (F : E → ℝ) (δ : ℝ) (q : Label) (s t : ℝ) := F (point δ q s t)
def e : E := (1,0,0,0)
def b (δ : ℝ) : E := (0,1,1/δ,0)
def r (p : E) : E := (0,p.2.1,p.2.2.1,0)

theorem radial (δ : ℝ) (q : Label) (s t : ℝ) :
    HasDerivAt (point δ q s) (b δ) t :=
  (hasDerivAt_const t s).prodMk ((hasDerivAt_id' t).prodMk
    (((hasDerivAt_id' t).div_const δ).prodMk (hasDerivAt_const t q.val)))

theorem angular (δ : ℝ) (q : Label) (s t : ℝ) :
    HasDerivAt (fun u => point δ q u t) e s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s (t,t/δ,q.val))

theorem radial_smul (δ : ℝ) (q : Label) (s t : ℝ) :
    t • b δ = r (point δ q s t) := by simp [b,r,point,Prod.smul_mk,div_eq_mul_inv]

theorem smooth_param (δ : ℝ) (q : Label) :
    ContDiff ℝ 2 (Function.uncurry (point δ q)) := by
  unfold Function.uncurry point
  fun_prop

variable {F : E → ℝ} {δ s t : ℝ} {q : Label}

def jet₁ (F : E → ℝ) (p a : E) := fderiv ℝ F p a
def jet₂ (F : E → ℝ) (p a b : E) := fderiv ℝ (fderiv ℝ F) p a b

theorem first_t (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (atWidth F δ q s) t = jet₁ F (point δ q s t) (b δ) :=
  ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (radial δ q s t)).deriv

theorem first_s (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (fun a => atWidth F δ q a t) s = jet₁ F (point δ q s t) e :=
  ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (angular δ q s t)).deriv

theorem second_dir (h : ContDiffAt ℝ 2 F (point δ q s t)) (a : E) :
    HasDerivAt (fun u => jet₁ F (point δ q s u) a)
      (jet₂ F (point δ q s t) (b δ) a) t := by
  have hd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hh : HasFDerivAt (fun z => fderiv ℝ F z a)
      ((fderiv ℝ (fderiv ℝ F) (point δ q s t)).flip a) (point δ q s t) := by
    simpa using hd.clm_apply (hasFDerivAt_const a (point δ q s t))
  exact hh.comp_hasDerivAt t (radial δ q s t)

theorem second_t (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (deriv (atWidth F δ q s)) t = jet₂ F (point δ q s t) (b δ) (b δ) := by
  have he := (radial δ q s t).continuousAt.eventually (h.eventually (by norm_num))
  exact ((second_dir h (b δ)).congr_of_eventuallyEq (f₁ := deriv (atWidth F δ q s))
    (by filter_upwards [he] with x hx using first_t hx)).deriv

theorem second_ts (h : ContDiffAt ℝ 2 F (point δ q s t)) :
    deriv (fun v => deriv (fun a => atWidth F δ q a v) s) t =
      jet₂ F (point δ q s t) (b δ) e := by
  have he := (radial δ q s t).continuousAt.eventually (h.eventually (by norm_num))
  exact ((second_dir h e).congr_of_eventuallyEq
    (f₁ := fun v => deriv (fun a => atWidth F δ q a v) s)
    (by filter_upwards [he] with x hx using first_s hx)).deriv

def size (F : E → ℝ) (p : E) :=
  |F p| + |jet₁ F p (r p)| + |jet₂ F p (r p) (r p)| +
    |jet₁ F p e| + |jet₂ F p (r p) e|

theorem size_continuous {p : E} (h : ContDiffAt ℝ 2 F p) : ContinuousAt (size F) p := by
  have h₁ := h.fderiv_right (m := 1) (by norm_num)
  have h₂ := h₁.fderiv_right (m := 0) (by norm_num)
  have hc : ContinuousAt r p := by unfold r; fun_prop
  have h0 := h.continuousAt
  have hd := h₁.continuousAt
  have he := h₂.continuousAt
  unfold size jet₁ jet₂
  fun_prop

open PolarCalculation

theorem remainder {D : ℝ} (h : ContDiffAt ℝ 2 F (point δ q s t))
    (hD : size F (point δ q s t) ≤ D) :
    RemainderJet D s t (atWidth F δ q) := by
  have hsm : ContDiffAt ℝ 2 (Function.uncurry (atWidth F δ q)) (s,t) :=
    h.comp (s,t) (smooth_param δ q).contDiffAt
  have ht : t*dTime (atWidth F δ q) s t = jet₁ F (point δ q s t) (r (point δ q s t)) := by
    rw [dTime,first_t h,← radial_smul]
    simp [jet₁]
  have htt : t^2*dTime (dTime (atWidth F δ q)) s t =
      jet₂ F (point δ q s t) (r (point δ q s t)) (r (point δ q s t)) := by
    change t^2*deriv (deriv (atWidth F δ q s)) t = _
    rw [second_t h, ← radial_smul]
    simp [jet₂, sq,mul_assoc]
  have hm : t*dTime (dAngle (atWidth F δ q)) s t =
      jet₂ F (point δ q s t) (r (point δ q s t)) e := by
    unfold dTime dAngle
    rw [second_ts h, ← radial_smul]
    simp [jet₂]
  have whole (a b c d e D : ℝ) (hx : |a|+|b|+|c|+|d|+|e| ≤ D) :
      |a| ≤ D ∧ |b| ≤ D ∧ |c| ≤ D ∧ |d| ≤ D ∧ |e| ≤ D := by
    exact ⟨by linarith [abs_nonneg b,abs_nonneg c,abs_nonneg d,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg c,abs_nonneg d,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg d,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg e],
      by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d]⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := whole _ _ _ _ _ _ hD
  refine ⟨hsm,?_,?_,?_,?_,?_⟩
  · exact h1
  · rw [ht]; exact h2
  · rw [htt]; exact h3
  · rw [dAngle,first_s h]; exact h4
  · rw [hm]; exact h5

/-- A single compact box covers both orientations of the spin parameter. -/
def angles := Icc (-(2*Real.pi)) (2*Real.pi)
def box (ε : ℝ) : Set E :=
  angles ×ˢ (Icc (0:ℝ) ε ×ˢ (Icc (0:ℝ) 3 ×ˢ Set.range (fun q : Label => q.val)))

theorem compact_box (ε : ℝ) : IsCompact (box ε) := by
  letI : CompactSpace Label := compact_labels
  exact isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_range continuous_subtype_val)))

def Good (F : E → ℝ) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∀ s z x, ContDiffAt ℝ 2 F (s,t,z,x)

theorem bound (hg : Good F) :
    ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∀ p ∈ box ε, ContDiffAt ℝ 2 F p ∧ size F p ≤ D := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hg
  have hf : ∀ p ∈ box (ε/2), ContDiffAt ℝ 2 F p := by
    rintro ⟨s,t,z,x⟩ ⟨_,⟨ht,ht'⟩,_⟩
    apply hb (a:=t) _ s z x
    rw [Metric.mem_ball,Real.dist_eq, sub_zero,abs_of_nonneg ht]
    linarith
  have hc : ContinuousOn (size F) (box (ε/2)) :=
    fun p hp => (size_continuous (hf p hp)).continuousWithinAt
  obtain ⟨D,hD⟩ := (compact_box (ε/2)).exists_bound_of_continuousOn hc
  refine ⟨max D 1,ε/2,lt_of_lt_of_le zero_lt_one (le_max_right _ _),half_pos he,?_⟩
  intro p hp
  exact ⟨hf p hp,(le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hD p hp).trans (le_max_left _ _))⟩

def orbit (a : Label → ℝ) (k : ℝ) (q : Label) (s : ℝ) := a (Hopf.spin (k*s) q)

theorem circle {a : Label → ℝ} (ha : Kernel9.SmoothLabel a) (k : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ≥ D, ∀ q s, s ∈ angles → CircleJet d s (orbit a k q) := by
  obtain ⟨f,hf,he⟩ := ha
  let F : E → ℝ := fun p => f (Hopf.rotate (k*p.1) p.2.2.2)
  have hg : ContDiff ℝ 2 F :=
    (hf 2).comp ((Hopf.rotate_smooth 2).comp
      (f:=fun p : E => (k*p.1,p.2.2.2)) (by fun_prop))
  obtain ⟨D,ε,hd,hε,hb⟩ := bound (F:=F) (Eventually.of_forall (fun _ _ _ _ => hg.contDiffAt))
  refine ⟨D,hd,?_⟩
  intro d hD q σ hσ
  let p : E := (σ,0,0,q.val)
  have hp : p ∈ box ε := ⟨hσ,⟨le_rfl,hε.le⟩,⟨le_rfl,by norm_num⟩,q,rfl⟩
  have h := (hb p hp).2.trans hD

  have hu : HasDerivAt (orbit a k q) (jet₁ F p e) σ := by
    have hh : orbit a k q = fun v => F (v,0,0,q.val) := funext fun v =>
      (he (Hopf.spin (k*v) q)).symm
    rw [hh]
    exact (hg.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ ((0:ℝ),(0:ℝ),q.val)))
  refine ⟨hu.differentiableAt,?_,?_⟩
  · rw [orbit,← he]
    change |F p| ≤ d
    unfold size at h
    linarith only [h, abs_nonneg (jet₁ F p (r p)), abs_nonneg (jet₂ F p (r p) (r p)),
      abs_nonneg (jet₁ F p e),abs_nonneg (jet₂ F p (r p) e)]
  · rw [hu.deriv]
    unfold size at h
    linarith only [h, abs_nonneg (jet₁ F p (r p)), abs_nonneg (jet₂ F p (r p) (r p)),
      abs_nonneg (F p),abs_nonneg (jet₂ F p (r p) e)]

abbrev Family := ℝ → Label → ℝ → ℝ → ℝ

/-- The two jets with cubic remainders smooth in t and the independent ratio t/δ. -/
def Fits (U V : Family) : Prop :=
  ∃ (a b : Label → ℝ) (k : ℝ) (F G : E → ℝ),
    Kernel9.SmoothLabel a ∧ Kernel9.SmoothLabel b ∧ Good F ∧ Good G ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ q s,
      U δ q s t = leftW₁ (orbit a k q) (atWidth F δ q) s t ∧
      V δ q s t = leftW₂ (orbit b k q) (atWidth G δ q) s t

end Twisted.Rescale9

/-! Reflection across the equator for both transverse mixed fields.
The orientation of the spin coordinate reverses with the inward parameter.
All formulas for the six jet entries hold for arbitrary real functions,
using the total derivative convention. -/

namespace Twisted.PolarCalculation

def mirror (u : ℝ → ℝ → ℝ) (s t : ℝ) := -u (-s) (Real.pi-t)

@[simp] theorem mirror_twice (u : ℝ → ℝ → ℝ) : mirror (mirror u) = u := by
  funext s t
  simp [mirror]

theorem mirror_time (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (mirror u s) t = deriv (u (-s)) (reflected t) := by
  unfold mirror reflected
  rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]

theorem mirror_spin (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (fun z => mirror u z t) s = deriv (fun z => u z (reflected t)) (-s) := by
  unfold mirror reflected
  rw [deriv.fun_neg, deriv_comp_neg (fun z => u z (Real.pi-t)), neg_neg]

theorem mirror_B₁ (v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinB f₁ (mirror v) s t = spinB f₂ v (-s) (reflected t) := by
  rw [spinB, spinB, mirror_time, f₂, reflect_twice]

theorem mirror_B₂ (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinB f₂ (mirror u) s t = spinB f₁ u (-s) (reflected t) := by
  rw [spinB, spinB, mirror_time]
  rfl

private theorem deriv_reflection (f g : ℝ → ℝ) (h : ∀ x, f x = g (reflected x)) (t : ℝ) :
    deriv f t = -deriv g (reflected t) := by
  rw [show f = (fun x => g (Real.pi-x)) from funext h, deriv_comp_const_sub]
  rfl

theorem mirror_E₁ (v : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (spinB f₁ (mirror v) s) t = -deriv (spinB f₂ v (-s)) (reflected t) :=
  deriv_reflection _ _ (mirror_B₁ v s) t

theorem mirror_E₂ (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    deriv (spinB f₂ (mirror u) s) t = -deriv (spinB f₁ u (-s)) (reflected t) :=
  deriv_reflection _ _ (mirror_B₂ u s) t

theorem mirror_C₁ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinC₁ (mirror v) (mirror u) s t = spinC₂ u v (-s) (reflected t) := by
  rw [spinC₁, spinC₂, mirror_spin, mirror, mul_neg, sub_neg_eq_add, f₂, reflect_twice]
  rfl

theorem mirror_C₂ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinC₂ (mirror v) (mirror u) s t = spinC₁ u v (-s) (reflected t) := by
  rw [spinC₂, spinC₁, mirror_spin, mirror, mul_neg, ← sub_eq_add_neg]
  rfl

theorem mirror_G₁ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinG₁ (mirror v) (mirror u) s t = -spinG₂ u v (-s) (reflected t) := by
  rw [spinG₁, spinG₂, deriv_reflection _ (spinC₂ u v (-s)) (mirror_C₁ u v s) t,
    mirror_B₂, lam₃_reflect]
  simp only [mirror_B₁]
  rw [deriv_comp_neg (fun z => spinB f₂ v z (reflected t))]
  ring

theorem mirror_G₂ (u v : ℝ → ℝ → ℝ) (s t : ℝ) :
    spinG₂ (mirror v) (mirror u) s t = -spinG₁ u v (-s) (reflected t) := by
  rw [spinG₂, spinG₁, deriv_reflection _ (spinC₁ u v (-s)) (mirror_C₂ u v s) t,
    mirror_B₁, lam₃_reflect]
  simp only [mirror_B₂]
  rw [deriv_comp_neg (fun z => spinB f₁ u z (reflected t))]
  ring

theorem jetQ_neg_slopes (t B₁ B₂ E₁ G₂ E₂ G₁ : ℝ) :
    jetQ t B₁ B₂ (-E₁) (-G₂) (-E₂) (-G₁) = jetQ t B₁ B₂ E₁ G₂ E₂ G₁ := by
  unfold jetQ cost
  poly_close

theorem spinQ_mirror (u v : ℝ → ℝ → ℝ) (s : ℝ) {t : ℝ} (ht : regular t) :
    spinQ (mirror v) (mirror u) s t = spinQ u v (-s) (Real.pi-t) := by
  rw [spinQ_jetQ, mirror_B₁, mirror_B₂, mirror_E₁, mirror_E₂, mirror_G₁, mirror_G₂,
    jetQ_neg_slopes, jetQ_reflect ht]
  rfl

end Twisted.PolarCalculation

/-!
# Smooth fields on the regular cylinder

The radial coordinate ranges over (0,π). An ambient representative for
a field is required to agree with it only at regular times. This allows
the gauge terms to have poles at the two ends. The tensor itself must
still be checked in charts at both cores.
-/

namespace Twisted.Kernel9
open Filter Topology Atlas Hopf

def RegularField (v : FieldOnCylinder) : Prop :=
  ∃ F : ℝ × Atlas.X → ℝ, (∀ p, regular p.1 → ContDiffAt ℝ ∞ F p) ∧
    ∀ t (q : Label), regular t → F (t,q.val) = v t q

namespace RegularField
variable {f g : FieldOnCylinder}

theorem of_smooth (h : SmoothField f) : RegularField f := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F, fun _ _ => (contDiff_infty.mpr hF).contDiffAt, fun t q _ => h t q⟩

theorem const (c : ℝ) : RegularField (fun _ _ => c) :=
  ⟨fun _ => c,fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩

theorem add (hf : RegularField f) (hg : RegularField g) : RegularField (f + g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F+G,fun p h => (hF p h).add (hG p h),
    fun t q h => congrArg₂ (· + ·) (ef t q h) (eg t q h)⟩

theorem sub (hf : RegularField f) (hg : RegularField g) : RegularField (f - g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F-G,fun p h => (hF p h).sub (hG p h),
    fun t q h => congrArg₂ (· - ·) (ef t q h) (eg t q h)⟩

theorem mul (hf : RegularField f) (hg : RegularField g) : RegularField (f * g) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨F*G,fun p h => (hF p h).mul (hG p h),
    fun t q h => congrArg₂ (· * ·) (ef t q h) (eg t q h)⟩

theorem neg (hf : RegularField f) : RegularField (-f) := by
  obtain ⟨F,hF,ef⟩ := hf
  exact ⟨-F,fun p h => (hF p h).neg,fun t q h => congrArg Neg.neg (ef t q h)⟩

theorem div_const (hf : RegularField f) (d : ℝ) :
    RegularField (fun t q => f t q / d) := by
  obtain ⟨F,hF,ef⟩ := hf
  exact ⟨fun p => F p / d,fun p h => (hF p h).div_const d,
    fun t q h => congrArg (· / d) (ef t q h)⟩

theorem radial {u : ℝ → ℝ} (hu : ∀ t, regular t → ContDiffAt ℝ ∞ u t) :
    RegularField (fun t _ => u t) :=
  ⟨fun p => u p.1,fun p h => (hu p.1 h).comp p contDiffAt_fst,fun _ _ _ => rfl⟩

theorem radial_of_smooth {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    RegularField (fun t _ => u t) := radial (fun _ _ => hu.contDiffAt)

theorem label {u : Label → ℝ} (hu : SmoothLabel u) :
    RegularField (fun _ q => u q) := by
  obtain ⟨U,hU,eu⟩ := hu
  exact ⟨fun p => U p.2,fun _ _ => ((contDiff_infty.mpr hU).comp contDiff_snd).contDiffAt,
    fun _ q _ => eu q⟩

theorem radial_deriv (hf : RegularField f) :
    RegularField (fun t q => deriv (fun u => f u q) t) := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨fun p => fderiv ℝ F p (1,0),
    fun p h => ((hF p h).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const,?_⟩
  intro t q ht
  have hc := (hasDerivAt_id' t).prodMk (hasDerivAt_const t q.val)
  have hd := ((hF (t,q.val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc
  have he : (fun u => F (u,q.val)) =ᶠ[𝓝 t] (fun u => f u q) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using ef u q hu
  exact hd.deriv.symm.trans he.deriv_eq

theorem angular (hf : RegularField f) {φ : SpinFlow} {D : X → X}
    (h₀ : ∀ q, φ 0 q = q)
    (hd : ∀ q, HasDerivAt (fun t => (φ t q).val) (D q.val) 0) (hs : ContDiff ℝ ∞ D) :
    RegularField (fun t => along φ (f t)) := by
  obtain ⟨F,hF,ef⟩ := hf
  refine ⟨fun p => fderiv ℝ F p (0,D p.2),
    fun p h => ((hF p h).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk (hs.comp contDiff_snd).contDiffAt),?_⟩
  intro t q ht
  have hc := (hasDerivAt_const (0:ℝ) t).prodMk (hd q)
  have ha := ((hF (t,(φ 0 q).val) ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hh (u : ℝ) := ef t (φ u q) ht
  simpa only [along,Function.comp_def,hh,h₀] using ha.deriv.symm

theorem chart {f : FieldOnCylinder} (hf : RegularField f)
    (c : Chart) {p : X} (hw : w p ≠ 0) : ContDiffAt ℝ ∞ (value f c) p := by
  obtain ⟨G,hG,he⟩ := hf
  have hs := (hG (ambientCoords c p) (time_regular c hw)).comp p (coord_smooth c hw)
  apply hs.congr_of_eventuallyEq
  filter_upwards [w_smooth.continuous.continuousAt.eventually_ne hw] with y hy
  rw [value,dif_pos hy,← he _ _ (time_regular c hy)]
  rfl

end RegularField

structure Coeffs.Regular (a : Coeffs) : Prop where
  tt : RegularField a.tt
  tk : RegularField a.tk
  ti : RegularField a.ti
  tj : RegularField a.tj
  kk : RegularField a.kk
  ki : RegularField a.ki
  kj : RegularField a.kj
  ii : RegularField a.ii
  ij : RegularField a.ij
  jj : RegularField a.jj

theorem ofMixed_regular {Fm Fp : Label → ℝ} (hm : SmoothLabel Fm) (hp : SmoothLabel Fp)
    {ti tj ki kj ii jj : FieldOnCylinder} (hti : RegularField ti) (htj : RegularField tj)
    (hki : RegularField ki) (hkj : RegularField kj) (hii : RegularField ii) (hjj : RegularField jj) :
    (Coeffs.ofMixed Fm Fp ti tj ki kj ii jj).Regular := by
  have h0 : RegularField (fun _ _ => 0) := RegularField.const 0
  exact ⟨.of_smooth (kTT_smooth hm hp), h0, hti, htj, .of_smooth (kXX_smooth hm hp), hki, hkj, hii, h0, hjj⟩

theorem pair_regular_field (d e : Direction) {f : FieldOnCylinder} (hf : RegularField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => pair d e f c y i j) p :=
  ((RegularField.chart hf c hp).mul (form_smooth d c hp (Pi.single i 1))).mul
    (form_smooth e c hp (Pi.single j 1))

theorem cross_regular_field (d e : Direction) {f : FieldOnCylinder} (hf : RegularField f)
    (c : Chart) {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => cross d e f c y i j) p :=
  (pair_regular_field d e hf c hp i j).add (pair_regular_field e d hf c hp i j)

theorem Coeffs.Regular.regular {a : Coeffs} (h : a.Regular) (c : Chart)
    {p : X} (hp : w p ≠ 0) (i j : I4) :
    ContDiffAt ℝ ∞ (fun y => a.tensor c y i j) p := by
  have htt := pair_regular_field .radial .radial h.tt c hp i j
  have htk := cross_regular_field .radial .angular h.tk c hp i j
  have hti := cross_regular_field .radial .first h.ti c hp i j
  have htj := cross_regular_field .radial .second h.tj c hp i j
  have hkk := pair_regular_field .angular .angular h.kk c hp i j
  have hki := cross_regular_field .angular .first h.ki c hp i j
  have hkj := cross_regular_field .angular .second h.kj c hp i j
  have hii := pair_regular_field .first .first h.ii c hp i j
  have hij := cross_regular_field .first .second h.ij c hp i j
  have hjj := pair_regular_field .second .second h.jj c hp i j
  exact (((((((((htt.add htk).add hti).add htj).add hkk).add hki).add hkj).add hii).add hij).add hjj)

end Twisted.Kernel9

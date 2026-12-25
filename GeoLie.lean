import StepCompare
noncomputable section
set_option autoImplicit false
namespace Twisted.Geo
open First9 Gauge9 Kernel9
open End8 (minus)

def va := Gauge9.a minus Fp
def vb := Gauge9.b minus Fp
def vc := Gauge9.c minus Fp y₁ y₂
def vd := Gauge9.d minus Fp y₁ y₂
def kk := kXX minus Fp
def tt := kTT minus Fp
def T (f : FieldOnCylinder) : FieldOnCylinder := fun t q => deriv (fun r => f r q) t
def X (f : FieldOnCylinder) : FieldOnCylinder := fun t => K (f t)
def V (f : FieldOnCylinder) : FieldOnCylinder := fun t q =>
  va t q * T f t q + vb t q * K (f t) q + vc t q * I (f t) q + vd t q * J (f t) q

def lieKK (δ : ℝ) (t : ℝ) (q : Label) :=
  V kk t q + 2 * (K (vc t) q - 2 * vd t q) * (ki δ t q + (ki δ t q - li t q)) +
    2 * (K (vd t) q + 2 * vc t q) * (kj δ t q + (kj δ t q - lj t q)) +
    2 * K (vb t) q * kk t q

def lieTT (t : ℝ) (q : Label) :=
  V tt t q + 2 * (T va t q * tt t q + T vc t q * ti t q + T vd t q * tj t q)

def lieTK (δ : ℝ) (t : ℝ) (q : Label) :=
  T vb t q * kk t q + T vc t q * (ki δ t q + (ki δ t q - li t q)) +
  T vd t q * (kj δ t q + (kj δ t q - lj t q)) + K (va t) q * tt t q +
  (K (vc t) q - 2 * vd t q) * ti t q + (K (vd t) q + 2 * vc t q) * tj t q

def gaugeQ (δ : ℝ) : FieldOnCylinder := fun t q =>
  matchedDensity δ q 0 t - (X (T (lieTK δ)) t q - T (T (lieKK δ)) t q / 2 - X (X lieTT) t q / 2) / 2

end Twisted.Geo
end

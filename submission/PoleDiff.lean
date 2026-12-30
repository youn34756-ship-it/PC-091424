import JetDeriv
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

theorem normD (f : HasDerivAt F t x) (h : 0 < F x) :
    HasDerivAt (fun y => y/F y) ((1-x/F x*t)/F x) x := by
  apply ((hasDerivAt_id' x).div f h.ne').congr_deriv
  field_simp

theorem wtD (f : HasDerivAt F t x) (h : 0 < F x) (w : ℝ) :
    HasDerivAt (fun y => weightAt w y (F y))
      (-3*weightAt w x (F x)*(x/F x+t)/(1+(x/F x)^2)/F x) x := by
  have p : 0 < x^2+F x^2 := by positivity
  have j := (((hasDerivAt_id' x).fun_pow 2).add (f.fun_pow 2)).sqrt p.ne'
  simp only [Pi.add_apply] at j
  have k := (hasDerivAt_const x w).div (j.fun_pow 3) (by positivity)
  apply k.congr_deriv
  unfold weightAt
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,zero_sub]
  field_simp
  rw [Real.sq_sqrt p.le]
  ring

def J2 (w x r t : ℝ) := weightAt w x r * jet2 (x/r) t / (1+(x/r)^2)^2
def J3 (w x r t : ℝ) := weightAt w x r * jet3 (x/r) t / (1+(x/r)^2)^3
def J4 (w x r t : ℝ) := weightAt w x r * jet4 (x/r) t / (1+(x/r)^2)^4

def S2 (w x r t : ℝ) := weightAt w x r * jetT2 (x/r) t / (1+(x/r)^2)^2

theorem J2D (f : HasDerivAt F (T x) x) (g : HasDerivAt T b x) (h : 0 < F x) (w : ℝ) :
    HasDerivAt (fun y => J2 w y (F y) (T y))
      ((J3 w x (F x) (T x)+1*T x*J2 w x (F x) (T x))/F x +
        b*S2 w x (F x) (T x)) x := by
  have u := normD f h
  have j := (wtD f h w).mul (jetD2 u g)
  have d := ((u.fun_pow 2).const_add 1).fun_pow 2
  apply (j.div d (by positivity)).congr_deriv
  unfold J2 J3 S2
  simp only [Pi.mul_apply]
  generalize weightAt w x (F x) = a
  generalize x/F x = v
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  unfold jet2 jet3 jetX2 jetT2
  ring

def S3 (w x r t : ℝ) := weightAt w x r * jetT3 (x/r) t / (1+(x/r)^2)^3

theorem J3D (f : HasDerivAt F (T x) x) (g : HasDerivAt T b x) (h : 0 < F x) (w : ℝ) :
    HasDerivAt (fun y => J3 w y (F y) (T y))
      ((J4 w x (F x) (T x)+2*T x*J3 w x (F x) (T x))/F x +
        b*S3 w x (F x) (T x)) x := by
  have u := normD f h
  have j := (wtD f h w).mul (jetD3 u g)
  have d := ((u.fun_pow 2).const_add 1).fun_pow 3
  apply (j.div d (by positivity)).congr_deriv
  unfold J3 J4 S3
  simp only [Pi.mul_apply]
  generalize weightAt w x (F x) = a
  generalize x/F x = v
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  unfold jet3 jet4 jetX3 jetT3
  ring
#print axioms J3D
end Gravity

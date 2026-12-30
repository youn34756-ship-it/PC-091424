import Jets
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

def pull (x r : ℝ) := x / (√(x^2+r^2))^3
def mass (x r : ℝ) := x / (√(x^2+r^2))^5
def drive (x r t : ℝ) := (x^2+r^2-3*x*(x+r*t)) / (√(x^2+r^2))^5

theorem driveEq (hx : 0 < x) (hr : 0 < r) (t : ℝ) :
    drive x r t = 3*r*mass x r*(slope (x/r)-t) := by
  unfold drive mass slope
  field_simp
  ring

theorem distD {a b : ℝ → ℝ} (ha : HasDerivAt a 1 x) (hb : HasDerivAt b t x) :
    HasDerivAt (fun z => a z ^ 2 + b z ^ 2) (2*(a x+b x*t)) x := by
  apply ((ha.fun_pow 2).add (hb.fun_pow 2)).congr_deriv
  norm_num
  ring

theorem pullD {a b : ℝ → ℝ} (ha : HasDerivAt a 1 x) (hb : HasDerivAt b t x)
    (hr : 0 < b x) :
    HasDerivAt (fun z => pull (a z) (b z)) (drive (a x) (b x) t) x := by
  have z : 0 < a x ^ 2 + b x ^ 2 := by positivity
  have f := ((distD ha hb).sqrt z.ne').fun_pow 3
  apply (ha.fun_div f (by dsimp; positivity)).congr_deriv
  unfold drive
  norm_num
  have e := Real.sq_sqrt z.le
  field_simp
  nlinarith

theorem driveD {a b : ℝ → ℝ} (ha : HasDerivAt a 1 x) (hb : HasDerivAt b t x)
    (hh : 0 < a x) (hr : 0 < b x) :
    HasDerivAt (fun z => drive (a z) (b z) t)
      (mass (a x) (b x) * second (a x / b x) t) x := by
  have z : 0 < a x ^ 2 + b x ^ 2 := by positivity
  have f := ((distD ha hb).sqrt z.ne').fun_pow 5
  have g := (distD ha hb).sub ((ha.const_mul 3).fun_mul (ha.add (hb.mul_const t)))
  apply (g.fun_div f (by dsimp; positivity)).congr_deriv
  unfold mass second
  norm_num
  have e := Real.sq_sqrt z.le
  have a1 : 0 < 1+(a x/b x)^2 := by positivity
  field_simp
  try rw [e]
  ring

end Gravity


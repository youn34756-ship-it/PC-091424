import Bounds
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}


theorem highBound (hx : 0 < x) (h : 2 ≤ 3*√3*r^2) : pull x r ≤ 1 := by
  have d := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have m : 0 < √(x^2+r^2) := by positivity
  have i := Real.sq_sqrt (show 0 ≤ x^2+r^2 by positivity)
  have j : 4 ≤ 27*r^4 := by
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ (3*√3*r^2)^2 := pow_le_pow_left₀ (by norm_num) h _
      _ = _ := by rw [mul_pow,mul_pow,d]; ring
  have k : x^2 ≤ ((√(x^2+r^2))^3)^2 := by
    rw [←pow_mul,show 3*2=2*3 by decide,pow_mul,i]
    have q : 0 ≤ (x^2+4*r^2)*(2*x^2-r^2)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left j (sq_nonneg x)]
  apply (div_le_one (by positivity : 0 < (√(x^2+r^2))^3)).mpr
  exact le_of_sq_le_sq k (by positivity)

theorem threshold (hw : 0 < w) (hw' : w < 1) (hx : 0 < x) (hx' : x < 1)
    (k : 1 < fieldAt w x r) : 3*√3*r^2 < 2 := by
  by_contra! h
  have i := mul_le_mul_of_nonneg_left (highBound hx h) hw.le
  have j := mul_le_mul_of_nonneg_left (highBound (sub_pos.mpr hx') h) (sub_nonneg.mpr hw'.le)
  unfold fieldAt at k
  linarith

#print axioms threshold

end Gravity


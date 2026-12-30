import Line
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

theorem pullAnti (hx : 0 < x) (hr : 0 ≤ r) (h : r < t) :
    pull x t < pull x r := by
  have k : x^2+r^2 < x^2+t^2 := by nlinarith
  have e : √(x^2+r^2) < √(x^2+t^2) := Real.sqrt_lt_sqrt (by positivity) k
  exact div_lt_div_of_pos_left hx (by positivity : 0 < (√(x^2+r^2))^3)
    (pow_lt_pow_left₀ e (by positivity) (by decide))

theorem fieldAnti (hw : 0 < w) (hw' : w < 1) (hx : 0 < x) (hx' : x < 1)
    (hr : 0 ≤ r) (h : r < t) : fieldAt w x t < fieldAt w x r :=
  add_lt_add (mul_lt_mul_of_pos_left (pullAnti hx hr h) hw)
    (mul_lt_mul_of_pos_left (pullAnti (sub_pos.mpr hx') hr h) (sub_pos.mpr hw'))

theorem smallPull (hx : 0 < x) (hx' : x < 1) (e : r^2 ≤ x*(1-x)) :
    1 < pull x r := by
  have h : x^2+r^2 ≤ x := by nlinarith
  have a : 0 < x^2+r^2 := by positivity
  have b : √(x^2+r^2) < 1 := by
    have d := Real.sqrt_lt_sqrt a.le (h.trans_lt hx')
    simpa using d
  apply (one_lt_div (by positivity : 0 < (√(x^2+r^2))^3)).mpr
  rw [pow_succ,Real.sq_sqrt a.le]
  exact lt_of_lt_of_le (mul_lt_of_lt_one_right a b) h

theorem above (hw : 0 < w) (hw' : w < 1) (hx : 0 < x) (hx' : x < 1)
    (k : fieldAt w x r ≤ 1) : x*(1-x) < r^2 := by
  by_contra! h
  have a := mul_lt_mul_of_pos_left (smallPull hx hx' h) hw
  have b := mul_lt_mul_of_pos_left (smallPull (sub_pos.mpr hx') (show 1-x<1 by linarith)
    (r:=r) (by nlinarith)) (sub_pos.mpr hw')
  unfold fieldAt at k
  linarith


end Gravity


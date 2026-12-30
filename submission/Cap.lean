import Bounds
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}


def cap (x : ℝ) := x*(1-x)+4/27

theorem capSingle (hx : 0 < x) (e : cap x ≤ r^2) : pull x r ≤ 1 := by
  have a : x+4/27 ≤ x^2+r^2 := by unfold cap at e; linarith
  have i := Real.sq_sqrt (show 0 ≤ x^2+r^2 by positivity)
  have k : x^2 ≤ ((√(x^2+r^2))^3)^2 := by
    rw [←pow_mul,show 3*2=2*3 by decide,pow_mul,i]
    calc
      _ ≤ (x+4/27)^3 := by
        have h : 0 ≤ (x-8/27)^2*(x+1/27) := by positivity
        linarith
      _ ≤ _ := pow_le_pow_left₀ (by positivity) a _
  apply (div_le_one (by positivity : 0 < (√(x^2+r^2))^3)).mpr
  exact le_of_sq_le_sq k (by positivity)

theorem capBound (hw : 0 < w) (hw' : w < 1) (hx : 0 < x) (hx' : x < 1)
    (k : 1 < fieldAt w x r) : r^2 < cap x := by
  by_contra! h
  have i := mul_le_mul_of_nonneg_left (capSingle hx h) hw.le
  have j := mul_le_mul_of_nonneg_left (capSingle (sub_pos.mpr hx') (r:=r)
    (by rw [show cap (1-x)=cap x by unfold cap;ring];exact h)) (sub_nonneg.mpr hw'.le)
  unfold fieldAt at k
  linarith
#print axioms capBound

end Gravity


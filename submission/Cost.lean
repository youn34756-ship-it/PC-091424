import Bounds
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

def cost (x r : ℝ) := x/√(x^2+r^2)
def both (w x r : ℝ) := w*cost x r+(1-w)*cost (1-x) r

theorem slack (hx : 0 < x) (r t : ℝ) :
    2*cost x t + pull x r*t^2 - (2*cost x r+pull x r*r^2) =
    x*(√(x^2+t^2)-√(x^2+r^2))^2*(√(x^2+t^2)+2*√(x^2+r^2)) /
       ((√(x^2+r^2))^3*√(x^2+t^2)) := by
  have h : 0 < x^2+t^2 := by positivity
  have g : 0 < x^2+r^2 := by positivity
  unfold cost pull
  field_simp
  have a := Real.sq_sqrt h.le
  have b := Real.sq_sqrt g.le
  linarith [congrArg (fun y => y*√(x^2+t^2)) a,
    congrArg (fun y => y*√(x^2+t^2)) b]

theorem strictCost (hx : 0 < x) (hr : 0 ≤ r) (ht : 0 ≤ t) (e : r ≠ t) :
    2*cost x r+pull x r*r^2 < 2*cost x t+pull x r*t^2 := by
  apply sub_pos.mp
  rw [slack hx]
  have g : √(x^2+t^2)-√(x^2+r^2) ≠ 0 := by
    intro h
    have i := congrArg (fun v => v^2) (sub_eq_zero.mp h)
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at i
    exact e (le_antisymm (le_of_sq_le_sq (by linarith) ht) (le_of_sq_le_sq (by linarith) hr))
  positivity

theorem strictBoth (hw : 0 < w) (hw' : w < 1) (h : x ∈ Ioo (0:ℝ) 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (e : r ≠ t) :
    2*both w x r+fieldAt w x r*r^2 < 2*both w x t+fieldAt w x r*t^2 := by
  have l := mul_lt_mul_of_pos_left (strictCost h.1 hr ht e) hw
  have j := mul_lt_mul_of_pos_left (strictCost (sub_pos.mpr h.2) hr ht e) (sub_pos.mpr hw')
  unfold both fieldAt
  linarith
#print axioms strictBoth

end Gravity


import FarCubic
open Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 3000000
variable {x r t : ℝ}
def acc (x r t : ℝ) := mass x r * second (x/r) t

theorem nearSign (hx : 0 < x) (hr : 0 < r) (ha : 0 < r-x*t)
    (h : drive x r t < 0) : 3*drive x r t + x*acc x r t < 0 := by
  have d : 0 < x^2+r^2 := by positivity
  have e : 0 < 3*x*(x+r*t)-(x^2+r^2) := by
    unfold drive at h
    rw [div_lt_iff₀ (by positivity),zero_mul] at h
    linarith
  have eq : 3*drive x r t + x*acc x r t =
      -(3*(r-x*t)*((r-x*t)*(2*x^2+r^2)+3*r*(3*x*(x+r*t)-(x^2+r^2)))) /
        (2*(√(x^2+r^2))^7) := by
    unfold drive acc mass second
    field_simp
    rw [Real.sq_sqrt d.le]
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

theorem farEq (hx : 0 < x) (hr : 0 < r) (t : ℝ) :
    -3*drive x r (-t)+(1-x)*acc x r (-t) =
      x^3*farC (r-(1-x)*t) t (r/x)/(√(x^2+r^2))^7 := by
  have d : 0 < x^2+r^2 := by positivity
  unfold drive acc mass second farC farP
  field_simp
  rw [Real.sq_sqrt d.le]
  ring

theorem farSign {a z : ℝ} (hz : z < 1) (hr : 0 < t*z+a) :
    0 < -3*drive (1-z) (t*z+a) (-t)+z*acc (1-z) (t*z+a) (-t) ↔
    0 < farC a t ((t*z+a)/(1-z)) := by
  have hp : 0 < 1-z := by linarith
  have k := farEq hp hr t
  rw [show 1-(1-z)=z by ring, show t*z+a-z*t=a by ring] at k
  rw [k,lt_div_iff₀ (by positivity), zero_mul, mul_pos_iff_of_pos_left (by positivity)]

theorem opposite {y w : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (h : r^2 ≤ x*y)
    (hw : 0 < w) (hw' : w < 1) (eq : w*drive x r t-(1-w)*drive y r (-t)=0) :
    drive x r t < 0 ∧ drive y r (-t) < 0 := by
  have neg : drive x r t < 0 := by
    by_contra! g
    have q : 0 ≤ drive y r (-t) :=
      nonneg_of_mul_nonneg_right (by linarith [mul_nonneg hw.le g]) (sub_pos.mpr hw')
    unfold drive at g q
    rw [le_div_iff₀ (by positivity),zero_mul] at g q
    have p : 0 < (x+y)*(2*x*y-r^2) := mul_pos (by positivity) (by nlinarith)
    linarith [mul_nonneg hx.le q,mul_nonneg hy.le g]
  exact ⟨neg,neg_of_mul_neg_right (by linarith [mul_neg_of_pos_of_neg hw neg]) (sub_nonneg.mpr hw'.le)⟩

#print axioms nearSign
#print axioms farSign
end Gravity

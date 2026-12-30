import UniqueEvent
import Bounds
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

theorem extrapolated {y u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (e : x*y < r^2)
    (d : u*drive x r t = v*drive y r (-t)) : x*t < r := by
  by_contra! h
  have a : drive x r t < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have b : 0 < drive y r (-t) := by
    apply div_pos _ (by positivity)
    have k : y < r*t := by
      apply lt_of_mul_lt_mul_left _ hx.le
      nlinarith [mul_le_mul_of_nonneg_left h hr.le]
    nlinarith
  exact (mul_neg_of_pos_of_neg hu a).not_ge (d.symm ▸ (mul_pos hv b).le)

theorem goodWide (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r)
    (e : x*(1-x) < r^2) : Good w x r := by
  have d := tangentZero hw hw' hx hr
  have k := sub_eq_zero.mp d
  have p := sub_pos.mpr hw'
  have q := sub_pos.mpr hx.2
  refine ⟨hr,sub_pos.mpr (extrapolated hw p hx.1 q hr e k),?_,?_⟩
  · have j := extrapolated (t:=-tangent w x r) p hw q hx.1 hr (by rwa [mul_comm])
      (by rwa [neg_neg,eq_comm])
    unfold rightEnd
    linarith
  · by_contra! bad
    apply impossible hx.1 hx.2 hr e hw hw' d
    change 0 ≤ w*acc x r (tangent w x r)+(1-w)*acc (1-x) r (-tangent w x r)
    rw [accNorm hr hx.1,accNorm hr q,←add_div]
    exact div_nonneg bad hr.le

theorem testPull {y : ℝ} (hx : 0 < x) (hy : 0 < y) (e : x+y = 1) :
    pull x (√(x*y)) = 1/√x := by
  unfold pull
  rw [Real.sq_sqrt (by positivity),show x^2+x*y=x by nlinarith, pow_succ,Real.sq_sqrt hx.le]
  field_simp

theorem goodTest (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (e : IsRadius w m x r)
    (k : m < w/√x + (1-w)/√(1-x)) : Good w x r := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have j : √(x*(1-x)) < r := by
    apply (e.2.2 _ (by positivity)).1.mpr
    unfold fieldAt
    rw [testPull a b (by ring),mul_comm x (1-x),testPull b a (by ring)]
    simpa [div_eq_mul_inv] using k
  have p : 0 < √(x*(1-x)) := by positivity
  exact goodWide hw hw' hx (p.trans j) (by nlinarith [Real.sq_sqrt (mul_pos a b).le])

theorem goodLow (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (e : IsRadius w m x r)
    (k : m ≤ 1) : Good w x r := by
  have p := sub_pos.mpr hw'
  have j : 0 < 1-x := sub_pos.mpr hx.2
  have aux (v y : ℝ) (a : 0 < v) (b : 0 < y) (c : y < 1) : v < v/√y := by
    apply (lt_div_iff₀ (by positivity)).mpr
    exact mul_lt_of_lt_one_right a (by simpa using Real.sqrt_lt_sqrt b.le c)
  exact goodTest hw hw' hx e (by linarith [aux w x hw hx.1 hx.2,aux (1-w) (1-x) p j (by linarith [hx.1])])

#print axioms goodLow
end Gravity

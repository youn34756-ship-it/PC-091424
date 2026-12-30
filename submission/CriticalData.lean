import PairDiff
import AtMinimum
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}

namespace Jets
variable {y u v : ℝ}
structure Critical (x y t u v : ℝ) : Prop where
  xu : 0 < x
  yu : 0 < y
  pu : 0 < u
  pv : 0 < v
  one : u*jet1 x t*(1+y^2) = v*jet1 y (-t)*(1+x^2)
  two : u*jet2 x t*(1+y^2)^2 = -v*jet2 y (-t)*(1+x^2)^2

theorem Critical.swap (f : Critical x y t u v) : Critical y x (-t) v u := by
  refine ⟨f.yu,f.xu,f.pv,f.pu,by rw [neg_neg,f.one],?_⟩
  rw [neg_neg]
  linarith [f.two]

theorem Critical.edge (f : Critical x y t u v) (e : y*t = -1) (h : 1 ≤ x*y) :
    0 < u*jet3 x t/(1+x^2)^3-v*jet3 y (-t)/(1+y^2)^3 := by
  have a := f.xu
  have b := f.yu
  have i := f.pu
  have j : u*(1+y^2)*(3*(x+y)*minor2 (x-y) (x*y) t)=0 := by
    rw [←pair2]
    linear_combination (1+x^2)*jet2 y (-t)*f.one + jet1 y (-t)*f.two
  have k := (mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (by positivity))).resolve_left
    (show 3*(x+y) ≠ 0 by positivity)
  exact (edgeSigns a b f.pv e h k f.one).2.1
end Jets

def leftEnd (w x r : ℝ) := r-x*tangent w x r
def rightEnd (w x r : ℝ) := r+(1-x)*tangent w x r
def Good (w x r : ℝ) :=
  0 < r ∧ 0 < leftEnd w x r ∧ 0 < rightEnd w x r ∧ G2 w x r < 0

theorem criticalData (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r)
    (hz : G2 w x r = 0) :
    Critical (x/r) ((1-x)/r) (tangent w x r) (weightAt w x r) (weightAt (1-w) (1-x) r) ∧
    1 ≤ (x/r)*((1-x)/r) := by
  have d := tangentZero hw hw' hx hr
  have p : 0 < 1+(x/r)^2 := by positivity
  have q : 0 < 1+((1-x)/r)^2 := by positivity
  refine ⟨⟨div_pos hx.1 hr,div_pos (sub_pos.mpr hx.2) hr,weightPos hw hr _,
    weightPos (sub_pos.mpr hw') hr _,?_,?_⟩,?_⟩
  · unfold forceAlong at d
    rw [driveNorm hr,driveNorm hr] at d
    exact (div_eq_div_iff p.ne' q.ne').mp (sub_eq_zero.mp d)
  · unfold G2 J2 at hz
    rw [←eq_neg_iff_add_eq_zero,←neg_div,←neg_mul] at hz
    exact (div_eq_div_iff (pow_pos p 2).ne' (pow_pos q 2).ne').mp hz
  · by_contra! bad
    field_simp at bad
    apply impossible hx.1 hx.2 hr (by linarith) hw hw' d
    change 0 ≤ w*acc x r (tangent w x r)+(1-w)*acc (1-x) r (-tangent w x r)
    rw [accNorm hr hx.1,accNorm hr (sub_pos.mpr hx.2),←add_div]
    exact div_nonneg hz.ge hr.le

theorem rightCross (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r)
    (hz : G2 w x r = 0) (e : rightEnd w x r = 0) : 0 < G3 w x r := by
  obtain ⟨f,h⟩ := criticalData hw hw' hx hr hz
  apply f.edge _ h
  unfold rightEnd at e
  field_simp
  linarith

theorem leftCross (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r)
    (hz : G2 w x r = 0) (e : leftEnd w x r = 0) : G3 w x r < 0 := by
  obtain ⟨f,h⟩ := criticalData hw hw' hx hr hz
  have j := f.swap.edge (by unfold leftEnd at e;field_simp;linarith) (by rwa [mul_comm])
  rw [neg_neg] at j
  unfold G3 J3
  linarith

theorem doubleData (hw : 0 < w) (hw' : w < 1) (hx : x ∈ inside) (hr : 0 < r)
    (hz : G2 w x r = 0) (j : G3 w x r = 0)
    (l : 0 ≤ leftEnd w x r) (k : 0 ≤ rightEnd w x r) :
    0 < leftEnd w x r ∧ 0 < rightEnd w x r ∧
    (x/r)*((1-x)/r) = 3/2 ∧ weightAt w x r = weightAt (1-w) (1-x) r ∧ DG3 w x r < 0 := by
  have a := l.lt_of_ne (fun e => (leftCross hw hw' hx hr hz e.symm).ne j)
  have b := k.lt_of_ne (fun e => (rightCross hw hw' hx hr hz e.symm).ne' j)
  refine ⟨a,b,?_⟩
  obtain ⟨f,_⟩ := criticalData hw hw' hx hr hz
  have g : Flat (x/r) ((1-x)/r) (tangent w x r) (weightAt w x r) (weightAt (1-w) (1-x) r) := by
    refine ⟨f.xu,f.yu,f.pu,f.pv,?_,?_,f.one,f.two,?_⟩
    · unfold rightEnd at b
      field_simp
      linarith
    · unfold leftEnd at a
      field_simp
      linarith
    · exact (div_eq_div_iff (by positivity) (by positivity)).mp (sub_eq_zero.mp j)
  obtain ⟨p,_,e,d⟩ := doubleInflection g
  rw [zeroDG3 hx hr hz j]
  exact ⟨p,e,div_neg_of_neg_of_pos d hr⟩
#print axioms doubleData
end Gravity

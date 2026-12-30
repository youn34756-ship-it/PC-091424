import EdgeCross
import Flat
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {p d t x y b k z h q : ℝ}

variable {u v : ℝ}

theorem edgeSigns (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (ht : y*t = -1) (hp : 1 ≤ x*y)
    (m : minor2 (x-y) (x*y) t = 0) (e : u*jet1 x t*(1+y^2) = v*jet1 y (-t)*(1+x^2)) :
    2 < x*y ∧
    0 < u*jet3 x t/(1+x^2)^3-v*jet3 y (-t)/(1+y^2)^3 ∧
    u*edgeRadial x+v*edgeRadial y-y*(u*mixed x t-v*mixed y (-t)) < 0 := by
  have s := scalewide x y t
  rw [ht,m,zero_mul] at s
  obtain ⟨g,b⟩ := atEdge hp (pow_pos hy 2) s
  have c := edgeRatio hx hy ht g b e
  refine ⟨g,?_,?_⟩
  · rw [thirdEdge hx hy ht,c, mul_assoc,←mul_add]
    apply mul_pos hv
    rw [b]
    exact signThird g
  · apply neg_of_mul_neg_right _ hy.le
    rw [mixedEdge hx hy ht,c,mul_assoc,←mul_add]
    exact mul_neg_of_pos_of_neg hv (signMixed g b)

def radial2 (x t : ℝ) :=
  -4*jet2 x t/(1+x^2)^2 -
    x*((-9*t^2*x^2+12*t^2+48*t*x+18*x^2-9)/(1+x^2)^2-7*x*jet2 x t/(1+x^2)^3)

theorem variation (hx : 0 < x) (h : x*y = 3/2) (e : t = -2*(x-y)/5) :
    radial2 x t+radial2 y (-t) -
      2*(mixed x t-mixed y (-t))^2/(edgeRadial x+edgeRadial y) < 0 := by
  have hy : y = 3/2/x := (eq_div_iff hx.ne').mpr (by linarith)
  subst t y
  have u : edgeRadial x+edgeRadial (3/2/x)=
      -15*x*(2*x^2+3)/((x^2+1)*(4*x^2+9)) := by
    unfold edgeRadial;field_simp;ring
  rw [u]
  have k : 0 < 15*x*(2*x^2+3) := by positivity
  have g : 0 < 6*(2*x^2+3)*(4*x^4+18*x^2+9)/(5*x*(x^2+1)*(4*x^2+9)) := by positivity
  apply lt_of_eq_of_lt _ (neg_neg_of_pos g)
  unfold radial2 jet2 mixed
  field_simp
  ring
#print axioms edgeSigns
#print axioms variation
end Gravity.Jets

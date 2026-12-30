import PoleJets
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {p d t x y b k z h q : ℝ}

variable {u v : ℝ}
def polynomial (p b : ℝ) := 2*p^3-4*p^2-(3*p-1)*b

theorem atEdge (hp : 1 ≤ p) (hb : 0 < b) (m : wide b p (-1) = 0) :
    2 < p ∧ b = 2*p^2*(p-2)/(3*p-1) := by
  have e : wide b p (-1) = -2*(b+1)^2*polynomial p b := by
    unfold wide polynomial
    ring
  rw [e] at m
  have g := (mul_eq_zero.mp m).resolve_left (by
    have h : 0 < 2*(b+1)^2 := by positivity
    linarith)
  unfold polynomial at g
  have z : 0 < 3*p-1 := by linarith
  constructor
  · by_contra! bad
    linarith [mul_pos z hb,mul_nonneg (sq_nonneg p) (sub_nonneg.mpr bad)]
  · rw [eq_div_iff z.ne']
    linarith

theorem edgeRatio (hx : 0 < x) (hy : 0 < y)
    (ht : y*t = -1) (p2 : 2 < x*y)
    (b : y^2 = 2*(x*y)^2*(x*y-2)/(3*(x*y)-1))
    (e : u*jet1 x t*(1+y^2) = v*jet1 y (-t)*(1+x^2)) :
    u = v*(10*(x*y)/(4*(x*y)-3)) := by
  have j : 0 < 1+y^2 := by positivity
  have l : u*jet1 x t = -2*v*(1+x^2) := by
    apply mul_right_cancel₀ j.ne'
    rw [e,show jet1 y (-t) = -2*(1+y^2) by unfold jet1;linarith]
    ring
  have r : u*(2*(x*y)^2-3*(x*y)-y^2)=2*v*(y^2+(x*y)^2) := by
    unfold jet1 at l
    linear_combination -y^2*l-3*u*x*y*ht
  rw [b] at r
  have z : 0 < 3*(x*y)-1 := by linarith
  have o : 0 < 4*(x*y)-3 := by linarith
  have g : 0 < x*y*3-1 := by linarith
  have k : 0 < x*y*4-3 := by linarith
  field_simp at r ⊢
  apply mul_left_cancel₀ (show x*y-1 ≠ 0 by linarith)
  linarith

def edgeA (p b : ℝ) :=
  -3*(3*b^3-24*b^2*p^2+45*b^2*p-12*b^2+8*b*p^4-60*b*p^3+81*b*p^2-20*b*p-12*p^4+15*p^3)/(b+p^2)^3

theorem thirdEdge (hx : 0 < x) (hy : 0 < y) (e : y*t = -1) :
    u*jet3 x t/(1+x^2)^3-v*jet3 y (-t)/(1+y^2)^3 =
    u*edgeA (x*y) (y^2)+v*(24/y^2) := by
  have k : t = -1/y := (eq_div_iff hy.ne').mpr (by linarith)
  subst t
  unfold edgeA jet3
  field_simp
  ring

theorem signThird (h : 2 < p) :
    0 < 10*p/(4*p-3)*edgeA p (2*p^2*(p-2)/(3*p-1))+24/(2*p^2*(p-2)/(3*p-1)) := by
  have hp : 0 < p := by linarith
  have a : 0 < 4*p-3 := by linarith
  have b : 0 < 3*p-1 := by linarith
  have c := sub_pos.mpr h
  have e : 10*p/(4*p-3)*edgeA p (2*p^2*(p-2)/(3*p-1))+24/(2*p^2*(p-2)/(3*p-1)) =
      6*(2*p+1)^2*(6*p^2-9*p+4)/(5*p^2*(p-2)*(4*p-3)) := by
    have j : 0 < p*3-1 := by linarith
    have k : 0 < p*4-3 := by linarith
    have g : 0 < 2*(p-2)/(3*p-1)+1 := by positivity
    have i : 0 < (p-2)*2/(p*3-1)+1 := by positivity
    unfold edgeA
    field_simp
    ring
  rw [e]
  have k : 0 < 6*p^2-9*p+4 := by nlinarith
  positivity
#print axioms signThird

def edgeRadial (x : ℝ) :=
  -3*x/(1+x^2)
def mixed (x t : ℝ) :=
  -3*(1+x*t-5*x*(x+t)/(1+x^2))/(1+x^2)
def edgeB (p b : ℝ) :=
  -3*b*(-b^2+4*b*p^2-3*b*p+2*p^3)/(b+p^2)^2
theorem mixedEdge (hx : 0 < x) (hy : 0 < y) (e : y*t = -1) :
    y*(u*edgeRadial x+v*edgeRadial y-y*(u*mixed x t-v*mixed y (-t))) =
    u*edgeB (x*y) (y^2)+v*(6*y^2/(y^2+1)) := by
  have k : t = -1/y := (eq_div_iff hy.ne').mpr (by linarith)
  subst t
  unfold edgeB edgeRadial mixed
  field_simp
  ring

theorem signMixed (h : 2 < p) (e : b = 2*p^2*(p-2)/(3*p-1)) :
    10*p/(4*p-3)*edgeB p b + 6*b/(b+1) < 0 := by
  have hp : 0 < p := by linarith
  have a : 0 < 4*p-3 := by linarith
  have b1 : 0 < 3*p-1 := by linarith
  have c := sub_pos.mpr h
  have j : 0 < p*3-1 := by linarith
  have k : 0 < p*4-3 := by linarith
  have j1 : 0 < 2*p^2-2*p+1 := by nlinarith
  have j2 : 0 < p^2*2-p*2+1 := by nlinarith
  have g : 0 < 4*p^2-6*p+1 := by nlinarith
  have m : 10*p/(4*p-3)*edgeB p b + 6*b/(b+1) =
      -(12*p^2*(p-2)*(2*p+1)*(4*p^2-6*p+1)/((3*p-1)*(4*p-3)*(2*p^2-2*p+1))) := by
    rw [←neg_div,eq_div_iff (by positivity)]
    subst b
    unfold edgeB
    field_simp
    ring
  rw [m]
  exact neg_neg_of_pos (by positivity)
#print axioms signMixed
end Gravity.Jets

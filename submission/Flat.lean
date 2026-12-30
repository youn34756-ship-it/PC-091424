import Jets
import Event
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {p d t x y b k z h q : ℝ}

variable {u v : ℝ}

structure Flat (x y t u v : ℝ) : Prop where
  xu : 0 < x
  yu : 0 < y
  pu : 0 < u
  pv : 0 < v
  l : -1 < y*t
  r : x*t < 1
  one : u*jet1 x t*(1+y^2) = v*jet1 y (-t)*(1+x^2)
  two : u*jet2 x t*(1+y^2)^2 = -v*jet2 y (-t)*(1+x^2)^2
  three : u*jet3 x t*(1+y^2)^3 = v*jet3 y (-t)*(1+x^2)^3

theorem Flat.swap (f : Flat x y t u v) : Flat y x (-t) v u := by
  refine ⟨f.yu,f.xu,f.pv,f.pu,by linarith [f.r],by linarith [f.l],?_,?_,?_⟩
  · rw [neg_neg,f.one]
  · rw [neg_neg];linarith [f.two]
  · rw [neg_neg,f.three]

theorem Flat.lower (f : Flat x y t u v) : 1 ≤ x*y := by
  have a := f.xu
  have b := f.yu
  have i := f.pu
  have j := f.pv
  by_contra! bad
  have g : 0 < u*x/(1+x^2) := by positivity
  have h : 0 < v*y/(1+y^2) := by positivity
  have s := f.one
  have z := f.two
  unfold jet1 at s
  unfold jet2 at z
  apply lt_irrefl (0:ℝ)
  apply fromJets (t:=t) a b bad g h
  · unfold slope
    field_simp
    linarith
  · unfold second
    field_simp
    linarith

theorem Flat.reduced (f : Flat x y t u v) :
    minor2 (x-y) (x*y) t = 0 ∧ minor3 (x-y) (x*y) t = 0 := by
  have a := f.xu
  have b := f.yu
  have i := f.pu
  constructor
  · have j : u*(1+y^2)*(3*(x+y)*minor2 (x-y) (x*y) t)=0 := by
      rw [←pair2]
      linear_combination (1+x^2)*jet2 y (-t)*f.one + jet1 y (-t)*f.two
    exact (mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (by positivity))).resolve_left (by positivity)
  · have j : u*(1+y^2)*(3*(x+y)*minor3 (x-y) (x*y) t)=0 := by
      rw [←pair3]
      linear_combination -(1+x^2)^2*jet3 y (-t)*f.one + jet1 y (-t)*f.three
    exact (mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (by positivity))).resolve_left (by positivity)

theorem Flat.consequence (f : Flat x y t u v) (e : x*y=3/2) :
    t = -2*(x-y)/5 ∧ u=v ∧
      u*jet4 x t/(1+x^2)^4+v*jet4 y (-t)/(1+y^2)^4 < 0 := by
  obtain ⟨a,b⟩ := f.reduced
  rw [e] at a b
  have c := tilt a b
  have j := ratio e c f.one
  refine ⟨c,j,?_⟩
  rw [←j, mul_div_assoc,mul_div_assoc u (jet4 y (-t)),←mul_add]
  exact mul_neg_of_pos_of_neg f.pu (fourth f.xu c e)
#print axioms Flat.lower
#print axioms Flat.consequence
end Gravity.Jets

import Line
open Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t a b w : ℝ}

/-- Second derivative in radius of the single-pole reward. -/
def stiffness (x r : ℝ) := pull x r - 3*r^2*mass x r

theorem alongPrimitive (p : 0 < t*x+a) (q : 0 < a) :
    HasDerivAt (fun z => -(z*(t*z+a)*pull z (t*z+a))/a)
      (stiffness x (t*x+a)) x := by
  have f := hasDerivAt_id' x
  have g := (f.const_mul t).add_const a
  have h := pullD f g p
  have k := (((f.fun_mul g).fun_mul h).neg.div_const a)
  convert k using 1
  simp only [stiffness,pull,mass,drive,mul_one]
  have i : 0 < x^2+(t*x+a)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos p 2)
  field_simp
  have hsq := Real.sq_sqrt i.le
  rw [mul_comm t x] at hsq
  rw [hsq]
  ring

/-- With two affine moment conditions the residual quadrature has rank at most one. -/
theorem rankOne {m₀ m₁ m₂ u v : ℝ} (p : a*m₀+t*m₁=0) (q : a*m₁+t*m₂=0) :
    a^2*(m₀*u^2+2*m₁*u*v+m₂*v^2) = m₂*(a*v-t*u)^2 := by
  linear_combination a*u^2*p+(2*a*u*v-t*u^2)*q

theorem rankOneIntercept {m₀ m₁ m₂ u v : ℝ} (p : a*m₀+t*m₁=0) (q : a*m₁+t*m₂=0) :
    t^2*(m₀*u^2+2*m₁*u*v+m₂*v^2) = m₀*(a*v-t*u)^2 := by
  linear_combination (2*t*u*v-a*v^2)*p+t*v^2*q
#print axioms alongPrimitive
#print axioms rankOne
end Gravity

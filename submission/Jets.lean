import Shape
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {u v l t : ℝ}

def slope (u : ℝ) := (1-2*u^2)/(3*u)
def second (u t : ℝ) :=
  (-6*(u+t)-3*u*(1+t^2)+15*u*(u+t)^2/(1+u^2))/u

theorem adjust (hu : 0 < u) (t : ℝ) :
    second u t = bend u t - 18*t*(slope u - t) := by
  unfold second bend slope
  have r : 0 < 1+u^2 := by positivity
  field_simp
  ring

theorem fromJets (hu : 0 < u) (hv : 0 < v) (p : u*v < 1)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (d : a*(slope u-t)-b*(slope v+t)=0)
    (dd : a*(second u t-3*c)+b*(second v (-t)-3*c)=0) : c < 0 := by
  have hab := add_pos ha hb
  have hl : b/(a+b) < 1 := (div_lt_one hab).mpr (by linarith)
  have h : tilt u v (b/(a+b)) = t := by
    change (1-b/(a+b))*slope u - b/(a+b)*slope v = t
    field_simp
    linarith
  have z := curvature hu hv p (div_pos hb hab) hl
  rw [h] at z
  unfold shape at z
  rw [adjust hu,adjust hv] at dd
  have e : (a+b)*((1-b/(a+b))*bend u t+b/(a+b)*bend v (-t)) = (a+b)*(3*c) := by
    field_simp
    linarith [congrArg (fun x => 18*t*x) d]
  have n := mul_neg_of_pos_of_neg hab z
  rw [e] at n
  have g := neg_of_mul_neg_right n hab.le
  linarith

#print axioms fromJets

end Gravity


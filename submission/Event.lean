import PoleJets
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {p d t x y b k z h q : ℝ}

theorem tiltId (d t : ℝ) :
    (1377*d^7 + 163575*d^5/8 + 6869475*d^3/64 + 3067875*d/16
    + t^2*(-648*d^7 - 34425*d^5/4 - 2719575*d^3/64 - 1184625*d/16)
    + t*(-432*d^8 - 3726*d^6 + 52875*d^4/16 + 7931025*d^2/64 + 5113125/16)) *
    minor2 d (3/2) t +
    (-72*d^6 - 3087*d^4/8 + 26685*d^2/16 + t*(-162*d^5 - 23895*d^3/16 - 18225*d/4) + 50625/4) *
    minor3 d (3/2) t =
    (2*d+5*t) * (9*(4*d^2+25)^2*(192*d^6+3601*d^4+22770*d^2+48600)/128) := by
  unfold minor2 minor3
  ring
theorem tilt (e : minor2 d (3/2) t = 0) (f : minor3 d (3/2) t = 0) :
    t = -2*d/5 := by
  have r := tiltId d t
  rw [e,f,mul_zero,mul_zero,add_zero] at r
  have z := (mul_eq_zero.mp r.symm).resolve_right (by positivity)
  linarith

theorem ratio {u v : ℝ} (h : x*y=3/2)
    (e : t = -2*(x-y)/5)
    (l : u*(jet1 x t)*(1+y^2)=v*(jet1 y (-t))*(1+x^2)) : u=v := by
  have i : jet1 x t = -(4/5)*(1+x^2) := by rw [e];unfold jet1;linarith
  have j : jet1 y (-t) = -(4/5)*(1+y^2) := by rw [e];unfold jet1;linarith
  rw [i,j] at l
  apply mul_right_cancel₀ (show (1+x^2)*(1+y^2) ≠ 0 by positivity)
  linarith

theorem jetsZero (e : t = -2*(x-y)/5) (h : x*y=3/2) :
    jet2 x t*(1+y^2)^2+jet2 y (-t)*(1+x^2)^2=0 ∧
    jet3 x t*(1+y^2)^3-jet3 y (-t)*(1+x^2)^3=0 := by
  have a : x ≠ 0 := by intro k;rw [k,zero_mul] at h;norm_num at h
  have k : y = 3/2/x := (eq_div_iff a).mpr (by rw [mul_comm,h])
  subst t y
  unfold jet2 jet3
  constructor <;> field_simp <;> ring

theorem fourth (hx : 0 < x) (e : t = -2*(x-y)/5) (h : x*y=3/2) :
    jet4 x t/(1+x^2)^4+jet4 y (-t)/(1+y^2)^4 < 0 := by
  have k : y = 3/2/x := (eq_div_iff hx.ne').mpr (by rw [mul_comm,h])
  have c : jet4 x t/(1+x^2)^4+jet4 y (-t)/(1+y^2)^4 =
      -(24*(x^2+3)*(2*x^2+3)*(4*x^2+3)/(125*x^3)) := by
    subst t y
    unfold jet4
    field_simp
    ring
  rw [c]
  exact neg_neg_of_pos (by positivity)
#print axioms fourth
end Gravity.Jets

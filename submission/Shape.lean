import Certificate
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {u v l t : ℝ}

def bend (u t : ℝ) := (6*u^2-9+6*u*(3-2*u^2)*t-(6+21*u^2)*t^2)/(1+u^2)
def tilt (u v l : ℝ) := (1-l)*((1-2*u^2)/(3*u)) - l*((1-2*v^2)/(3*v))
def shape (u v l t : ℝ) := (1-l)*bend u t+l*bend v (-t)

theorem squareForm (u t : ℝ) :
    (6+21*u^2)*(1+u^2)*bend u t =
      (6*u^2-9)*(6+12*u^2+6*u^4)-((6+21*u^2)*t-3*u*(3-2*u^2))^2 := by
  unfold bend
  have h : 0 < 1+u^2 := by positivity
  field_simp
  ring

theorem short (t : ℝ) (e : 2*u^2 ≤ 3) : bend u t ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (show 0 < (6+21*u^2)*(1+u^2) by positivity)
  rw [squareForm]
  exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _))

theorem shorter (t : ℝ) (e : 2*u^2 < 3) : bend u t < 0 := by
  apply neg_of_mul_neg_right _ (show 0 ≤ (6+21*u^2)*(1+u^2) by positivity)
  rw [squareForm]
  exact sub_neg.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos (by linarith) (by positivity)) (sq_nonneg _))

theorem transfer (hu : 0 < u) (hv : 0 < v) (l : ℝ) :
    J (u*v) (1/v^2) l =
      -(9*u^2*(1+u^2)*(1+1/v^2))*shape u v l (tilt u v l) := by
  unfold J A shape bend tilt
  have h : 0 < 1+u^2 := by positivity
  have g : 0 < 1+v^2 := by positivity
  field_simp
  ring

theorem orderedShape (hu : 0 < u) (hv : 0 < v) (e : u ≤ v)
    (p : u*v < 1) (hl : 0 < l) (hl' : l < 1) : shape u v l (tilt u v l) < 0 := by
  by_cases h : 2*v^2 ≤ 3
  · have a : 2*u^2 < 3 := by nlinarith [mul_le_mul_of_nonneg_left e hu.le]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hl') (shorter _ a))
      (mul_nonpos_of_nonneg_of_nonpos hl.le (short _ h))
  have f : 3*(1/v^2) < 2 := by field_simp; linarith
  have i := cert (mul_pos hu hv) p (by positivity) f hl hl'
  rw [transfer hu hv] at i
  by_contra! j
  exact i.not_ge (mul_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity) j)

theorem curvature (hu : 0 < u) (hv : 0 < v)
    (p : u*v < 1) (hl : 0 < l) (hl' : l < 1) : shape u v l (tilt u v l) < 0 := by
  rcases le_total u v with h|h
  · exact orderedShape hu hv h p hl hl'
  have q := orderedShape hv hu h (by rwa [mul_comm]) (sub_pos.mpr hl') (by linarith)
  rw [show tilt v u (1-l) = - tilt u v l by unfold tilt; ring] at q
  unfold shape at *
  simpa only [neg_neg,sub_sub_cancel,add_comm] using q

#print axioms curvature

end Gravity


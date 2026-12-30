import Belt
open Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000

def cubic (d c b a x : ℝ) := d + c*x + b*x^2 + a*x^3
def cubicChord (c b a x y : ℝ) := c+b*(x+y)+a*(x^2+x*y+y^2)

theorem cubicPrefix {d c b a x y h : ℝ}
    (hd : 0 < d) (hb : b < 0) (hx : 0 < x) (hy : x < y) (hh : y < h)
    (py : 0 < cubic d c b a y) (ph : cubic d c b a h < 0) :
    0 < cubic d c b a x := by
  by_contra! hn
  have eq (u v : ℝ) : (v-u)*cubicChord c b a u v = cubic d c b a v - cubic d c b a u := by
    unfold cubicChord cubic
    ring
  have z : cubicChord c b a 0 x < 0 := by
    have h1 := eq 0 x
    simp [cubic] at h1
    unfold cubic at hn
    exact neg_of_mul_neg_right (by linarith) hx.le
  have m : 0 < cubicChord c b a x y := by
    have h1 := eq x y
    exact pos_of_mul_pos_right (by linarith) (sub_nonneg.mpr hy.le)
  have e : cubicChord c b a y h < 0 := by
    have h1 := eq y h
    exact neg_of_mul_neg_right (by linarith) (sub_nonneg.mpr hh.le)
  have hy' := hx.trans hy
  have g : 0 < b+a*(x+y) := by
    apply pos_of_mul_pos_right _ hy'.le
    convert sub_pos.mpr (lt_trans z m) using 1
    unfold cubicChord
    ring
  have ha : 0 < a := pos_of_mul_pos_left (by linarith : 0 < a*(x+y)) (by positivity)
  have q : 0 < (h-x)*(b+a*(x+y+h)) := by
    have u : 0 < h := by linarith
    apply mul_pos (by linarith)
    linarith [mul_pos ha u]
  have eq' : (h-x)*(b+a*(x+y+h)) = cubicChord c b a y h - cubicChord c b a x y := by
    unfold cubicChord
    ring
  linarith

def farP (t u : ℝ) := 2-u^2-3*t*u
def farC (a t u : ℝ) := 3*farP t u*(1+u^2)+(u-a)*((-2*u-3*t)*(1+u^2)-5*u*farP t u)

theorem farExpand (a b u : ℝ) : farC a (b-a) u =
    cubic (3*farP (b-a) a*(1+a^2)) (3*(2*a^3-5*a^2*b+2*a-4*b))
      (-3*(2*a^2+a*b+3)) (3*(b-2*a)) (u-a) := by
  unfold farC farP cubic
  ring

theorem farPrefix {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : a < u) (hv : u < v) (p : 0 < farP (b-a) v) (q : 0 < farC a (b-a) v) :
    0 < farC a (b-a) u := by
  have h0 : 0 < farP (b-a) a := by
    unfold farP at *
    nlinarith [mul_pos (sub_pos.mpr (hu.trans hv)) (show 0 < v-a+3*b by linarith)]
  let t := b-a
  let d := √(9*t^2+8)
  let h := (d-3*t)/2
  have hd : 0 < d := by unfold d; positivity
  have he : d^2=9*t^2+8 := Real.sq_sqrt (by positivity)
  have hh : v < h := by
    have pv : 0 < 2-v^2-3*t*v := p
    unfold h
    nlinarith [sq_nonneg (d-(2*v+3*t))]
  have hz : farP t h = 0 := by
    unfold farP h
    nlinarith
  have neg : farC a (b-a) h < 0 := by
    change farC a t h < 0
    unfold farC
    rw [hz,show -2*h-3*t = -d by unfold h; ring]
    simp only [mul_zero,zero_mul,zero_add,sub_zero]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ((hu.trans hv).trans hh))
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (by positivity))
  rw [farExpand] at q neg ⊢
  exact cubicPrefix (by positivity) (by have := mul_pos ha hb; nlinarith [sq_nonneg a])
    (by linarith) (by linarith : u-a < v-a) (by linarith : v-a < h-a) q neg

#print axioms farPrefix
end Gravity

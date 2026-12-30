import FarGrow
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000
variable {a x n t w : ℝ}

theorem nearEuler (hx : 0 < x) (hr : 0 < t*x+a) :
    2*pull x (t*x+a)+x*drive x (t*x+a) t = 3*a*(t*x+a)*mass x (t*x+a) := by
  have p : 0 < x^2+(t*x+a)^2 := by positivity
  unfold pull drive mass
  field_simp
  rw [mul_comm x t,Real.sq_sqrt p.le]
  ring

theorem farEuler (hx : x < 1) (hr : 0 < t*x+a) :
    farJ a t x + drive (1-x) (t*x+a) 0 = 3*a*(t*x+a)*mass (1-x) (t*x+a) := by
  have hp := sub_pos.mpr hx
  have p : 0 < (1-x)^2+(t*x+a)^2 := by positivity
  unfold farJ pull drive mass
  field_simp
  rw [mul_comm x t,Real.sq_sqrt p.le]
  ring

/-- The far pole partial derivative bound over the entire left part of a belt. -/
theorem farBound (ha : 0 < a) (hb : 0 < a+t) (hx : 0 < x) (hxn : x ≤ n) (hn' : n < 1)
    (hw : 0 < w) (hw' : w < 1) (m : IsLocalMin (along w t a) n) :
    (1-w)*(-drive (1-x) (t*x+a) 0) < 2*along w t a n := by
  have hn := hx.trans_le hxn
  have l := hxn.trans_lt hn'
  have r := radiusPos ha hb hx l
  have s := radiusPos ha hb hn hn'
  have j := (farGrow ha hb hn hn' hw hw' m).monotoneOn
    (show x ∈ Ioc 0 n from ⟨hx,hxn⟩) (show n ∈ Ioc 0 n from ⟨hn,le_rfl⟩) hxn
  have g := farEuler l r
  have f := nearEuler hn s
  have p : 0 < 3*a*(t*x+a)*mass (1-x) (t*x+a) := by
    have := sub_pos.mpr l
    unfold mass
    positivity
  have q : 0 < 3*a*(t*n+a)*mass n (t*n+a) := by unfold mass; positivity
  have e := m.hasDerivAt_eq_zero (alongD s w)
  have h : -drive (1-x) (t*x+a) 0 < farJ a t n := by linarith
  refine (mul_lt_mul_of_pos_left h (sub_pos.mpr hw')).trans ?_
  unfold along fieldAt farJ
  unfold speed at e
  rw [← f] at q
  linarith [mul_pos hw q,congrArg (fun u : ℝ => n*u) e]

#print axioms farBound
end Gravity

import FarSigns
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {a x n t w : ℝ}
def farJ (a t z : ℝ) := 2*pull (1-z) (t*z+a)-z*drive (1-z) (t*z+a) (-t)
def farD (a t z : ℝ) := -3*drive (1-z) (t*z+a) (-t)+z*acc (1-z) (t*z+a) (-t)

theorem farJD (hx : x < 1) (r : 0 < t*x+a) : HasDerivAt (farJ a t) (farD a t x) x := by
  have h := ((rightPull r).const_mul 2).sub ((hasDerivAt_id' x).fun_mul (rightDrive r hx))
  apply h.congr_deriv
  unfold farD acc
  ring

theorem radiusPos (ha : 0 < a) (hb : 0 < a+t) (hx : 0 < x) (hx' : x < 1) :
    0 < t*x+a := by
  linarith [mul_pos ha (sub_pos.mpr hx'), mul_pos hb hx]

theorem farAtMin (ha : 0 < a) (hb : 0 < a+t) (hn : 0 < n) (hn' : n < 1)
    (hw : 0 < w) (hw' : w < 1) (m : IsLocalMin (along w t a) n) :
    0 < farP t ((t*n+a)/(1-n)) ∧ 0 < farD a t n := by
  have h := radiusPos ha hb hn hn'
  have g : ∀ᶠ y in 𝓝 n, HasDerivAt (along w t a) (speed w t a y) y :=
    ((((continuous_const.mul continuous_id).add continuous_const :
      Continuous (fun y : ℝ => t*y+a)).continuousAt.eventually (lt_mem_nhds h))).mono fun _ k => alongD k w
  have j := driveD (hasDerivAt_id' n) (((hasDerivAt_id' n).const_mul t).add_const a) hn h
  rw [mul_one] at j
  have i := (j.const_mul w).sub ((rightDrive h hn').const_mul (1-w))
  have e := secondNecessary (g:=speed w t a) m g (by apply i.congr_deriv; simp [acc] :
    HasDerivAt (speed w t a) (w*acc n (t*n+a) t+(1-w)*acc (1-n) (t*n+a) (-t)) n)
  have f := m.hasDerivAt_eq_zero (alongD h w)
  unfold speed at f
  have sq := le_of_not_gt (fun h' => noMinimum hw hw' hn hn' h h' m)
  obtain ⟨l,r⟩ := opposite hn (sub_pos.mpr hn') h sq hw hw' f
  constructor
  · unfold drive at r
    have y := sub_pos.mpr hn'
    rw [div_lt_iff₀ (by positivity),zero_mul] at r
    unfold farP
    field_simp
    linarith
  · have k := nearSign hn h (by linarith : 0 < t*n+a-n*t) l
    unfold farD
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hw'.le)
    linarith [mul_nonneg hn.le e,mul_neg_of_pos_of_neg hw k]

theorem farGrow (ha : 0 < a) (hb : 0 < a+t) (hn : 0 < n) (hn' : n < 1)
    (hw : 0 < w) (hw' : w < 1) (m : IsLocalMin (along w t a) n) :
    StrictMonoOn (farJ a t) (Ioc 0 n) := by
  obtain ⟨p,d⟩ := farAtMin ha hb hn hn' hw hw' m
  have q := (farSign hn' (radiusPos ha hb hn hn')).mp d
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 n)
  · intro z hz
    have l := lt_of_le_of_lt hz.2 hn'
    exact (farJD l (radiusPos ha hb hz.1 l)).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    have l := hz.2.trans hn'
    have r := radiusPos ha hb hz.1 l
    rw [(farJD l r).deriv]
    apply (farSign l r).mpr
    have v : a < (t*z+a)/(1-z) := by
      rw [lt_div_iff₀ (sub_pos.mpr l)]
      linarith [mul_pos hb hz.1]
    have u : (t*z+a)/(1-z) < (t*n+a)/(1-n) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr l) (sub_pos.mpr hn')]
      linarith [mul_pos hb (sub_pos.mpr hz.2)]
    have e := farPrefix ha hb v u (by simpa using p) (by simpa using q)
    simpa using e
#print axioms farGrow
end Gravity

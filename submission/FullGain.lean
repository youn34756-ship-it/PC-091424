import HalfGain
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a t w μ c l d p n e r n' : ℝ} {E Z Y : ℝ → ℝ}

theorem reflectLoss (a t w μ x : ℝ) :
    beltLoss (1-w) μ (-t) (a+t) x = beltLoss w μ t a (1-x) := by
  unfold beltLoss along fieldAt
  rw [show -t*x+(a+t)=t*(1-x)+a by ring,sub_sub_cancel,sub_sub_cancel]
  ring

/-- Each half uses its own distance coordinate starting at its pole. -/
structure BeltData (a t w μ l d p e r n n' : ℝ) (Z Y : ℝ → ℝ) : Prop where
  left : HalfBelt a t w μ l d p n Z
  right : HalfBelt (a+t) (-t) (1-w) μ (1-r) (1-e) (1-p) n' Y

theorem fullGain (h : BeltData a t w μ l d p e r n n' Z Y) (hc : 0 < t*c+a)
    (hE : ∀ x ∈ Icc l r, HasDerivAt E (beltLoss w μ t a x*(x-c)^2) x) :
    E l < E r := by
  have lp := h.left.ld.trans h.left.dp
  have pr : p < r := by linarith [h.right.ld,h.right.dp]
  have i := halfGain h.left hc (fun x hx => hE x ⟨hx.1,hx.2.trans pr.le⟩)
  have j : -(E (1-(1-r))) < -(E (1-(1-p))) := by
    apply halfGain (E:=fun z => -E (1-z)) h.right
      (show 0 < -t*(1-c)+(a+t) by linarith)
    intro x hx
    have z : 1-x ∈ Icc l r := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have g := ((hE _ z).comp x ((hasDerivAt_id' x).const_sub 1)).neg
    apply g.congr_deriv
    rw [reflectLoss]
    ring
  rw [sub_sub_cancel,sub_sub_cancel] at j
  linarith

theorem matrixPositive {A B C P Q : ℝ} (hp : 0 < P) (hc : 0 < t*c+a)
    (m : P=a*A+t*B) (j : Q=a*B+t*C) (k : Q=c*P)
    (z : 0 < C-2*c*B+c^2*A) :
    0 < A ∧ 0 < A*C-B^2 := by
  have ident : (t*c+a)*(A*C-B^2) = P*(C-2*c*B+c^2*A) := by
    linear_combination (-C+c*B)*m + (B-c*A)*j + (-B+c*A)*k
  have det := pos_of_mul_pos_right (ident.symm ▸ mul_pos hp z : 0 < (t*c+a)*(A*C-B^2)) hc.le
  have g : A*((t*c+a)*P)=P^2+t^2*(A*C-B^2) := by
    linear_combination (-P-t*B)*m + t*A*j - t*A*k
  have lhs : 0 < A*((t*c+a)*P) := by rw [g]; positivity
  exact ⟨pos_of_mul_pos_left lhs (by positivity),det⟩

#print axioms fullGain
#print axioms matrixPositive
end Gravity

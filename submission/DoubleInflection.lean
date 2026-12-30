import JetElim
import Eliminate
import Flat
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {p d t x y b k z h q : ℝ}

variable {u v : ℝ}

theorem Flat.sorted (f : Flat x y t u v) (g : y ≤ x) : x*y=3/2 := by
  obtain ⟨m,n⟩ := f.reduced
  have e := eliminate (x-y) (x*y) t
  rw [m,n,mul_zero,mul_zero,add_zero] at e
  have h := extraFactor f.xu f.yu g f.lower f.l f.r m n
  have o : 0 < (x-y)^2+(x*y+1)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by linarith [f.lower]))
  have k := (mul_eq_zero.mp e.symm).resolve_right h
  have j := (mul_eq_zero.mp k).resolve_right (pow_pos o 4).ne'
  have i := (mul_eq_zero.mp j).resolve_right (by linarith [f.lower])
  linarith

theorem doubleInflection (f : Flat x y t u v) :
    x*y=3/2 ∧ t = -2*(x-y)/5 ∧ u=v ∧
      u*jet4 x t/(1+x^2)^4+v*jet4 y (-t)/(1+y^2)^4 < 0 := by
  have c : x*y=3/2 := by
    rcases le_total y x with o|o
    · exact f.sorted o
    · rw [mul_comm];exact f.swap.sorted o
  exact ⟨c,f.consequence c⟩
#print axioms doubleInflection
end Gravity.Jets

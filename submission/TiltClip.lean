import TiltKernel
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {p q : Tilt}
def clipScale (a b : ℝ) :=
  if 0 < a then (if 0 < b then 1 else a/(a-b))
  else (if 0 < b then b/(b-a) else 0)

theorem clipRange (a b : ℝ) : clipScale a b ∈ unitH := by
  unfold clipScale
  split_ifs with h k j
  · exact ⟨zero_le_one, le_rfl⟩
  · have g : 0 < a-b := by linarith
    exact ⟨div_nonneg h.le g.le,(div_le_one g).mpr (by linarith)⟩
  · have g : 0 < b-a := by linarith
    exact ⟨div_nonneg j.le g.le,(div_le_one g).mpr (by linarith)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem clipSub (a b : ℝ) : max a 0-max b 0 = clipScale a b*(a-b) := by
  unfold clipScale
  split_ifs with h k j
  · rw [max_eq_left h.le,max_eq_left k.le,one_mul]
  · rw [max_eq_left h.le,max_eq_right (le_of_not_gt k),sub_zero,div_mul_cancel₀ _ (by linarith)]
  · rw [max_eq_right (le_of_not_gt h),max_eq_left j.le,show a-b = -(b-a) by ring,
      mul_neg,div_mul_cancel₀ _ (by linarith),zero_sub]
  rw [max_eq_right (le_of_not_gt h),max_eq_right (le_of_not_gt j),zero_mul,sub_self]

def cutQ (w m a b : ℝ) (q : Tilt) (x : ℝ) :=
  if a ≤ x ∧ x ≤ b then rawQ w m q x else max (rawQ w m q x) 0

def cutRate (w m a b : ℝ) (p q : Tilt) (x : ℝ) :=
  (if a ≤ x ∧ x ≤ b then 1 else clipScale (rawQ w m p x) (rawQ w m q x)) * secQ w m p q x

theorem cutSub (hp : goodTilt p) (hq : goodTilt q) (hx : x ∈ unitH) (w m a b : ℝ) :
    cutQ w m a b p x - cutQ w m a b q x =
    cutRate w m a b p q x*(tilted q x-tilted p x) := by
  unfold cutQ cutRate
  split
  · rw [one_mul,secDiff hp hq hx]
  · rw [clipSub,secDiff hp hq hx,mul_assoc]

theorem cutBound (w m a b : ℝ) (p q : Tilt) (x : ℝ) :
    ‖cutRate w m a b p q x‖ ≤ ‖secQ w m p q x‖ := by
  unfold cutRate
  split
  · rw [one_mul]
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (clipRange _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (clipRange _ _).2

theorem rawMeas (w m : ℝ) (q : Tilt) : Measurable (rawQ w m q) := by
  unfold rawQ residual along fieldAt pull
  fun_prop

theorem cutMeas (w m a b : ℝ) (q : Tilt) : Measurable (cutQ w m a b q) :=
  Measurable.ite measurableSet_Icc (rawMeas w m q) ((rawMeas w m q).max measurable_const)

theorem rateMeas (w m a b : ℝ) (p q : Tilt) : Measurable (cutRate w m a b p q) := by
  unfold cutRate
  apply Measurable.mul
  · apply Measurable.ite measurableSet_Icc measurable_const
    have j := rawMeas w m p
    have k := rawMeas w m q
    unfold clipScale
    apply Measurable.ite (measurableSet_lt measurable_const j)
    · exact Measurable.ite (measurableSet_lt measurable_const k) measurable_const (j.div (j.sub k))
    exact Measurable.ite (measurableSet_lt measurable_const k) (k.div (k.sub j)) measurable_const
  · unfold secQ crossRate fieldAt pull tilted
    dsimp only
    fun_prop
#print axioms cutSub
#print axioms rateMeas
end Gravity

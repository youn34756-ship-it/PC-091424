import Family
import Cap
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

variable {m : ℝ}
theorem internal (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Ioo (0:ℝ) 1) (hm : m ≤ 1)
    (h : IsRadius w m x r) : 0 < r := by
  have q := mul_pos hx.1 (sub_pos.mpr hx.2)
  have k := Real.sqrt_pos_of_pos q
  have e : 1 < fieldAt w x (√(x*(1-x))) := by
    by_contra! p
    have i := above hw hw' hx.1 hx.2 p
    rw [Real.sq_sqrt q.le] at i
    exact lt_irrefl _ i
  exact k.trans (((h.2.2 _ k).1).mpr (hm.trans_lt e))

theorem upperOne (hw : 0 < w) (hw' : w < 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (h : IsRadius w 1 x r) : r^2 ≤ cap x := by
  have o : 0 < cap x := by
    have u := mul_pos hx.1 (sub_pos.mpr hx.2)
    unfold cap
    positivity
  have g := Real.sq_sqrt o.le
  have k := Real.sqrt_pos_of_pos o
  have n : r ≤ √(cap x) := by
    by_contra! q
    have j := (h.2.2 _ k).1.mp q
    have p := mul_le_mul_of_nonneg_left (capSingle hx.1 g.ge) hw.le
    have s := mul_le_mul_of_nonneg_left (capSingle (sub_pos.mpr hx.2) (r:=√(cap x))
      (by rw [g];unfold cap;apply le_of_eq;ring)) (sub_nonneg.mpr hw'.le)
    unfold fieldAt at j
    linarith
  exact (pow_le_pow_left₀ h.1 n 2).trans g.le

theorem smallLevel (hw : 0 < w) (hw' : w < 1) (hr : 0 < r) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, m < fieldAt w x r := by
  have f : Continuous (fun z : ℝ => pull z r) := by
    unfold pull
    exact continuous_id.div (((continuous_id.pow 2).add continuous_const).sqrt.pow 3)
      (by intro z;dsimp;positivity)
  have g : Continuous (fun z : ℝ => fieldAt w z r) :=
    (continuous_const.mul f).add (continuous_const.mul (f.comp (continuous_const.sub continuous_id)))
  obtain ⟨z,hz,e⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) g.continuousOn
  have l (y : ℝ) (p : 0 < y) : 0 < pull y r := by unfold pull; positivity
  have v : 0 < fieldAt w z r := by
    rcases hz.1.eq_or_lt with i|i
    · rw [←i]
      have u := sub_pos.mpr hw'
      simp only [fieldAt,pull,zero_div,mul_zero,zero_add,sub_zero]
      positivity
    have u := sub_nonneg.mpr hz.2
    exact add_pos_of_pos_of_nonneg (mul_pos hw (l z i))
      (mul_nonneg (sub_nonneg.mpr hw'.le) (by unfold pull; positivity))
  refine ⟨min 1 (fieldAt w z r / 2),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro y p
  exact (min_le_right _ _).trans_lt ((half_lt_self v).trans_le (e p))
#print axioms smallLevel

end Gravity


import Inverse
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

variable {μ a : ℝ}
def clip (z : ℝ) := max 0 (min 1 z)

theorem clipMem (z : ℝ) : clip z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clipped (hx : x ∈ Icc (0:ℝ) 1) : clip x = x := by
  rw [clip,min_eq_right hx.2,max_eq_right hx.1]

theorem family (hw : 0 < w) (hw' : w < 1) (ha : 0 < a) :
    ∃ R : ℝ → ℝ → ℝ, Continuous (Function.uncurry R) ∧
      ∀ m, a ≤ m → ∀ z ∈ Icc (0:ℝ) 1, IsRadius w m z (R m z) := by
  choose R h using fun m z : ℝ =>
    solve hw hw' (clipMem z) (ha.trans_le (le_max_left a m))
  refine ⟨R,?_,fun m k z e => ?_⟩
  · have cm : Continuous (fun y : ℝ × ℝ => max a y.1) := by fun_prop
    have ck (q : ℝ) (hq : 0 < q) :
        Continuous (fun y : ℝ × ℝ => fieldAt w (clip y.2) q) := by
      have f : Continuous (fun z : ℝ => pull z q) := by
        unfold pull
        exact continuous_id.div (((continuous_id.pow 2).add continuous_const).sqrt.pow 3)
          (by intro z;dsimp;positivity)
      have cc : Continuous (fun y : ℝ × ℝ => clip y.2) := by unfold clip; fun_prop
      exact (continuous_const.mul (f.comp cc)).add
        (continuous_const.mul (f.comp (continuous_const.sub cc)))
    refine continuous_iff_continuousAt.mpr fun y => tendsto_order.mpr ⟨?_,?_⟩
    · intro q hq
      by_cases l : q < 0
      · exact Eventually.of_forall fun u => l.trans_le (h u.1 u.2).1
      obtain ⟨b,i,j⟩ := exists_between (max_lt hq (lt_of_le_of_lt (not_lt.mp l) hq))
      have g := (h y.1 y.2).2.2 b (max_lt_iff.mp i).2
      have d := (ck b (max_lt_iff.mp i).2).continuousAt (x:=y)
      filter_upwards [cm.continuousAt.eventually_lt d (g.1.mp j)] with u w'
      exact (max_lt_iff.mp i).1.trans (((h u.1 u.2).2.2 b (max_lt_iff.mp i).2).1.mpr w')
    · intro q hq
      have v := lt_of_le_of_lt (h y.1 y.2).1 hq
      have g := (h y.1 y.2).2.2 q v
      filter_upwards [(ck q v).continuousAt.eventually_lt cm.continuousAt (g.2.mp hq)] with u w'
      exact ((h u.1 u.2).2.2 q v).2.mpr w'
  · have j := h m z
    rwa [max_eq_right k,clipped e] at j
#print axioms family

end Gravity


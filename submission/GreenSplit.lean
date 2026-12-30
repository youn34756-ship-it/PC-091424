import BeltReduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {Q : ℝ → ℝ} {a b x : ℝ}

def greenL (Q : ℝ → ℝ) (x : ℝ) := ∫ z in (0:ℝ)..x, Q z*z
def greenR (Q : ℝ → ℝ) (x : ℝ) := ∫ z in x..(1:ℝ), Q z*(1-z)
def greenD (Q : ℝ → ℝ) (x : ℝ) := greenL Q x - greenR Q x

theorem unitSub (h : IntegrableOn Q unitH) (ha : 0 ≤ a) (hb : b ≤ 1) (e : a ≤ b) :
    IntervalIntegrable Q volume a b := by
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le e]
  exact h.mono_set (Icc_subset_Icc ha hb)

theorem unitPrim (h : IntegrableOn Q unitH) :
    ContinuousOn (fun x => ∫ z in (0:ℝ)..x, Q z) unitH := by
  have i : IntegrableOn Q [[(0:ℝ),1]] := by rw [uIcc_of_le zero_le_one]; exact h
  have c := intervalIntegral.continuousOn_primitive_interval i
  rw [uIcc_of_le zero_le_one] at c
  exact c

theorem unitDeriv (h : IntegrableOn Q unitH) (c : ContinuousOn Q (Ioo (0:ℝ) 1))
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => ∫ z in (0:ℝ)..y, Q z) (Q x) x :=
  intervalIntegral.integral_hasDerivAt_right (unitSub h le_rfl hx.2.le hx.1.le)
    (c.stronglyMeasurableAtFilter isOpen_Ioo x hx) (c.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem greenLI (h : IntegrableOn Q unitH) : IntegrableOn (fun z => Q z*z) unitH :=
  h.mul_continuousOn continuousOn_id isCompact_Icc

theorem greenRI (h : IntegrableOn Q unitH) : IntegrableOn (fun z => Q z*(1-z)) unitH :=
  h.mul_continuousOn (continuousOn_const.sub continuousOn_id) isCompact_Icc

theorem greenRight (h : IntegrableOn Q unitH) (hx : x ∈ unitH) :
    greenR Q x = greenR Q 0 - ∫ z in (0:ℝ)..x, Q z*(1-z) := by
  have g := greenRI h
  have m := intervalIntegral.integral_add_adjacent_intervals
    (unitSub g le_rfl hx.2 hx.1) (unitSub g hx.1 le_rfl hx.2)
  unfold greenR
  linarith

theorem greenEq (h : IntegrableOn Q unitH) (hx : x ∈ unitH) :
    potential Q x = (x-1)*greenL Q x - x*greenR Q x := by
  have t : IntegrableOn (fun z => Q z*tent x z) unitH :=
    h.mul_continuousOn (by unfold tent; fun_prop) isCompact_Icc
  have a : (∫ z in (0:ℝ)..x, Q z*tent x z) = (1-x)*greenL Q x := by
    unfold greenL
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro z hz
    simp only [tent]
    rw [min_eq_left hz.2]
    ring
  have b : (∫ z in x..(1:ℝ), Q z*tent x z) = x*greenR Q x := by
    unfold greenR
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro z hz
    simp only [tent]
    rw [min_eq_right hz.1]
    ring
  unfold potential dualVal unitH
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    ←intervalIntegral.integral_add_adjacent_intervals (unitSub t le_rfl hx.2 hx.1)
      (unitSub t hx.1 le_rfl hx.2),a,b]
  ring
#print axioms greenEq
end Gravity

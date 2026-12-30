import Profile
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Ends
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

open MeasureTheory

def size (R : ℝ → ℝ) := ∫ x in (0:ℝ)..1, R x^2

theorem existsProfile (hw : 0 < w) (hw' : w < 1) {V : ℝ} (hV : 17/54 ≤ V) :
    ∃ (m : ℝ) (R : ℝ → ℝ), 0 < m ∧ m ≤ 1 ∧ Continuous R ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ R x) ∧ (∀ x ∈ Ioo (0:ℝ) 1, 0 < R x) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, fieldAt w x (R x) = m) ∧ size R = V ∧
      StrictConcaveOn ℝ (Icc 0 1) R := by
  have p : 0 < V+1 := by linarith
  obtain ⟨a,g,e,h⟩ := smallLevel hw hw' p
  obtain ⟨R,cr,q⟩ := family hw hw' g
  have d (m : ℝ) : Continuous (R m) := cr.comp (continuous_const.prodMk continuous_id)
  have cv : Continuous (fun m => size (R m)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun m x => (R m x)^2) (μ:=volume) (by simp only [pow_two]; exact cr.mul cr) 0 1
  have j (m : ℝ) : IntervalIntegrable (fun x => R m x ^ 2) volume 0 1 :=
    ((d m).pow 2).intervalIntegrable _ _
  have lo : size (R 1) ≤ V := by
    apply le_trans _ hV
    rw [←capMass]
    exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (j _)
      ((show Continuous cap by unfold cap;fun_prop).intervalIntegrable 0 1)
      (fun x k => upperOne hw hw' k (q 1 e x (Ioo_subset_Icc_self k)))
  have hi : V ≤ size (R a) := by
    have y := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (intervalIntegrable_const (c:=V)) (j a) (by
        intro x k
        have f := Ioo_subset_Icc_self k
        have z := ((q a le_rfl x f).2.2 _ p).1.mpr (h x f)
        nlinarith)
    simpa [size] using y
  obtain ⟨m,s,v⟩ := intermediate_value_Icc' e cv.continuousOn
    (show V ∈ Icc _ _ from ⟨lo,hi⟩)
  have i (x : ℝ) (k : x ∈ Ioo (0:ℝ) 1) :=
    internal hw hw' k s.2 (q m s.1 x (Ioo_subset_Icc_self k))
  have l (x : ℝ) (k : x ∈ Ioo (0:ℝ) 1) :=
    (q m s.1 x (Ioo_subset_Icc_self k)).2.1 (i x k)
  exact ⟨m,R m,g.trans_le s.1,s.2,d m,fun x k => (q m s.1 x k).1,i,l,v,
    concaveLevel hw hw' (d m).continuousOn i l (hV.trans v.ge)⟩
#print axioms existsProfile

end Gravity


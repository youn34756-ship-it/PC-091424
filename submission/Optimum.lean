import Objective
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

open MeasureTheory
variable {R S : ℝ → ℝ} {m : ℝ}

theorem maximize (hw : 0 < w) (hw' : w < 1) (cr : ContinuousOn R (Icc 0 1))
    (hr : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ R x)
    (lev : ∀ x ∈ Ioo (0:ℝ) 1, fieldAt w x (R x) = m)
    (cs : ContinuousOn S (Icc 0 1)) (hs : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ S x)
    (vol : size S = size R) (atleast : attraction w R ≤ attraction w S) :
    EqOn R S (Icc (0:ℝ) 1) := by
  have k (x : ℝ) (h : x ∈ Ioo (0:ℝ) 1) (e : R x ≠ S x) :
      penalty w m R x < penalty w m S x := by
    have j := strictBoth hw hw' h (hr x (Ioo_subset_Icc_self h)) (hs x (Ioo_subset_Icc_self h)) e
    rw [lev x h] at j
    exact j
  have hx : ∀ᵐ x ∂dx, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have n : 0 ≤ᵐ[dx] (penalty w m S - penalty w m R) := by
    filter_upwards [hx] with x h
    change 0 ≤ penalty w m S x - penalty w m R x
    by_cases e : R x = S x
    · simp [penalty,loss,e]
    exact sub_nonneg.mpr (k x h e).le
  have z : (∫ x, (penalty w m S - penalty w m R) x ∂dx) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae n)
    simp only [Pi.sub_apply]
    rw [integral_sub (penInt w m cs) (penInt w m cr),penVal w m cs,penVal w m cr,vol]
    linarith
  have q := (integral_eq_zero_iff_of_nonneg_ae n
    ((penInt w m cs).sub (penInt w m cr))).mp z
  have eq : R =ᵐ[dx] S := by
    filter_upwards [hx,q] with x h e
    change penalty w m S x - penalty w m R x = 0 at e
    exact Classical.byContradiction fun i => (k x h i).ne (sub_eq_zero.mp e).symm
  unfold dx at eq
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at eq
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one eq cr cs

theorem largeVolume (hw : 0 < w) (hw' : w < 1) {V : ℝ} (hV : 17/54 ≤ V) :
    ∃ (m : ℝ) (R : ℝ → ℝ), 0 < m ∧ m ≤ 1 ∧ Continuous R ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ R x) ∧ (∀ x ∈ Ioo (0:ℝ) 1, 0 < R x) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, fieldAt w x (R x) = m) ∧ size R = V ∧
      StrictConcaveOn ℝ (Icc 0 1) R ∧
      ∀ S : ℝ → ℝ, ContinuousOn S (Icc 0 1) → (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ S x) →
        size S = V → ¬ EqOn R S (Icc 0 1) → attraction w S < attraction w R := by
  obtain ⟨m,R,p,q,c,h,g,k,v,r⟩ := existsProfile hw hw' hV
  refine ⟨m,R,p,q,c,h,g,k,v,r,?_⟩
  intro S cs hs vs ne
  exact lt_of_not_ge (fun a => ne (maximize hw hw' c.continuousOn h k cs hs (vs.trans v.symm) a))
#print axioms largeVolume

end Gravity


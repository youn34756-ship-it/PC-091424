import Branch
open Set
noncomputable section
namespace Gravity

/-- Conditional all-volume reduction for the radius problem. The four
remaining analytic hypotheses are listed explicitly. -/
theorem branchResult {w V θ : ℝ} (hw : 0 < w) (hw' : w < 1) (v : 0 < V)
    (ht : 0 < θ) (caps : LevelGeometry w) (low : LowConcavity w θ)
    (back : BackwardBranch w θ) (iso : LocalIsolation w θ) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc (0:ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0:ℝ) 1) R ∧ (∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z) ∧ size R = V ∧
      (∃ l r μ t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ 0 < μ ∧
        (∀ z ∈ Ioo l r, R z = t*z+a) ∧
        (∀ z ∈ Ioo (0:ℝ) l ∪ Ioo r 1, fieldAt w z (R z) = μ)) ∧
      ∀ S : ℝ → ℝ, ContinuousOn S (Icc (0:ℝ) 1) →
        ConcaveOn ℝ (Icc (0:ℝ) 1) S → (∀ z ∈ Icc (0:ℝ) 1, 0 ≤ S z) →
        size S = V → ¬ EqOn R S (Icc (0:ℝ) 1) → attraction w S < attraction w R := by
  obtain ⟨R,h,c,p,_,b⟩ := allVolumes hw hw' v caps (branchUnique hw hw' ht low back iso)
  exact ⟨R,h.cont,h.conc,h.nn,c,p,fun S cs ks ns => b S ⟨cs,ks,ns⟩⟩

#print axioms branchResult
end Gravity

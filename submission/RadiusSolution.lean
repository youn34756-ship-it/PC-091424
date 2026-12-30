import StationLocation
open Set Real MeasureTheory
noncomputable section
namespace Gravity

/-- All weights and all volumes. W is the physical volume divided by π.
The normalized attraction is the physical objective divided by 2πGρ.
This theorem is for the continuous concave radius problem. -/
theorem radiusSolution {w W : ℝ} (hw : 0 < w) (hw' : w < 1) (v : 0 < W) :
    ∃ R : ℝ → ℝ, Admissible R ∧ size R = W ∧ SingleProfile w R ∧ BestRadius w R ∧
      ∀ S : ℝ → ℝ, Admissible S → size S = W → ¬ EqOn R S unitH →
        attraction w S < attraction w R :=
  allVolumes hw hw' v (capsSolved hw hw').1 (stationaryUnique hw hw')

/-- The same result with the kernels and all shape conditions expanded. -/
theorem radiusExplicit {w W : ℝ} (hw : 0 < w) (hw' : w < 1) (v : 0 < W) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc (0:ℝ) 1) ∧ ConcaveOn ℝ (Icc (0:ℝ) 1) R ∧
      (∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z) ∧ (∫ z in (0:ℝ)..1, R z^2) = W ∧
      (∃ l r μ t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ 0 < μ ∧
        (∀ z ∈ Ioo l r, R z = t*z+a) ∧
        ∀ z ∈ Ioo (0:ℝ) l ∪ Ioo r 1,
          w*(z/(√(z^2+R z^2))^3)+(1-w)*((1-z)/(√((1-z)^2+R z^2))^3) = μ) ∧
      ∀ S : ℝ → ℝ, ContinuousOn S (Icc (0:ℝ) 1) → ConcaveOn ℝ (Icc (0:ℝ) 1) S →
        (∀ z ∈ Icc (0:ℝ) 1, 0 ≤ S z) → (∫ z in (0:ℝ)..1, S z^2) = W →
        ¬ EqOn R S (Icc (0:ℝ) 1) →
        1 - (∫ z in Ioo (0:ℝ) 1, w*(z/√(z^2+S z^2))+(1-w)*((1-z)/√((1-z)^2+S z^2))) <
        1 - (∫ z in Ioo (0:ℝ) 1, w*(z/√(z^2+R z^2))+(1-w)*((1-z)/√((1-z)^2+R z^2))) := by
  obtain ⟨R,h,e,j,_,g⟩ := radiusSolution hw hw' v
  exact ⟨R,h.cont,h.conc,h.nn,e,j,fun S c k n => g S ⟨c,k,n⟩⟩

#print axioms radiusSolution
#print axioms radiusExplicit
end Gravity

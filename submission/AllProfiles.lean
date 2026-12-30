import CapsSolved
open Set
noncomputable section
namespace Gravity
variable {w V : ℝ}

/-- Every optimum in the entire concave radius class has at most one affine belt. -/
theorem allProfiles (hw : 0 < w) (hw' : w < 1) (v : 0 < V) :
    (∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ BestRadius w R) ∧
    (∀ R : ℝ → ℝ, Admissible R → size R = V → BestRadius w R → SingleProfile w R) := by
  refine ⟨bestExists hw hw' v,?_⟩
  intro R a e b
  exact optimizerStructure hw hw' (capsSolved hw hw').1 a (v.trans_eq e.symm) b

theorem lowStationary (hw : 0 < w) (hw' : w < 1) :
    ∃ θ : ℝ, 1 < θ ∧ (∃ x r, x ∈ inside ∧ Exceptional w x r ∧ fieldAt w x r = θ) ∧
      ∀ m : ℝ, 0 < m → m ≤ θ → ∀ R S, Stationary w m R → Stationary w m S → EqOn R S unitH := by
  obtain ⟨_,θ,h,k,j⟩ := capsSolved hw hw'
  exact ⟨θ,h,j,fun m p l _ _ => lowUnique hw hw' k p l⟩

/-- Two local analytic hypotheses remain for uniqueness in the radius class. -/
theorem radiusReduction (hw : 0 < w) (hw' : w < 1) (v : 0 < V) :
    ∃ θ : ℝ, 1 < θ ∧ (∃ x r, x ∈ inside ∧ Exceptional w x r ∧ fieldAt w x r = θ) ∧
      (BackwardBranch w θ → LocalIsolation w θ →
      ∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ SingleProfile w R ∧ BestRadius w R ∧
        ∀ S : ℝ → ℝ, Admissible S → size S = V → ¬ EqOn R S unitH →
          attraction w S < attraction w R) := by
  obtain ⟨a,θ,h,k,j⟩ := capsSolved hw hw'
  exact ⟨θ,h,j,fun b i => allVolumes hw hw' v a
    (branchUnique hw hw' (zero_lt_one.trans h) k b i)⟩
#print axioms allProfiles
#print axioms lowStationary
#print axioms radiusReduction
end Gravity

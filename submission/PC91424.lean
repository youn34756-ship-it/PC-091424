import PhysicalGravity
open Set MeasureTheory Real
noncomputable section
namespace Gravity

/-- Physics Commons PC-91424. A spatial point is (z,(X,Y)), with z the height.
Each integral uses the product Lebesgue measure. Distinct admissible bodies have
strictly smaller weighted pull than the body produced here. -/
theorem pc91424 (w V G ρ : ℝ) (hw : 0 < w) (hw' : w < 1)
    (v : 0 < V) (g : 0 < G) (d : 0 < ρ) :
    let valid := fun A : Set (ℝ × ℝ × ℝ) => IsCompact A ∧ Convex ℝ A ∧
      (∀ p ∈ A, 0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0,0,0) ∈ A ∧ (1,0,0) ∈ A ∧ volume.real A = V
    let pullAt := fun (i : ℝ) (A : Set (ℝ × ℝ × ℝ)) =>
      G*ρ*(∫ p in A, |p.1-i| / (√(p.2.1^2+p.2.2^2+(p.1-i)^2))^3)
    ∃ A : Set (ℝ × ℝ × ℝ), valid A ∧
      (∀ B : Set (ℝ × ℝ × ℝ), valid B → B ≠ A →
        w*pullAt 0 B+(1-w)*pullAt 1 B < w*pullAt 0 A+(1-w)*pullAt 1 A) ∧
      ∃ R : ℝ → ℝ, ContinuousOn R (Icc (0:ℝ) 1) ∧ ConcaveOn ℝ (Icc (0:ℝ) 1) R ∧
        (∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z ∧
          ∀ X Y : ℝ, (z,X,Y) ∈ A ↔ √(X^2+Y^2) ≤ R z) ∧
        ∃ l r μ t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ 0 < μ ∧
          (∀ z ∈ Ioo l r, R z = t*z+a) ∧
          (∀ z ∈ Ioo (0:ℝ) l ∪ Ioo r 1,
          w*z/(√(z^2+R z^2))^3+(1-w)*(1-z)/(√((1-z)^2+R z^2))^3 = μ) := by
  obtain ⟨R,h,⟨l,r,μ,t,a,i,j,k,p,b,c⟩,s,e,f⟩ := solidSolution hw hw' v g d
  refine ⟨revolve R,⟨s.compact,s.convex,s.slab,s.bottom,s.top,e⟩,?_,
    R,h.cont,h.conc,?_,l,r,μ,t,a,i,j,k,p,b,?_⟩
  · rintro B ⟨u,q,y,o,z,m⟩ ne
    exact f B ⟨u,q,y,o,z⟩ m ne
  · intro z hz
    exact ⟨h.nn z hz,fun X Y => and_iff_right hz⟩
  intro z hz
  rw [mul_div_assoc,mul_div_assoc (1-w)]
  exact c z hz

#print axioms pc91424
end Gravity

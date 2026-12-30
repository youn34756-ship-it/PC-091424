import RadiusSolution
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
abbrev Plane := ℝ × ℝ
abbrev Body := ℝ × Plane

def sectionAt {X : Type} (A : Set (ℝ × X)) (z : ℝ) := Prod.mk z ⁻¹' A

theorem sectionCompact {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Set (ℝ × X)} (h : IsCompact A) (z : ℝ) : IsCompact (sectionAt A z) := by
  apply (h.image continuous_snd).of_isClosed_subset
  · exact h.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact fun x hx => ⟨(z,x),hx,rfl⟩

theorem sectionConvex {X : Type} [AddCommMonoid X] [Module ℝ X]
    {A : Set (ℝ × X)} (h : Convex ℝ A) (z : ℝ) : Convex ℝ (sectionAt A z) := by
  intro x hx y hy a b ha hb hab
  have e := h (show (z,x) ∈ A from hx) (show (z,y) ∈ A from hy) ha hb hab
  change (a*z+b*z,a • x+b • y) ∈ A at e
  rwa [←add_mul,hab,one_mul] at e

theorem sectionsVolume {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)]
    {A : Set (ℝ × X)} (h : MeasurableSet A) (k : volume A ≠ ⊤) :
    Integrable (fun x => volume.real (sectionAt A x)) ∧
    volume.real A = ∫ x, volume.real (sectionAt A x) := by
  have f : Integrable (A.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
    (integrableOn_const k).integrable_indicator h
  have e (x : ℝ) : (∫ y, A.indicator (fun _ => (1:ℝ)) (x,y)) = volume.real (sectionAt A x) := by
    have j : MeasurableSet (sectionAt A x) :=
      h.preimage (measurable_const.prodMk measurable_id)
    exact integral_indicator_one j
  have j := f.integral_prod_left
  have g := integral_prod _ f
  simp only [e] at j g
  exact ⟨j,(integral_indicator_one h).symm.trans g⟩

variable {A B : Set Plane} {a b x y z : ℝ}
def horizontal (A : Set Plane) (z : ℝ) := (fun x => (x,z)) ⁻¹' A

theorem horizontalsVolume (h : IsCompact A) :
    Integrable (fun z => volume.real (horizontal A z)) ∧
      volume.real A = ∫ z, volume.real (horizontal A z) := by
  have f : Integrable (A.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
    (integrableOn_const h.measure_lt_top.ne).integrable_indicator h.measurableSet
  have e (z : ℝ) : (∫ x, A.indicator (fun _ => (1:ℝ)) (x,z)) = volume.real (horizontal A z) := by
    have j : MeasurableSet (horizontal A z) :=
      h.measurableSet.preimage (measurable_id.prodMk measurable_const)
    exact integral_indicator_one j
  have j := f.integral_prod_right
  have g := integral_prod_symm _ f
  simp only [e] at j g
  exact ⟨j,(integral_indicator_one h.measurableSet).symm.trans g⟩

theorem horizCompact (h : IsCompact A) (z : ℝ) : IsCompact (horizontal A z) := by
  apply (h.image continuous_fst).of_isClosed_subset
  · exact h.isClosed.preimage (continuous_id.prodMk continuous_const)
  exact fun x hx => ⟨(x,z),hx,rfl⟩

theorem horizConvex (h : Convex ℝ A) (z : ℝ) : Convex ℝ (horizontal A z) := by
  intro x hx y hy a b ha hb hab
  have e := h (show (x,z) ∈ A from hx) (show (y,z) ∈ A from hy) ha hb hab
  change (a*x+b*y,a*z+b*z) ∈ A at e
  rwa [←add_mul,hab,one_mul] at e

theorem intervalForm {D : Set ℝ} (c : IsCompact D) (k : Convex ℝ D) (n : D.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ D = Icc a b := by
  obtain ⟨a,i,j⟩ := c.exists_isLeast n
  obtain ⟨b,l,r⟩ := c.exists_isGreatest n
  exact ⟨a,b,j l,Set.Subset.antisymm (fun _ h => ⟨j h,r h⟩) (k.ordConnected.out i l)⟩
#print axioms sectionsVolume
#print axioms intervalForm
end Gravity

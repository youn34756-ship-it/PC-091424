import DiskBest
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

def gravityField (w : ℝ) (p : Body) := fieldAt w p.1 (rad p.2)
def bodyScore (w : ℝ) (A : Set Body) := ∫ p in A, gravityField w p
def bySections (w : ℝ) (A : Set Body) (z : ℝ) := sliceScore w z (sectionAt A z)

theorem outsideOrInterior : ∀ᵐ z : ℝ, z ∉ unitH ∨ z ∈ inside := by
  have h : ∀ᵐ z : ℝ, z ≠ 0 := by rw [ae_iff];simp
  have i : ∀ᵐ z : ℝ, z ≠ 1 := by rw [ae_iff];simp
  filter_upwards [h,i] with z p q
  by_cases j : z ∈ unitH
  · exact Or.inr ⟨j.1.lt_of_ne p.symm,j.2.lt_of_ne q⟩
  exact Or.inl j

theorem outSection (h : Solid A) (g : z ∉ unitH) (p : Plane) (w : ℝ) :
    A.indicator (gravityField w) (z,p) = 0 :=
  Set.indicator_of_notMem (fun i => g (h.slab (z,p) i)) _

theorem sectionFormula (h : Solid A) (w z : ℝ) :
    (∫ p : Plane, A.indicator (gravityField w) (z,p)) = bySections w A z := by
  unfold bySections sliceScore
  rw [←integral_indicator (sectionCompact h.compact z).measurableSet]
  rfl

theorem boundedSection (h : Solid A) (hw : 0 < w) (hw' : w < 1) (hz : z ∈ inside) :
    0 ≤ bySections w A z ∧ bySections w A z ≤ 2*π := by
  have i := equivNN A z
  have j := (diskBest hw hw' hz i (sectionCompact h.compact z) (equivArea A z).symm).1
  rw [polarCost hz i] at j
  refine ⟨integral_nonneg (fun x => (fieldPositive hw hw' hz (rad x)).le),j.trans ?_⟩
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (bothBounds hw hw' hz _).1)

theorem bodyInt (h : Solid A) (hw : 0 < w) (hw' : w < 1) :
    Integrable (A.indicator (gravityField w)) (volume.prod volume) := by
  have g : AEStronglyMeasurable (A.indicator (gravityField w)) (volume.prod volume) := by
    have f : Measurable (gravityField w) := by
      unfold gravityField fieldAt pull rad
      fun_prop
    exact (f.indicator h.compact.measurableSet).aestronglyMeasurable
  apply (integrable_prod_iff g).mpr
  constructor
  · filter_upwards [outsideOrInterior] with z hz
    rcases hz with q|q
    · simp only [outSection h q]
      exact integrable_zero _ _ _
    have c := sectionCompact h.compact z
    exact ((sliceCont w q).continuousOn.integrableOn_compact c).integrable_indicator c.measurableSet
  have c : Integrable (unitH.indicator (fun _ => 2*π)) volume :=
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  apply c.mono' g.norm.integral_prod_right'
  filter_upwards [outsideOrInterior] with z hz
  rcases hz with q|q
  · simp [outSection h q,Set.indicator_of_notMem q]
  have p (y : Plane) : 0 ≤ A.indicator (gravityField w) (z,y) := by
    by_cases e : (z,y) ∈ A
    · rw [Set.indicator_of_mem e]
      exact (fieldPositive hw hw' q _).le
    rw [Set.indicator_of_notMem e]
  have k := boundedSection h hw hw' q
  simp only [Real.norm_eq_abs,abs_of_nonneg (p _),sectionFormula h,
    abs_of_nonneg k.1,Set.indicator_of_mem (show z ∈ unitH from Ioo_subset_Icc_self q)]
  exact k.2

theorem bodySlices (h : Solid A) (hw : 0 < w) (hw' : w < 1) :
    Integrable (bySections w A) dx ∧ bodyScore w A = ∫ z, bySections w A z ∂dx := by
  have i := bodyInt h hw hw'
  have j := i.integral_prod_left
  have g := integral_prod _ i
  simp only [sectionFormula h] at j g
  refine ⟨j.restrict,?_⟩
  unfold bodyScore
  rw [←integral_indicator h.compact.measurableSet,Measure.volume_eq_prod,g,dxUnit]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [bySections,sliceScore,h.sectionEmpty hx]
#print axioms bodySlices
end Gravity

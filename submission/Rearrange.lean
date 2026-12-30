import BodySlices
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

theorem Solid.aeSubset (h : Solid A) (k : Solid B) (v : 0 < volume.real A)
    (e : A ≤ᵐ[volume] B) : A ⊆ B := by
  have p : (interior A).Nonempty := by
    by_contra! f
    have i : volume (frontier A) = 0 := h.convex.addHaar_frontier
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    rw [frontier,f,sdiff_empty,h.compact.isClosed.closure_eq] at i
    exact (ENNReal.toReal_pos_iff.mp v).1.ne' i
  have d : interior A ⊆ B := by
    intro x hx
    by_contra g
    have j : 0 < volume (interior A \ B) :=
      (isOpen_interior.sdiff k.compact.isClosed).measure_pos volume ⟨x,hx,g⟩
    exact j.ne' (measure_mono_null (show interior A \ B ⊆ A \ B from fun _ u => ⟨interior_subset u.1,u.2⟩) (ae_le_set.mp e))
  have q := closure_minimal d k.compact.isClosed
  rwa [h.convex.closure_interior_eq_closure_of_nonempty_interior p,
    h.compact.isClosed.closure_eq] at q

theorem Solid.matchSections (h : Solid A) (k : Solid B) (v : 0 < volume.real A)
    (e : volume.real A = volume.real B)
    (j : ∀ᵐ z ∂dx, sectionAt A z ≤ᵐ[volume] sectionAt B z) : A = B := by
  have t : A ≤ᵐ[volume] B := by
    have m : MeasurableSet {p : Body | p ∈ A → p ∈ B} := by
      have d := (h.compact.measurableSet.diff k.compact.measurableSet).compl
      rwa [show {p : Body | p ∈ A → p ∈ B} = (A \ B)ᶜ by ext p;simp]
    apply (Measure.ae_prod_iff_ae_ae (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure Plane)) m).mpr
    have z := (ae_restrict_iff' measurableSet_Ioo).mp j
    filter_upwards [outsideOrInterior,z] with x hx f
    rcases hx with i|i
    · exact Eventually.of_forall fun y g => (i (h.slab (x,y) g)).elim
    exact f i
  have q : volume B ≤ volume A := (ENNReal.toReal_le_toReal k.compact.measure_lt_top.ne
    h.compact.measure_lt_top.ne).mp e.ge
  have eq := ae_eq_of_ae_subset_of_measure_ge t q h.compact.measurableSet.nullMeasurableSet
    k.compact.measure_lt_top.ne
  exact Set.Subset.antisymm (h.aeSubset k v t) (k.aeSubset h (v.trans_eq e) eq.symm.le)

theorem revolveAttraction (h : Admissible R) (hw : 0 < w) (hw' : w < 1) :
    bodyScore w (revolve R) = attraction w R*(2*π) := by
  have u : bySections w (revolve R) =ᵐ[dx] fun z => (1-loss w R z)*(2*π) := by
    filter_upwards [openAE] with z hz
    rw [bySections,sectionRevolve _ (Ioo_subset_Icc_self hz),
      polarCost hz (h.nn _ (Ioo_subset_Icc_self hz))]
    rfl
  rw [(bodySlices (revolveSolid h) hw hw').2,integral_congr_ae u,integral_mul_const,
    integral_sub oneDx (lossInt w h.cont),dxOne,attraction]

theorem strictRearrangement (h : Solid A) (v : 0 < volume.real A)
    (hw : 0 < w) (hw' : w < 1) :
    ∃ R : ℝ → ℝ, Admissible R ∧ volume.real A = π*size R ∧
      bodyScore w A ≤ attraction w R*(2*π) ∧
      (bodyScore w A = attraction w R*(2*π) → A = revolve R) := by
  obtain ⟨R,i,l,g⟩ := h.radius
  obtain ⟨a,z⟩ := bodySlices h hw hw'
  have k := revolveSolid i
  obtain ⟨b,t⟩ := bodySlices k hw hw'
  have d (x : ℝ) (hx : x ∈ inside) := diskBest hw hw' hx (i.nn x (Ioo_subset_Icc_self hx))
    (sectionCompact h.compact x) (g x hx).symm
  have e : bySections w A ≤ᵐ[dx] bySections w (revolve R) := by
    filter_upwards [openAE] with x hx
    unfold bySections
    rw [sectionRevolve _ (Ioo_subset_Icc_self hx)]
    exact (d x hx).1
  refine ⟨R,i,l,?_⟩
  rw [←revolveAttraction i hw hw',t,z]
  refine ⟨integral_mono_ae a b e,fun f => ?_⟩
  apply h.matchSections k v (l.trans (revolveVolume i).symm)
  filter_upwards [openAE,equalInt a b e f] with x hx p
  unfold bySections at p
  rw [sectionRevolve _ (Ioo_subset_Icc_self hx)] at p ⊢
  exact (d _ hx).2 p
#print axioms strictRearrangement
end Gravity

import SolidRadius
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Convex.Measure
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B : Set Body} {a b x y z u v w V : ℝ} {R S : ℝ → ℝ}

def rad (p : Plane) := √(p.1^2+p.2^2)
def disk (r : ℝ) := {p : Plane | rad p ≤ r}
def revolve (R : ℝ → ℝ) := {p : Body | p.1 ∈ unitH ∧ rad p.2 ≤ R p.1}

theorem radCont : Continuous rad := by unfold rad;fun_prop
theorem radNN (p : Plane) : 0 ≤ rad p := Real.sqrt_nonneg _
theorem radZero : rad 0 = 0 := by simp [rad]
theorem radSq (p : Plane) : rad p^2 = p.1^2+p.2^2 := Real.sq_sqrt (by positivity)

theorem radNorm (p : Plane) : rad p = ‖Complex.equivRealProdCLM.symm p‖ := by
  change rad p = ‖Complex.equivRealProd.symm p‖
  rw [Complex.norm_def,Complex.equivRealProd_symm_apply,Complex.normSq_add_mul_I]
  rfl

theorem radConvex (p q : Plane) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rad (a • p+b • q) ≤ a*rad p+b*rad q := by
  rw [radNorm,radNorm,radNorm,map_add,map_smul,map_smul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb])

theorem diskCompact (r : ℝ) : IsCompact (disk r) := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-r) r ×ˢ Icc (-r) r)).of_isClosed_subset (isClosed_le radCont continuous_const)
  intro p hp
  have h : rad p ≤ r := hp
  have i : |p.1| ≤ rad p := by unfold rad;exact Real.abs_le_sqrt (by nlinarith)
  have j : |p.2| ≤ rad p := by unfold rad;exact Real.abs_le_sqrt (by nlinarith)
  exact ⟨abs_le.mp (i.trans h),abs_le.mp (j.trans h)⟩

theorem revolveSolid (g : Admissible R) : Solid (revolve R) := by
  constructor
  · obtain ⟨z,hz,k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) g.cont
    have c : IsClosed (revolve R) := by
      let D := {p : Body | p.1 ∈ unitH}
      have d : IsClosed D := isClosed_Icc.preimage continuous_fst
      have i : ContinuousOn (fun p : Body => R p.1) D :=
        g.cont.comp continuous_fst.continuousOn (fun _ h => h)
      have j : ContinuousOn (fun p : Body => rad p.2) D :=
        (radCont.comp continuous_snd).continuousOn
      have e := (j.sub i).preimage_isClosed_of_isClosed d (isClosed_Iic (a:=(0:ℝ)))
      simpa [D,revolve,Set.inter_def,Set.preimage,sub_nonpos] using e
    apply (isCompact_Icc.prod (diskCompact (R z))).of_isClosed_subset c
    exact fun _ h => ⟨h.1,h.2.trans (k h.1)⟩
  · intro p hp q hq a b ha hb s
    exact ⟨g.conc.1 hp.1 hq.1 ha hb s,(radConvex p.2 q.2 ha hb).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
        (mul_le_mul_of_nonneg_left hq.2 hb)).trans (g.conc.2 hp.1 hq.1 ha hb s))⟩
  · exact fun _ h => h.1
  · have i : (0:ℝ) ∈ unitH := left_mem_Icc.mpr zero_le_one
    exact ⟨i,radZero.le.trans (g.nn _ i)⟩
  · have i : (1:ℝ) ∈ unitH := right_mem_Icc.mpr zero_le_one
    exact ⟨i,radZero.le.trans (g.nn _ i)⟩

theorem sectionRevolve (R : ℝ → ℝ) (hx : x ∈ unitH) :
    sectionAt (revolve R) x = disk (R x) := by
  ext y
  exact and_iff_right hx
#print axioms revolveSolid
end Gravity

import AllVolumes
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2200000
variable {R S : ℝ → ℝ} {w μ : ℝ}

def testedField (w : ℝ) (R S : ℝ → ℝ) (x : ℝ) := R x * S x * fieldAt w x (R x)

theorem testedMeas (w : ℝ) (h : Admissible R) (k : Admissible S) :
    AEStronglyMeasurable (testedField w R S) dx :=
  (((h.cont.mul k.cont).mono Ioo_subset_Icc_self).mul
    (fieldAlong h.cont w)).aestronglyMeasurable measurableSet_Ioo

theorem testedPos (hw : 0 < w) (hw' : w < 1) (h : Admissible R) (k : Admissible S) :
    0 ≤ᵐ[dx] testedField w R S := by
  filter_upwards [openAE] with x hx
  exact mul_nonneg (mul_nonneg (h.nn x (Ioo_subset_Icc_self hx))
    (k.nn x (Ioo_subset_Icc_self hx))) (fieldPositive hw hw' hx _).le

theorem Stationary.tested (s : Stationary w μ R) (k : Admissible S) :
    Integrable (testedField w R S) dx ∧ (∫ x, testedField w R S x ∂dx) ≤ μ*pairing R S := by
  let Q := fun x => R x*(fieldAt w x (R x)-μ)
  have a : Integrable (fun x => Q x*S x) dx := by
    rw [dxUnit]
    exact s.variational.int.mul_continuousOn k.cont isCompact_Icc
  have b := (pairInt s.adm.cont k.cont).const_mul μ
  have e : testedField w R S = fun x => Q x*S x + μ*(R x*S x) := by
    funext x; unfold testedField Q; ring
  have p : (∫ x, Q x*S x ∂dx) ≤ 0 := by
    rw [dxUnit]
    exact s.variational.test S k.cont k.conc k.nn
  rw [e]
  constructor
  · exact a.add b
  · rw [integral_add a b,integral_const_mul]
    exact add_le_of_nonpos_left p

theorem Stationary.radial (s : Stationary w μ R) :
    radialTotal w R = μ*size R := by
  have eq := s.variational.orth
  unfold dualVal at eq
  rw [←dxUnit] at eq
  have a := (s.tested s.adm).1
  have b := (squareInt s.adm.cont).const_mul μ
  have e : (fun x => R x*(fieldAt w x (R x)-μ)*R x) =
      fun x => testedField w R R x - μ*R x^2 := by
    funext x; unfold testedField;ring
  rw [e,integral_sub a b,integral_const_mul] at eq
  rw [sizeDx,← sub_eq_zero]
  simpa only [radialTotal,radialLoad,pow_two,testedField] using eq

theorem dxOne : (∫ _ : ℝ, (1:ℝ) ∂dx) = 1 := by
  rw [dxUnit,setIntegral_const,smul_eq_mul,unitH,Real.volume_real_Icc]
  norm_num

theorem Stationary.sizeBound (s : Stationary w μ R) (hw : 0 < w) (hw' : w < 1) : μ*size R ≤ 1 := by
  rw [←s.radial]
  have q : radialLoad w R ≤ᵐ[dx] fun _ => (1:ℝ) := by
    filter_upwards [openAE] with x hx
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact loadBound hw hw' hx _)
  exact (integral_mono_ae (loadInt hw hw' s.adm.cont) oneDx q).trans_eq dxOne
#print axioms Stationary.sizeBound
end Gravity

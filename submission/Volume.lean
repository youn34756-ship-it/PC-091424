import Cap
import Barrier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Function
open MeasureTheory Set
open scoped Interval
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

variable {R : ℝ → ℝ} {μ : ℝ}

theorem capMass : (∫ x in (0:ℝ)..1, cap x) = 17/54 := by
  have j : ∀ x ∈ [[(0:ℝ),1]], HasDerivAt (fun y : ℝ => y^2/2-y^3/3+4/27*y) (cap x) x := by
    intro x _
    have i := hasDerivAt_id' x
    apply ((((i.fun_pow 2).div_const 2).sub ((i.fun_pow 3).div_const 3)).add (i.const_mul (4/27))).congr_deriv
    unfold cap
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt j
    ((show Continuous cap by unfold cap; fun_prop).intervalIntegrable 0 1)]
  norm_num

theorem extendLe {F G : ℝ → ℝ} (cf : ContinuousOn F (Icc 0 1))
    (cg : ContinuousOn G (Icc 0 1)) (i : ∀ x ∈ Ioo 0 1, F x ≤ G x) :
    ∀ x ∈ Icc 0 1, F x ≤ G x := by
  intro x hx
  have z : x ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  have := mem_closure_iff_nhdsWithin_neBot.mp z
  exact le_of_tendsto_of_tendsto ((cf x hx).mono Ioo_subset_Icc_self)
    ((cg x hx).mono Ioo_subset_Icc_self) (eventually_mem_nhdsWithin.mono fun y e => i y e)

theorem big (hw : 0 < w) (hw' : w < 1) (cf : ContinuousOn R (Icc 0 1))
    (k : ∀ x ∈ Ioo 0 1, fieldAt w x (R x) = μ)
    (vol : 17/54 ≤ ∫ x in (0:ℝ)..1, R x ^ 2) : μ ≤ 1 := by
  by_contra! h
  have i (x : ℝ) (e : x ∈ Ioo 0 1) : R x^2 < cap x :=
    capBound hw hw' e.1 e.2 (by rwa [k x e])
  have f : ContinuousOn (fun x => R x ^ 2) (Icc 0 1) := cf.pow 2
  have g : ContinuousOn cap (Icc 0 1) := by unfold cap; fun_prop
  have l := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one f g (fun x e => extendLe f g (fun z a => (i z a).le) x (Ioc_subset_Icc_self e))
      ⟨1/2, by constructor <;> norm_num,i _ (by constructor <;> norm_num)⟩
  rw [capMass] at l
  exact l.not_ge vol
#print axioms big

end Gravity


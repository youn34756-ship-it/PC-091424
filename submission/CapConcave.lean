import Unbroken
import BranchResult
import Mathlib.Analysis.Convex.Deriv
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}

theorem radiusEq {s : ℝ} (e : IsRadius w m x r) (f : IsRadius w m x s) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · have p := e.1.trans_lt h
    exact False.elim (((e.2.2 s p).2.mp h).ne (f.2.1 p))
  · exact h
  · have p := f.1.trans_lt h
    exact False.elim (((f.2.2 r p).2.mp h).ne (e.2.1 p))

theorem mildConcave (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (i : Ioo a b ⊆ inside)
    (h : ∀ x ∈ Ioo a b, Mild w x (F x)) : ConcaveOn ℝ (Icc a b) F := by
  have d (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (deriv F) (curvatureAt w x (F x)) x := by
    have p := (h x hx).1
    apply (tangentD hw hw' cf lev (i hx) p).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (levelD hw hw' cf lev (i hy) (h y hy).1).deriv
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) cf.continuousOn
  all_goals rw [interior_Icc];intro x hx
  · exact (levelD hw hw' cf lev (i hx) (h x hx).1).differentiableAt.differentiableWithinAt
  · exact (d x hx).differentiableAt.differentiableWithinAt
  · change deriv (deriv F) x ≤ 0
    have p := (h x hx).1
    rw [(d x hx).deriv,normCurve (i hx) p]
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (h x hx).2.2.2 p.le)
      (forcePositive hw hw' (i hx) p).le

theorem supportData (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (hx : x ∈ inside) (p : 0 < F x)
    (e : ∀ᶠ z in 𝓝 x, F z ≤ F x+t*(z-x)) :
    t = tangent w x (F x) ∧ G2 w x (F x) ≤ 0 := by
  let f (z : ℝ) := F x+t*(z-x)-F z
  let g (z : ℝ) := t-tangent w z (F z)
  have h : IsLocalMin f x := by
    change ∀ᶠ z in 𝓝 x, f x ≤ f z
    filter_upwards [e] with z hz
    unfold f
    linarith
  have d : ∀ᶠ z in 𝓝 x, HasDerivAt f (g z) z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2,cf.continuousAt.eventually (lt_mem_nhds p)] with z j k
    apply (((((hasDerivAt_id' z).sub_const x).const_mul t).const_add (F x)).sub
      (levelD hw hw' cf lev j k)).congr_deriv
    unfold g
    ring
  refine ⟨sub_eq_zero.mp (h.hasDerivAt_eq_zero d.self_of_nhds),?_⟩
  have q := secondNecessary h d ((tangentD hw hw' cf lev hx p).const_sub t)
  rw [normCurve hx p] at q
  by_contra! j
  exact q.not_gt (neg_neg_of_pos (div_pos (div_pos j p) (forcePositive hw hw' hx p)))

theorem Sheet.before (s : Sheet w R) (a : Onset w R u y) (p : 1 ≤ m) (k : m ≤ u)
    (hx : x ∈ inside) : Mild w x (R m x) := by
  rcases k.eq_or_lt with e|e
  · subst m
    apply s.mildPast hx
    filter_upwards [Ioo_mem_nhdsLT a.high] with t h
    exact a.first t h.1.le h.2 x hx
  exact (a.first m p e x hx).mild

theorem Sheet.low (s : Sheet w R) (a : Onset w R u y) : LowConcavity w u := by
  intro t _ k F cf lev
  apply mildConcave s.pos s.small cf lev (Subset.rfl)
  intro z hz
  rcases le_total t 1 with p|p
  · exact (goodLow s.pos s.small hz (lev _ (Ioo_subset_Icc_self hz)) p).mild
  have j := Ioo_subset_Icc_self hz
  rw [radiusEq (lev z j) (s.level t p z j)]
  exact s.before a p k hz
#print axioms Sheet.low
#print axioms supportData
end Gravity

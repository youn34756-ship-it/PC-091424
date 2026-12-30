import Line
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Compact
open Set Filter
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {R F : ℝ → ℝ} {c l r : ℝ}

theorem supportConcave (h : ConcaveOn ℝ (Icc (0:ℝ) 1) R)
    (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ t : ℝ, ∀ z ∈ Icc (0:ℝ) 1, R z ≤ R c+t*(z-c) := by
  let S := (fun z : ℝ => (R z-R c)/(z-c)) '' Ioc c 1
  have ne : S.Nonempty := ⟨_,1,⟨hc.2,le_rfl⟩,rfl⟩
  have ub (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (xc : x < c) :
      (R c-R x)/(c-x) ∈ upperBounds S := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.slope_anti_adjacent hx ⟨hc.1.le.trans hz.1.le,hz.2⟩ xc hz.1
  have bdd : BddAbove S := ⟨_,ub 0 (left_mem_Icc.mpr zero_le_one) hc.1⟩
  refine ⟨sSup S,?_⟩
  intro z hz
  rcases lt_trichotomy z c with lt|eq|gt
  · have k := (le_div_iff₀ (sub_pos.mpr lt)).mp (csSup_le ne (ub z hz lt))
    linarith
  · simp [eq]
  · have k : (R z-R c)/(z-c) ≤ sSup S := le_csSup bdd ⟨z,⟨gt,hz.2⟩,rfl⟩
    linarith [(div_le_iff₀ (sub_pos.mpr gt)).mp k]

def OuterCaps (F : ℝ → ℝ) : Prop :=
  ∀ c ∈ Ioo (0:ℝ) 1, 0 < F c → ∀ t : ℝ, 0 < F c-t*c → 0 < F c+t*(1-c) →
    (∀ᶠ z in 𝓝 c, F z ≤ F c+t*(z-c)) →
    ConcaveOn ℝ (Icc 0 c) F ∨ ConcaveOn ℝ (Icc c 1) F

theorem capAtPeak (caps : OuterCaps F) (h : ConcaveOn ℝ (Icc (0:ℝ) 1) R)
    (nn : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ R z)
    (hc : c ∈ Ioo (0:ℝ) 1) (pos : R c < F c)
    (m : ∀ᶠ z in 𝓝 c, F z-R z ≤ F c-R c) :
    ConcaveOn ℝ (Icc 0 c) F ∨ ConcaveOn ℝ (Icc c 1) F := by
  obtain ⟨t,ht⟩ := supportConcave h hc
  refine caps c hc ((nn c (Ioo_subset_Icc_self hc)).trans_lt pos) t ?_ ?_ ?_
  · have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
    linarith [ht 0 z,nn 0 z]
  · have z : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
    linarith [ht 1 z,nn 1 z]
  · filter_upwards [m,Icc_mem_nhds hc.1 hc.2] with z mz hz
    linarith [ht z hz]

theorem dipImpossible {u v x t a : ℝ} (h : ConcaveOn ℝ (Icc l r) F)
    (lu : l ≤ u) (uv : u < v) (vx : v < x) (xr : x ≤ r)
    (p : t*u+a < F u) (q : F v < t*v+a) (s : t*x+a < F x) : False := by
  have b := h.slope_anti_adjacent (show u ∈ Icc l r from ⟨lu,by linarith⟩)
    (show x ∈ Icc l r from ⟨by linarith,xr⟩) uv vx
  have z : t < (F x-F v)/(x-v) := (lt_div_iff₀ (sub_pos.mpr vx)).mpr (by linarith)
  have y : (F v-F u)/(v-u) < t := (div_lt_iff₀ (sub_pos.mpr uv)).mpr (by linarith)
  exact (not_lt_of_ge b) (y.trans z)

#print axioms capAtPeak
end Gravity

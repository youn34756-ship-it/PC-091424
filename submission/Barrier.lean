import Bounds
open Filter Set Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1500000
variable {x r t w : ℝ}

variable {R : ℝ → ℝ} {μ a b c : ℝ}

theorem strictInside (hw : 0 < w) (hw' : w < 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (cont : ContinuousOn R (Icc a b))
    (pos : ∀ y ∈ Ioo a b, 0 < R y)
    (lev : ∀ y ∈ Ioo a b, fieldAt w y (R y) = μ)
    (μ1 : μ ≤ 1) (la : t*a+c ≤ R a) (lb : t*b+c ≤ R b)
    (ax : a < x) (xb : x < b) : t*x+c < R x := by
  let f := fun z => R z - (t*z+c)
  have cf : ContinuousOn f (Icc a b) := cont.sub (by fun_prop)
  have g (y : ℝ) (hy : y ∈ Ioo a b) (k : IsMinOn f (Icc a b) y) : False := by
    have h := lt_of_le_of_lt ha hy.1
    have i := lt_of_lt_of_le hy.2 hb
    have e : t*y+(c+f y) = R y := by dsimp [f]; ring
    have u : 0 < t*y+(c+f y) := e.symm ▸ pos y hy
    have o : y*(1-y) < (t*y+(c+f y))^2 := by
      rw [e]
      exact above hw hw' h i ((lev y hy).le.trans μ1)
    apply noMinimum hw hw' h i u o
    have j : ∀ᶠ z in 𝓝 y, 0 < t*z+(c+f y) :=
      (show Continuous (fun z : ℝ => t*z+(c+f y)) by fun_prop).continuousAt.eventually
        (lt_mem_nhds u)
    change ∀ᶠ z in 𝓝 y, fieldAt w y (t*y+(c+f y)) ≤ fieldAt w z (t*z+(c+f y))
    filter_upwards [j,Ioo_mem_nhds hy.1 hy.2] with z hz p
    have p' : t*z+(c+f y) ≤ R z := by
      have s : f y ≤ f z := k (Ioo_subset_Icc_self p)
      change f y ≤ R z - (t*z+c) at s
      linarith
    rw [e,lev y hy,←lev z p]
    rcases p'.eq_or_lt with q|q
    · exact le_of_eq (congrArg (fieldAt w z) q.symm)
    exact (fieldAnti hw hw' (ha.trans_lt p.1) (p.2.trans_le hb) hz.le q).le
  obtain ⟨y,hy,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ax.trans xb).le) cf
  have n : 0 ≤ f y := by
    rcases hy.1.eq_or_lt with e|l
    · rw [←e]; exact sub_nonneg.mpr la
    rcases hy.2.eq_or_lt with e|r
    · rw [e]; exact sub_nonneg.mpr lb
    exact (g _ ⟨l,r⟩ m).elim
  by_contra! h
  apply g x ⟨ax,xb⟩
  intro z hz
  exact (sub_nonpos.mpr h).trans (n.trans (m hz))

#print axioms strictInside

end Gravity


import TiltRadial
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

variable {F : ℝ → ℝ}
def capRatio (F : ℝ → ℝ) (s x : ℝ) := F x / riseFactor s x

structure Summit (F : ℝ → ℝ) (a b s x : ℝ) : Prop where
  domain : x ∈ Icc a b
  max : IsMaxOn (capRatio F s) (Icc a b) x

theorem Summit.unique (i : Icc a b ⊆ unitH) (k : StrictConcaveOn ℝ (Icc a b) F)
    (hs : -1 < s) (h : Summit F a b s x) (g : Summit F a b s y) : x = y := by
  by_contra bad
  let z := (1/2:ℝ)*x+(1/2:ℝ)*y
  have j : z ∈ Icc a b := by
    unfold z; constructor <;> linarith [h.domain.1,h.domain.2,g.domain.1,g.domain.2]
  have p := k.2 h.domain g.domain bad (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at p
  let r := capRatio F s x
  have l : F x = r*riseFactor s x :=
    (div_eq_iff (risePos hs (i h.domain)).ne').mp rfl
  have u : F y = r*riseFactor s y := (div_eq_iff (risePos hs (i g.domain)).ne').mp
    (le_antisymm (h.max g.domain) (g.max h.domain))
  have f : F z ≤ r*riseFactor s z := (div_le_iff₀ (risePos hs (i j))).mp (h.max j)
  unfold riseFactor at l u f
  unfold z at f
  linarith

theorem summitSelect (cf : Continuous F) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1)
    (k : StrictConcaveOn ℝ (Icc a b) F) :
    ∃ U : ℝ → ℝ, ∀ s, -1 < s → ContinuousAt U s ∧ Summit F a b s (U s) := by
  have i : Icc a b ⊆ unitH := Icc_subset_Icc ha hb
  have h (s : ℝ) : ∃ x, -1 < s → Summit F a b s x := by
    by_cases hs : -1 < s
    · have c : ContinuousOn (capRatio F s) (Icc a b) :=
        cf.continuousOn.div (show ContinuousOn (riseFactor s) (Icc a b) by
          unfold riseFactor;fun_prop) (fun x hx => (risePos hs (i hx)).ne')
      obtain ⟨x,j,f⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) c
      exact ⟨x,fun _ => ⟨j,f⟩⟩
    exact ⟨a,fun g => (hs g).elim⟩
  choose U g using h
  refine ⟨U,fun s hs => ⟨?_,g s hs⟩⟩
  change Tendsto U (𝓝 s) (𝓝 (U s))
  by_contra bad
  obtain ⟨S,d,f⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
  obtain ⟨t,ct,j⟩ := exists_seq_forall_of_frequently (f.and_eventually
    (Filter.eventually_mem_set.mpr (lt_mem_nhds hs)))
  obtain ⟨z,hz,φ,l,cz⟩ := isCompact_Icc.tendsto_subseq (fun n => (g _ (j n).2).domain)
  have v := ct.comp l.tendsto_atTop
  have aux {Z : ℕ → ℝ} {y : ℝ} (hy : y ∈ Icc a b) (cy : Tendsto Z atTop (𝓝 y)) :
      Tendsto (fun n => capRatio F (t (φ n)) (Z n)) atTop (𝓝 (capRatio F s y)) :=
    ((cf.tendsto _).comp cy).div (tendsto_const_nhds.add (v.mul cy)) (risePos hs (i hy)).ne'
  have q : Summit F a b s z := by
    refine ⟨hz,?_⟩
    intro y hy
    apply le_of_tendsto_of_tendsto (aux hy tendsto_const_nhds) (aux hz cz)
    exact Eventually.of_forall fun n => (g _ (j (φ n)).2).max hy
  rw [q.unique i k hs (g s hs)] at cz
  obtain ⟨n,e⟩ := (cz.eventually (Filter.eventually_mem_set.mpr d)).exists
  exact (j (φ n)).1 e

theorem strictCap (hw : 0 < w) (hw' : w < 1) (cf : Continuous F)
    (lev : ∀ z ∈ unitH, IsRadius w m z (F z)) (i : Ioo a b ⊆ inside)
    (h : ∀ x ∈ Ioo a b, Good w x (F x)) : StrictConcaveOn ℝ (Icc a b) F := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) cf.continuousOn
  rw [interior_Icc]
  intro x hx
  have d : HasDerivAt (deriv F) (curvatureAt w x (F x)) x := by
    apply (tangentD hw hw' cf lev (i hx) (h x hx).1).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (levelD hw hw' cf lev (i hy) (h y hy).1).deriv
  change deriv (deriv F) x < 0
  rw [d.deriv]
  exact curveNeg hw hw' (i hx) (h x hx).1 (h x hx).2.2.2
#print axioms summitSelect
#print axioms strictCap
end Gravity

import NoZeroLine
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

theorem Summit.ofLocal (i : Icc a b ⊆ unitH) (k : StrictConcaveOn ℝ (Icc a b) F)
    (hs : -1 < s) (hx : x ∈ Icc a b) (g : IsLocalMax (capRatio F s) x) :
    Summit F a b s x := by
  refine ⟨hx,?_⟩
  intro y hy
  by_contra! bad
  let z := fun t : ℝ => (1-t)*x+t*y
  have c : Tendsto z (𝓝[>] 0) (𝓝 x) := by
    have e : z 0 = x := by simp [z]
    exact e ▸ ((show Continuous z by unfold z;fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have e : ∀ᶠ u in 𝓝 x, capRatio F s u ≤ capRatio F s x := g
  obtain ⟨t,ht,q⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (c.eventually e)).exists
  have j : z t ∈ Icc a b := k.1 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have l := k.concaveOn.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  simp only [smul_eq_mul] at l
  let m := capRatio F s x
  have r : F x = m*riseFactor s x := (div_eq_iff (risePos hs (i hx)).ne').mp rfl
  have u : m*riseFactor s y < F y := (lt_div_iff₀ (risePos hs (i hy))).mp (lt_of_not_ge bad)
  have v : F (z t) ≤ m*riseFactor s (z t) := (div_le_iff₀ (risePos hs (i j))).mp q
  unfold riseFactor at r u v
  unfold z at v
  linarith [mul_lt_mul_of_pos_left u ht.1,congrArg (fun a => (1-t)*a) r]

theorem Summits.peak (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (hs : -1 < s) (hx : x ∈ inside) (hp : 0 < capRatio F s x)
    (g : IsLocalMax (capRatio F s) x) : x = U s ∨ x = V s := by
  obtain ⟨i,j,z⟩ := h.edges
  rcases le_or_gt x a with d|d
  · have q : Icc 0 a ⊆ unitH := Icc_subset_Icc le_rfl (j.trans z).le
    exact Or.inl ((Summit.ofLocal q h.left hs ⟨hx.1.le,d⟩ g).unique q h.left hs
      (k.left s hs).2)
  rcases le_or_gt b x with e|e
  · have q : Icc b 1 ⊆ unitH := Icc_subset_Icc (i.trans j).le le_rfl
    exact Or.inr ((Summit.ofLocal q h.right hs ⟨e,hx.2.le⟩ g).unique q h.right hs
      (k.right s hs).2)
  let t := capRatio F s x
  have u : F x = t*riseFactor s x := (div_eq_iff (risePos hs
    (Ioo_subset_Icc_self hx)).ne').mp rfl
  have p : 0 < F x := u.symm ▸ mul_pos hp (risePos hs (Ioo_subset_Icc_self hx))
  have r : 0 < t := hp
  unfold riseFactor at u
  exfalso
  apply h.noPeak x ⟨d,e⟩ (t*s) p (by linarith) (by nlinarith [mul_lt_mul_of_pos_left hs r])
  have f : ∀ᶠ y in 𝓝 x, capRatio F s y ≤ t := g
  filter_upwards [f,Icc_mem_nhds hx.1 hx.2] with y hy q
  have v := (div_le_iff₀ (risePos hs q)).mp hy
  unfold riseFactor at v
  linarith
#print axioms Summits.peak
end Gravity

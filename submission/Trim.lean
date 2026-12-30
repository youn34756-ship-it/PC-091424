import SupportCap
open Set
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
abbrev unitH := Icc (0:ℝ) 1
variable {R : ℝ → ℝ} {l c : ℝ}
def tipped (R : ℝ → ℝ) (p x : ℝ) := R x-p*x

theorem tipConcave (h : ConcaveOn ℝ unitH R) (p : ℝ) :
    ConcaveOn ℝ unitH (tipped R p) := by
  refine ⟨h.1,?_⟩
  intro x hx y hy a b ha hb e
  have z := h.2 hx hy ha hb e
  simp only [smul_eq_mul,tipped] at z ⊢
  linarith

theorem minMemH (hx : l ∈ unitH) (hc : c ∈ unitH) : min l c ∈ unitH :=
  ⟨le_min hx.1 hc.1,(min_le_left _ _).trans hx.2⟩
theorem maxMemH (hx : l ∈ unitH) (hc : c ∈ unitH) : max l c ∈ unitH :=
  ⟨hx.1.trans (le_max_left _ _),max_le hx.2 hc.2⟩

theorem toPeak (h : ConcaveOn ℝ unitH R) (hc : c ∈ unitH)
    (m : IsMaxOn R unitH c) {x y : ℝ} (hx : x ∈ unitH)
    (u : x ≤ y) (v : y ≤ c) : R x ≤ R y := by
  rcases u.eq_or_lt with rfl|a
  · exact le_rfl
  rcases v.eq_or_lt with rfl|b
  · exact m hx
  have k := h.slope_anti_adjacent hx hc a b
  have p := m (show y ∈ unitH from ⟨hx.1.trans a.le,b.le.trans hc.2⟩)
  have q := (div_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr b.le)).trans k
  rw [le_div_iff₀ (sub_pos.mpr a), zero_mul] at q
  exact sub_nonneg.mp q

theorem fromPeak (h : ConcaveOn ℝ unitH R) (hc : c ∈ unitH)
    (m : IsMaxOn R unitH c) {x y : ℝ} (hy : y ∈ unitH)
    (u : c ≤ x) (v : x ≤ y) : R y ≤ R x := by
  rcases v.eq_or_lt with rfl|b
  · exact le_rfl
  rcases u.eq_or_lt with rfl|a
  · exact m hy
  have k := h.slope_anti_adjacent hc hy a b
  have p := m (show x ∈ unitH from ⟨hc.1.trans a.le,b.le.trans hy.2⟩)
  have q := k.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) (sub_nonneg.mpr a.le))
  rw [div_le_iff₀ (sub_pos.mpr b),zero_mul] at q
  exact sub_nonpos.mp q

theorem trimLeft (h : ConcaveOn ℝ unitH R) (hc : c ∈ unitH)
    (m : IsMaxOn R unitH c) : ConcaveOn ℝ unitH (fun z => R (min z c)) := by
  refine ⟨h.1,?_⟩
  intro x hx y hy a b ha hb e
  have mx := minMemH hx hc
  have my := minMemH hy hc
  refine (h.2 mx my ha hb e).trans (toPeak h hc m (h.1 mx my ha hb e) ?_ (min_le_right _ _))
  simp only [smul_eq_mul]
  apply le_min
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  · linarith [mul_le_mul_of_nonneg_left (min_le_right x c) ha,
      mul_le_mul_of_nonneg_left (min_le_right y c) hb,congrArg (fun z => z*c) e]

theorem trimRight (h : ConcaveOn ℝ unitH R) (hc : c ∈ unitH)
    (m : IsMaxOn R unitH c) : ConcaveOn ℝ unitH (fun z => R (max z c)) := by
  refine ⟨h.1,?_⟩
  intro x hx y hy a b ha hb e
  have mx := maxMemH hx hc
  have my := maxMemH hy hc
  refine (h.2 mx my ha hb e).trans (fromPeak h hc m (h.1 mx my ha hb e) (le_max_right _ _) ?_)
  simp only [smul_eq_mul]
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · linarith [mul_le_mul_of_nonneg_left (le_max_right x c) ha,
      mul_le_mul_of_nonneg_left (le_max_right y c) hb,congrArg (fun z => z*c) e]
#print axioms trimLeft
#print axioms trimRight
end Gravity

import ConePole
open Set MeasureTheory Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {Q R : ℝ → ℝ} {w μ c a b : ℝ}

theorem greenZeroNear (test : ConeTest Q R)
    (cq : ContinuousOn Q (Ioo (0:ℝ) 1))
    (ec : c=0 ∨ c=1) (hc : greenD Q c ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ unitH, z ≠ c → dist z c < ε → 0 < potential Q z := by
  have mem : c ∈ unitH := by rcases ec with rfl|rfl <;> simp [unitH]
  obtain ⟨ε,e,k⟩ := Metric.continuousWithinAt_iff.mp ((greenCont test.int).2 c mem)
    |greenD Q c| (abs_pos.mpr hc)
  refine ⟨ε,e,?_⟩
  intro z hz neq ds
  apply (tentNonnegative test hz).lt_of_ne
  intro h
  have m (a b : ℝ) (a0 : 0 ≤ a) (b1 : b ≤ 1) (ab : a < b)
      (g : potential Q a = potential Q b) (l : c-ε ≤ a) (r : b ≤ c+ε) : False := by
    obtain ⟨x,hx,hf⟩ := exists_hasDerivAt_eq_slope (potential Q) (greenD Q) ab
      ((greenCont test.int).1.mono (Icc_subset_Icc a0 b1))
      (fun x hx => (greenDerivs test.int cq (Ioo_subset_Ioo a0 b1 hx)).1)
    rw [g,sub_self,zero_div] at hf
    have t := k (show x ∈ unitH from ⟨a0.trans hx.1.le,hx.2.le.trans b1⟩)
      (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2])
    rw [hf,Real.dist_eq,zero_sub,abs_neg] at t
    exact t.false
  rw [Real.dist_eq,abs_lt] at ds
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact m z c hz.1 mem.2 lt (h.symm.trans (potentialEnd Q ec).symm) (by linarith [ds.1]) (by linarith)
  · exact m c z mem.1 hz.2 gt ((potentialEnd Q ec).trans h) (by linarith) (by linarith [ds.2])

theorem poleSegment (test : ConeTest Q R)
    (cr : ContinuousOn R unitH) (rc : ConcaveOn ℝ unitH R)
    (nn : ∀ z ∈ unitH, 0 ≤ R z) (cq : ContinuousOn Q (Ioo (0:ℝ) 1))
    (ec : c=0 ∨ c=1) (hc : greenD Q c ≠ 0) :
    ∃ a b t d : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ (c = a ∨ c = b) ∧
      ∀ z ∈ Icc a b, R z = t*z+d := by
  obtain ⟨ε,e,k⟩ := greenZeroNear test cq ec hc
  have i : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ (c = a ∨ c = b) ∧
      ∀ z ∈ Ioo a b, 0 < potential Q z := by
    rcases ec with rfl|rfl
    · refine ⟨0,min 1 ε,le_rfl,min_le_left _ _,lt_min one_pos e,.inl rfl,?_⟩
      intro z h
      obtain ⟨y,u⟩ := lt_min_iff.mp h.2
      exact k z ⟨h.1.le,y.le⟩ h.1.ne' (by rwa [Real.dist_eq,sub_zero,abs_of_pos h.1])
    · refine ⟨max 0 (1-ε),1,le_max_left _ _,le_rfl,max_lt one_pos (by linarith),.inr rfl,?_⟩
      intro z h
      obtain ⟨y,u⟩ := max_lt_iff.mp h.1
      exact k z ⟨y.le,h.2.le⟩ h.2.ne (by
        rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h.2)]; linarith)
  obtain ⟨a,b,a0,b1,ab,ab',q⟩ := i
  obtain ⟨t,d,j⟩ := straight test cr rc nn a0 b1 ab q
  exact ⟨a,b,t,d,a0,b1,ab,ab',affineClosed cr a0 b1 ab j⟩
#print axioms poleSegment
end Gravity

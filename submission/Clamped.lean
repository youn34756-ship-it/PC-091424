import PoleLine
open Set MeasureTheory Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {Q R : ℝ → ℝ} {w μ : ℝ}

theorem clamped (hw : 0 < w) (hw' : w < 1) (cr : ContinuousOn R unitH)
    (rc : ConcaveOn ℝ unitH R) (nn : ∀ z ∈ unitH, 0 ≤ R z)
    (rp : ∀ z ∈ Ioo (0:ℝ) 1, 0 < R z) (test : ConeTest Q R)
    (src : ∀ x ∈ Ioo (0:ℝ) 1, Q x = R x*(fieldAt w x (R x)-μ)) :
    GreenData Q (greenD Q) := by
  have cq := sourceCont cr src
  obtain ⟨cp,cd⟩ := greenCont test.int
  have r0 := nn 0 (left_mem_Icc.mpr zero_le_one)
  have r1 := nn 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨cp,cd,fun _ hx => (greenDerivs test.int cq hx).1,
    fun _ hx => (greenDerivs test.int cq hx).2,?_,?_⟩
  · rcases r0.eq_or_lt with h|h
    · by_contra bad
      obtain ⟨a,b,t,d,a0,b1,ab,i,g⟩ := poleSegment test cr rc nn cq (.inl rfl) bad
      have eq : a = 0 := by rcases i with i|i <;> linarith
      subst a
      have de : d = 0 := by linarith [g 0 (left_mem_Icc.mpr ab.le)]
      obtain ⟨z,hz,zb⟩ := exists_between ab
      have tz := g z ⟨hz.le,zb.le⟩
      have p := rp z ⟨hz,zb.trans_le b1⟩
      have st : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*z) hz.le
      apply noCone test.int cr src le_rfl b1 ab (.inl rfl) st hw
      · intro y hy
        rw [g _ (Ioo_subset_Icc_self hy),de,add_zero,sub_zero,abs_of_pos hy.1]
      · intro y hy
        have q := sub_pos.mpr (hy.2.trans_le b1)
        have v := sub_pos.mpr hw'
        rw [sub_zero,abs_of_pos hy.1]
        unfold fieldAt
        apply le_add_of_nonneg_right
        unfold pull
        positivity
    · exact faceLeft test cr rc h r1
  · rcases r1.eq_or_lt with h|h
    · by_contra bad
      obtain ⟨a,b,t,d,a0,b1,ab,i,g⟩ := poleSegment test cr rc nn cq (.inr rfl) bad
      have eq : b = 1 := by rcases i with i|i <;> linarith
      subst b
      have de : d = -t := by linarith [g 1 (right_mem_Icc.mpr ab.le)]
      obtain ⟨z,hz,zb⟩ := exists_between ab
      have tz := g z ⟨hz.le,zb.le⟩
      have p := rp z ⟨a0.trans_lt hz,zb⟩
      have st : 0 < -t := pos_of_mul_pos_left (by linarith : 0 < -t*(1-z)) (sub_nonneg.mpr zb.le)
      apply noCone test.int cr src a0 le_rfl ab (.inr rfl) st (sub_pos.mpr hw')
      · intro y hy
        rw [g _ (Ioo_subset_Icc_self hy),de,abs_of_neg (sub_neg.mpr hy.2)]
        ring
      · intro y hy
        have q := a0.trans_lt hy.1
        rw [abs_of_neg (sub_neg.mpr hy.2),neg_sub]
        unfold fieldAt
        apply le_add_of_nonneg_left
        unfold pull
        positivity
    · exact faceRight test cr rc r0 h

theorem stationaryStructure (hw : 0 < w) (hw' : w < 1) (hm : 0 < μ)
    (caps : ∀ F : ℝ → ℝ, Continuous F → (∀ x ∈ unitH, IsRadius w μ x (F x)) → OuterCaps F)
    (cr : ContinuousOn R unitH) (h : ConcaveOn ℝ unitH R)
    (nn : ∀ z ∈ unitH, 0 ≤ R z) (rp : ∀ z ∈ Ioo (0:ℝ) 1, 0 < R z)
    (test : ConeTest Q R)
    (src : ∀ x ∈ Ioo (0:ℝ) 1, Q x = R x*(fieldAt w x (R x)-μ)) :
    ∃ l r t a : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
      (∀ x ∈ Ioo l r, R x = t*x+a) ∧
      ∀ x ∈ Ioo (0:ℝ) l ∪ Ioo r 1, fieldAt w x (R x) = μ :=
  beltReduction hw hw' hm caps cr h nn rp test (clamped hw hw' cr h nn rp test src) src
#print axioms stationaryStructure
end Gravity

import TrimTest
open Set
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {R : ℝ → ℝ} {l r p c ε : ℝ}

theorem contTipped (h : ContinuousOn R unitH) (p : ℝ) :
    ContinuousOn (tipped R p) unitH :=
  h.sub (continuousOn_const.mul continuousOn_id)

structure FirstPeak (R : ℝ → ℝ) (p c : ℝ) : Prop where
  mem : c ∈ unitH
  top : IsMaxOn (tipped R p) unitH c
  left : ∀ x ∈ unitH, x < c → tipped R p x < tipped R p c

theorem peakNear (h : ConcaveOn ℝ unitH R) (cr : ContinuousOn R unitH)
    (m : FirstPeak R p c) (e : 0 < ε) :
    ∃ δ l : ℝ, 0 < δ ∧ l ∈ unitH ∧ l ≤ c ∧ c-l < ε ∧ IsMaxOn (tipped R (p+δ)) unitH l := by
  have ub : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ unitH, x ≤ c-ε →
      tipped R (p+δ) x < tipped R (p+δ) c := by
    by_cases z : 0 ≤ c-ε
    · have g : c-ε ∈ unitH := ⟨z,by linarith [m.mem.2]⟩
      have k := m.left (c-ε) g (by linarith)
      let δ := (tipped R p c - tipped R p (c-ε))/2
      have d : 0 < δ := by unfold δ; linarith
      refine ⟨δ,d,?_⟩
      intro x hx xc
      have a := toPeak (tipConcave h p) m.mem m.top hx xc (by linarith)
      have q := mul_le_mul_of_nonneg_left m.mem.2 d.le
      have f := mul_nonneg d.le hx.1
      have u : 2*δ = tipped R p c - tipped R p (c-ε) := by unfold δ; ring
      unfold tipped at a u ⊢
      linarith
    · exact ⟨1,one_pos,fun x hx xc => False.elim (z (hx.1.trans xc))⟩
  obtain ⟨δ,hd,g⟩ := ub
  obtain ⟨l,hl,ml⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (contTipped cr (p+δ))
  have q : tipped R (p+δ) c ≤ tipped R (p+δ) l := ml m.mem
  refine ⟨δ,l,hd,hl,?_,?_,ml⟩
  · have a : tipped R p l ≤ tipped R p c := m.top hl
    unfold tipped at a q
    exact le_of_mul_le_mul_left (by linarith : δ*l ≤ δ*c) hd
  · by_contra! a
    exact q.not_gt (g l hl (by linarith))

theorem affineOrPeak (h : ConcaveOn ℝ unitH R) (cr : ContinuousOn R unitH)
    (hl : 0 ≤ l) (hr : r ≤ 1) (lr : l < r) :
    (∃ t a : ℝ, ∀ z ∈ Ioo l r, R z = t*z+a) ∨
    ∃ p c : ℝ, c ∈ Ioo l r ∧ FirstPeak R p c := by
  let p := (R r-R l)/(r-l)
  let S := tipped R p
  have cs := contTipped cr p
  have hs := tipConcave h p
  have eq : S r = S l := by
    have j : p*(r-l) = R r-R l := div_mul_cancel₀ _ (sub_ne_zero.mpr lr.ne')
    unfold S tipped
    linarith
  have lz : l ∈ unitH := ⟨hl,lr.le.trans hr⟩
  have rz : r ∈ unitH := ⟨hl.trans lr.le,hr⟩
  by_cases k : ∀ x ∈ Ioo l r, S x = S l
  · left
    refine ⟨p,S l,fun z hz => ?_⟩
    have a : R z-p*z=S l := k z hz
    linarith
  right
  push Not at k
  obtain ⟨u,hu,ne⟩ := k
  have gt : S l < S u := by
    by_contra! z
    have f := z.lt_of_ne ne
    have a := hs.slope_anti_adjacent lz rz hu.1 hu.2
    have b := div_neg_of_neg_of_pos (sub_neg.mpr f) (sub_pos.mpr hu.1)
    have g := div_pos (sub_pos.mpr (show S u < S r by linarith)) (sub_pos.mpr hu.2)
    exact (b.trans g).not_ge a
  obtain ⟨y,hy,my⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cs
  have ks : IsCompact (unitH ∩ S ⁻¹' {S y}) :=
    isCompact_Icc.of_isClosed_subset (cs.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨c,hc⟩ := ks.exists_isLeast ⟨y,hy,rfl⟩
  have ce : S c = S y := hc.1.2
  have m : IsMaxOn S unitH c := fun z hz => (my hz).trans ce.ge
  have gu : S l < S c := gt.trans_le (m (show u ∈ unitH from
    ⟨hl.trans hu.1.le,hu.2.le.trans hr⟩))
  refine ⟨p,c,⟨?_,?_⟩,hc.1.1,m,?_⟩
  · by_contra! z
    exact gt.not_ge (fromPeak hs hc.1.1 m ⟨hl.trans hu.1.le,hu.2.le.trans hr⟩ z hu.1.le)
  · by_contra! z
    have q := toPeak hs hc.1.1 m ⟨hl.trans hu.1.le,hu.2.le.trans hr⟩ hu.2.le z
    exact gt.not_ge (q.trans eq.le)
  · intro x hx xc
    apply (m hx).lt_of_ne
    intro e
    exact xc.not_ge (hc.2 ⟨hx,e.trans ce⟩)
#print axioms affineOrPeak
#print axioms peakNear
end Gravity

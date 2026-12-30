import FrontGain
open Set Real
noncomputable section
namespace Gravity
set_option maxHeartbeats 1600000
variable {a t w μ c l d p n : ℝ} {E Z : ℝ → ℝ}

structure HalfBelt (a t w μ l d p n : ℝ) (Z : ℝ → ℝ) : Prop where
  ha : 0 < a
  hb : 0 < a+t
  hl : 0 < l
  ld : l < d
  dp : d < p
  hp : p < 1
  dn : d ≤ n
  hn : n < 1
  hw : 0 < w
  hw' : w < 1
  m : IsLocalMin (along w t a) n
  hμ : along w t a n < μ
  z : residual w μ t a l = 0
  pos : ∀ x ∈ Icc l d, 0 ≤ residual w μ t a x
  neg : ∀ x ∈ Icc d p, residual w μ t a x ≤ 0
  hZ : ∀ x ∈ Icc l p, HasDerivAt Z (residual w μ t a x) x
  nn : ∀ x ∈ Icc l p, 0 ≤ Z x
  zp : Z p = 0

theorem halfGain (h : HalfBelt a t w μ l d p n Z) (hc : 0 < t*c+a)
    (hE : ∀ x ∈ Icc l p, HasDerivAt E (beltLoss w μ t a x*(x-c)^2) x) :
    E l < E p := by
  have lp := h.ld.trans h.dp
  have front (u : ℝ) (lu : l < u) (ud : u ≤ d) (uc : u ≤ c) : E l < E u := by
    apply frontGain h.ha h.hb h.hl lu (ud.trans h.dn) h.hn h.hw h.hw' h.m h.hμ uc h.z
    · exact fun x hx => h.pos x ⟨hx.1,hx.2.trans ud⟩
    · exact fun x hx => hE x ⟨hx.1,(hx.2.trans ud).trans h.dp.le⟩
  have middle (u : ℝ) (du : d < u) (up : u ≤ p) (uc : u ≤ c) : E d < E u := by
    apply middleGain h.ha h.hb (h.hl.trans h.ld) (up.trans_lt h.hp) du h.hw h.hw' uc
      (w:=w) (μ:=μ)
    · exact fun x hx => h.neg x ⟨hx.1,hx.2.trans up⟩
    · exact fun x hx => hE x ⟨h.ld.le.trans hx.1,hx.2.trans up⟩
  have tail (u : ℝ) (lu : l ≤ u) (up : u < p) (cu : c ≤ u) : E u < E p := by
    have k : Icc u p ⊆ Icc l p := Icc_subset_Icc lu le_rfl
    exact tailGain h.ha h.hb (h.hl.trans_le lu) h.hp up h.hw h.hw' hc cu
      (fun x hx => h.hZ x (k hx)) (fun x hx => hE x (k hx))
      (fun x hx => h.nn x (k hx)) h.zp
  rcases le_or_gt c l with cl|lc
  · exact tail l le_rfl lp cl
  rcases le_or_gt c d with cd|dc
  · exact (front c lc cd le_rfl).trans (tail c lc.le (cd.trans_lt h.dp) le_rfl)
  have j := front d h.ld le_rfl dc.le
  rcases le_or_gt p c with pc|cp
  · exact j.trans (middle p h.dp le_rfl pc)
  · exact j.trans ((middle c dc cp.le le_rfl).trans (tail c lc.le cp le_rfl))

#print axioms halfGain
end Gravity

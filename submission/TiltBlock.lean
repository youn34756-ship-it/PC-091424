import TiltForbidden
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

structure MidBlock (Q : ℝ → ℝ) (u v d e : ℝ) : Prop where
  order : u < d ∧ d ≤ e ∧ e < v
  neg : ∀ z ∈ Icc d e, Q z ≤ 0
  dip : ∃ z ∈ Icc d e, Q z < 0
  left : ∀ z ∈ Ico u d, 0 < Q z
  right : ∀ z ∈ Ioc e v, 0 < Q z

theorem Paired.block (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (g : Paired w m U V s u) :
    ∃ d e, MidBlock (rawQ w m (s,u)) (U s) (V s) d e := by
  let Q := rawQ w m (s,u)
  let D := Icc (U s) (V s) ∩ Q ⁻¹' Iic 0
  have i : goodTilt (s,u) := ⟨g.1,g.2.1⟩
  have c : IsCompact D := isCompact_Icc.inter_right (isClosed_Iic.preimage (rawContinuous w m i))
  obtain ⟨x,hx,q⟩ := g.hasNeg h k
  have f : x ∈ D := ⟨hx,q.le⟩
  obtain ⟨d,hd,j⟩ := c.exists_isLeast ⟨x,f⟩
  obtain ⟨e,he,p⟩ := c.exists_isGreatest ⟨x,f⟩
  have neg : ∀ z ∈ Icc d e, Q z ≤ 0 := fun _ hz =>
    k.middle h g.1 g.2.1 hd.1.1 he.1.2 hd.2 he.2 hz
  have l (z : ℝ) (hz : z ∈ Ico (U s) d) : 0 < Q z :=
    lt_of_not_ge fun t => hz.2.not_ge (j ⟨⟨hz.1,hz.2.le.trans hd.1.2⟩,t⟩)
  have r (z : ℝ) (hz : z ∈ Ioc e (V s)) : 0 < Q z :=
    lt_of_not_ge fun t => hz.1.not_ge (p ⟨⟨he.1.1.trans hz.1.le,hz.2⟩,t⟩)
  obtain ⟨A,B⟩ := k.ends h g.1 g.2.1
  refine ⟨d,e,⟨hd.1.1.lt_of_ne ?_,j he,he.1.2.lt_of_ne ?_⟩,neg,
    ⟨x,⟨j f,p f⟩,q⟩,l,r⟩
  · intro y
    subst d
    have o := A hd.2
    apply g.forbidden h k (-e) 1 (Or.inr one_ne_zero)
    intro z hz
    unfold cutQ
    split
    next w =>
      rcases le_or_gt z e with t|t
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg z ⟨w.1,t⟩)
      exact mul_nonneg (by linarith) (r z ⟨t,w.2⟩).le
    next w =>
      rcases lt_or_ge z (U s) with t|t
      · rw [max_eq_right (o z ⟨hz.1.le,t.le⟩),mul_zero]
      have m := lt_of_not_ge (fun z' => w ⟨t,z'⟩)
      exact mul_nonneg (by linarith [he.1.2]) (le_max_right _ _)
  · intro y
    subst e
    have o := B he.2
    apply g.forbidden h k d (-1) (Or.inr (by norm_num))
    intro z hz
    unfold cutQ
    split
    next w =>
      rcases le_or_gt d z with t|t
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg z ⟨t,w.2⟩)
      exact mul_nonneg (by linarith) (l z ⟨w.1,t⟩).le
    next w =>
      rcases lt_or_ge (V s) z with t|t
      · rw [max_eq_right (o z ⟨t.le,hz.2.le⟩),mul_zero]
      have m := lt_of_not_ge (fun z' => w ⟨z',t⟩)
      exact mul_nonneg (by linarith [hd.1.1]) (le_max_right _ _)
#print axioms Paired.block
end Gravity

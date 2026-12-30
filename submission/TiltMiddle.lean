import TiltPeak
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

theorem ratioSign (h : TwoCaps w m F a b) (hs : -1 < s) (hu : 0 < u) (hx : x ∈ unitH) :
    (0 < rawQ w m (s,u) x ↔ u < capRatio F s x) ∧
    (rawQ w m (s,u) x < 0 ↔ capRatio F s x < u) := by
  have g := tiltHeight (p:=(s,u)) ⟨hs,hu⟩ hx
  have j := (h.level x hx).2.2 _ g
  rw [rawEq,mul_pos_iff_of_pos_left g,show ∀ t : ℝ, tilted (s,u) x*t < 0 ↔ t < 0 from fun t => ⟨fun h => neg_of_mul_neg_right h g.le,fun h => mul_neg_of_pos_of_neg g h⟩,sub_pos,sub_neg,←j.1,←j.2]
  rw [capRatio,lt_div_iff₀ (risePos hs hx),div_lt_iff₀ (risePos hs hx)]
  rw [show tilted (s,u) x = u * riseFactor s x by unfold tilted riseFactor;dsimp;ring]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Summits.middle (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (hs : -1 < s) (hu : 0 < u) (i : U s ≤ x) (j : y ≤ V s)
    (p : rawQ w m (s,u) x ≤ 0) (q : rawQ w m (s,u) y ≤ 0) (e : z ∈ Icc x y) :
    rawQ w m (s,u) z ≤ 0 := by
  by_contra! bad
  have l := (k.left s hs).2.domain.1.trans i
  have r := j.trans (k.right s hs).2.domain.2
  have xy := e.1.trans e.2
  have g : Icc x y ⊆ unitH := Icc_subset_Icc l r
  have c : ContinuousOn (capRatio F s) (Icc x y) :=
    h.cont.continuousOn.div (show ContinuousOn (riseFactor s) (Icc x y) by
      unfold riseFactor;fun_prop) (fun z hz => (risePos hs (g hz)).ne')
  obtain ⟨t,ht,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr xy) c
  have w' := ((ratioSign h hs hu (g e)).1.mp bad).trans_le (mx e)
  have d := (ratioSign h hs hu (g ht)).1.mpr w'
  have lt : x < t := ht.1.lt_of_ne (fun eq => p.not_gt (eq.symm ▸ d))
  have rt : t < y := ht.2.lt_of_ne (fun eq => q.not_gt (eq ▸ d))
  have ma : IsLocalMax (capRatio F s) t :=
    Filter.eventually_of_mem (Icc_mem_nhds lt rt) (fun z hz => mx hz)
  rcases k.peak h hs ⟨l.trans_lt lt,rt.trans_le r⟩ (hu.trans w') ma with f|f
  · exact (i.trans_lt lt).ne' f
  exact (rt.trans_le j).ne f

theorem rawContinuous (w m : ℝ) (hp : goodTilt p) : Continuous (rawQ w m p) :=
  (beltContinuous hp.2 (by nlinarith [mul_lt_mul_of_pos_left hp.1 hp.2]) w m).2

theorem Summits.order (h : TwoCaps w m F a b) (k : Summits F U V a b) (hs : -1 < s) :
    0 ≤ U s ∧ U s < V s ∧ V s ≤ 1 := by
  have i := (k.left s hs).2.domain
  have j := (k.right s hs).2.domain
  exact ⟨i.1,(i.2.trans_lt h.edges.2.1).trans_le j.1,j.2⟩

theorem Summits.ends (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (hs : -1 < s) (hu : 0 < u) :
    (rawQ w m (s,u) (U s) ≤ 0 → ∀ x ∈ Icc 0 (U s), rawQ w m (s,u) x ≤ 0) ∧
    (rawQ w m (s,u) (V s) ≤ 0 → ∀ x ∈ Icc (V s) 1, rawQ w m (s,u) x ≤ 0) := by
  obtain ⟨i,j,r⟩ := k.order h hs
  constructor
  · intro p x hx
    by_contra! bad
    have y : x ∈ unitH := ⟨hx.1,hx.2.trans (j.le.trans r)⟩
    have f := (k.left s hs).2
    exact p.not_gt ((ratioSign h hs hu ⟨i,j.le.trans r⟩).1.mpr
      (((ratioSign h hs hu y).1.mp bad).trans_le (f.max ⟨hx.1,hx.2.trans f.domain.2⟩)))
  · intro p x hx
    by_contra! bad
    have y : x ∈ unitH := ⟨(i.trans j.le).trans hx.1,hx.2⟩
    have f := (k.right s hs).2
    exact p.not_gt ((ratioSign h hs hu ⟨i.trans j.le,r⟩).1.mpr
      (((ratioSign h hs hu y).1.mp bad).trans_le (f.max ⟨f.domain.1.trans hx.1,hx.2⟩)))
#print axioms Summits.middle
end Gravity

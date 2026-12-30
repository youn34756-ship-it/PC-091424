import TiltPulse
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

variable {e n : ℝ}

theorem pulseMin (g : Pulse (rawQ w m p) l d e r) (h : goodTilt p) (hl : 0 < l) (hr : r < 1) :
    ∃ n ∈ Ioo d e, IsLocalMin (along w (p.2*p.1) p.2) n ∧ along w (p.2*p.1) p.2 n < m := by
  have a := g.ld
  have b := g.er
  have t := g.de
  have z : Icc d e ⊆ unitH := Icc_subset_Icc (hl.trans a).le (b.trans hr).le
  have c : ContinuousOn (along w (p.2*p.1) p.2) (Icc d e) := by
    intro x hx
    exact (alongD (tiltHeight h (z hx)) w).continuousAt.continuousWithinAt
  obtain ⟨n,i,k⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr t) c
  obtain ⟨y,j,u⟩ := g.dip
  have r' (x : ℝ) (hx : x ∈ Icc d e) (f : rawQ w m p x < 0) :
      along w (p.2*p.1) p.2 x < m := by
    apply sub_neg.mp
    exact neg_of_mul_neg_right f (tiltHeight h (z hx)).le
  have f := (k j).trans_lt (r' y j u)
  have o : rawQ w m p n < 0 := mul_neg_of_pos_of_neg (tiltHeight h (z i)) (sub_neg.mpr f)
  obtain ⟨q,v⟩ := g.close (rawContinuous w m h)
  have dn := i.1.lt_of_ne (fun y => o.not_ge (q n ⟨a.le.trans i.1,y.ge⟩))
  have ne := i.2.lt_of_ne (fun y => o.not_ge (v n ⟨y.ge,i.2.trans b.le⟩))
  exact ⟨n,⟨dn,ne⟩,Filter.eventually_of_mem (Icc_mem_nhds dn ne) (fun _ ht => k ht),f⟩

theorem flipAlong (w t a x : ℝ) : along (1-w) (-t) (a+t) x = along w t a (1-x) := by
  unfold along fieldAt
  rw [show -t*x+(a+t)=t*(1-x)+a by ring,sub_sub_cancel,sub_sub_cancel,add_comm]

theorem flipResid (w m t a x : ℝ) :
    residual (1-w) m (-t) (a+t) x = residual w m t a (1-x) := by
  unfold residual
  rw [flipAlong,show -t*x+(a+t)=t*(1-x)+a by ring]

theorem flipMinimum (h : IsLocalMin (along w t a) n) :
    IsLocalMin (along (1-w) (-t) (a+t)) (1-n) := by
  have j : Tendsto (fun z => 1-z) (𝓝 (1-n)) (𝓝 n) := by
    simpa using ((show Continuous (fun z : ℝ => 1-z) by fun_prop).tendsto (1-n))
  have e : ∀ᶠ z in 𝓝 n, along w t a n ≤ along w t a z := h
  change ∀ᶠ z in 𝓝 (1-n), along (1-w) (-t) (a+t) (1-n) ≤ along (1-w) (-t) (a+t) z
  filter_upwards [j.eventually e] with z f
  rwa [flipAlong,flipAlong,sub_sub_cancel]

theorem flipPrimitive {Z : ℝ → ℝ} (h : ∀ z, HasDerivAt Z (residual w m t a z) z) (x : ℝ) :
    HasDerivAt (fun z => -Z (1-z)) (residual (1-w) m (-t) (a+t) x) x := by
  apply ((h (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)).neg.congr_deriv
  rw [flipResid]
  ring
#print axioms pulseMin
end Gravity

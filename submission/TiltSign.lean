import AllProfiles
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

def Downward (J : ℝ → ℝ) (s : ℝ) :=
  ∀ᶠ t in 𝓝 s, (t < s → 0 < J t) ∧ (s < t → J t < 0)

theorem noSecondZero {J : ℝ → ℝ} (cj : ContinuousOn J (Ioi (-1)))
    (h : ∀ t : ℝ, -1 < t → J t = 0 → Downward J t) (p : -1 < s) (lt : s < t)
    (e : J s = 0) (f : J t = 0) : False := by
  obtain ⟨z,i,g⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT lt)).and
    ((h s p e).filter_mono nhdsWithin_le_nhds)).exists
  have b := g.2 i.1
  have d : Icc z t ⊆ Ioi (-1) := fun _ hu => (p.trans i.1).trans_le hu.1
  have k : IsCompact (Icc z t ∩ J ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset ((cj.mono d).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨r,⟨hr,q⟩,a⟩ := k.exists_isLeast ⟨t,⟨i.2.le,le_rfl⟩,f⟩
  change J r = 0 at q
  have l := hr.1.lt_of_ne (fun u => b.ne (u.symm ▸ q))
  obtain ⟨x,hx,n⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT l)).and
    ((h r (d hr) q).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y,hy,m⟩ := intermediate_value_Icc hx.1.le
    (cj.mono (Subset.trans (Icc_subset_Icc le_rfl (hx.2.le.trans hr.2)) d))
      (show (0:ℝ) ∈ Icc (J z) (J x) from ⟨b.le,(n.1 hx.2).le⟩)
  exact (hy.2.trans_lt hx.2).not_ge (a ⟨⟨hy.1,hy.2.trans (hx.2.le.trans hr.2)⟩,m⟩)

theorem onlyZero {J : ℝ → ℝ} (cj : ContinuousOn J (Ioi (-1)))
    (h : ∀ t : ℝ, -1 < t → J t = 0 → Downward J t) (p : -1 < s) (q : -1 < t)
    (e : J s = 0) (f : J t = 0) : s = t := by
  rcases lt_trichotomy s t with l|l|l
  · exact (noSecondZero cj h p l e f).elim
  · exact l
  exact (noSecondZero cj h q l f e).elim

theorem tiltPositive (ha : 0 < a) (h : 0 < a*c-b^2) (s : ℝ) :
    0 < a+(s+s)*b+s*s*c := by
  have j : 0 < a*(a+(s+s)*b+s*s*c) := by
    rw [show a*(a+(s+s)*b+s*s*c) = (a+b*s)^2+s^2*(a*c-b^2) by ring]
    by_cases e : s = 0
    · simp [e]; positivity
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero e) h)
  exact pos_of_mul_pos_right j ha.le

/-- A finite difference argument. The matrix is the negative of the secant
of the two moments. Its determinant controls the angular crossing. -/
theorem tiltSign {I J : ℝ} (hv : 0 < v) (h : 0 < a*c-b^2)
    (g : 0 < a+(s+t)*b+s*t*c) (bal : I+t*J = 0)
    (i : I = -a*(v-u)-b*(v*t-u*s))
    (j : J = -b*(v-u)-c*(v*t-u*s)) :
    (t < s → 0 < J) ∧ (s < t → J < 0) := by
  have k : (a+(s+t)*b+s*t*c)*J = (a*c-b^2)*v*(s-t) := by
    linear_combination (b+s*c)*bal - (b+s*c)*i + (a+s*b)*j
  constructor
  · intro l
    exact pos_of_mul_pos_right (k.symm ▸ mul_pos (mul_pos h hv) (sub_pos.mpr l) :
      0 < (a+(s+t)*b+s*t*c)*J) g.le
  · intro l
    exact neg_of_mul_neg_right (k.symm ▸ mul_neg_of_pos_of_neg (mul_pos h hv) (sub_neg.mpr l) :
      (a+(s+t)*b+s*t*c)*J < 0) g.le
#print axioms onlyZero
#print axioms tiltSign
end Gravity

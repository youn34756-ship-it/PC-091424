import StationGap
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}
variable {R Q P D : ℝ → ℝ}

theorem supportLine (g : Admissible R) (i : 0 ≤ l) (j : r ≤ 1) (e : l < r)
    (line : ∀ z ∈ Icc l r, R z = t*z+c) :
    ∀ x ∈ unitH, R x ≤ t*x+c := by
  intro x hx
  have f := line l (left_mem_Icc.mpr e.le)
  have k := line r (right_mem_Icc.mpr e.le)
  rcases lt_or_ge x l with q|q
  · have a := g.conc.slope_anti_adjacent hx ⟨i.trans e.le,j⟩ q e
    rw [k,f,show (t*r+c-(t*l+c))/(r-l) = t by field_simp;ring] at a
    linarith [(le_div_iff₀ (sub_pos.mpr q)).mp a]
  rcases lt_or_ge r x with b|b
  · have a := g.conc.slope_anti_adjacent ⟨i,e.le.trans j⟩ hx e b
    rw [k,f,show (t*r+c-(t*l+c))/(r-l) = t by field_simp;ring] at a
    linarith [(div_le_iff₀ (sub_pos.mpr b)).mp a]
  exact (line x ⟨q,b⟩).le

theorem intercepts (h : TwoCaps w m F a b) (g : Stationary w m R)
    (i : 0 ≤ l) (j : r ≤ 1) (e : l < r) (line : ∀ z ∈ Icc l r, R z = t*z+c) :
    0 < c ∧ 0 < c+t := by
  have s := supportLine g.adm i j e line
  obtain ⟨z,lz,zr⟩ := exists_between e
  have z0 := i.trans_lt lz
  have z1 := zr.trans_le j
  have zz : z ∈ unitH := ⟨z0.le,z1.le⟩
  have v := positiveRadius g.adm g.pos z ⟨z0,z1⟩
  have y := line z ⟨lz.le,zr.le⟩
  have A : (0:ℝ) ∈ unitH := left_mem_Icc.mpr zero_le_one
  have B : (1:ℝ) ∈ unitH := right_mem_Icc.mpr zero_le_one
  constructor
  · by_contra! bad
    have d : c = 0 := by linarith [s 0 A,g.adm.nn 0 A]
    subst c
    have st : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*z) z0.le
    apply noCone g.variational.int g.adm.cont (w:=w) (μ:=m) (fun _ _ => rfl)
      le_rfl z1.le z0 (.inl rfl) st h.hw
    · intro x hx
      have a : x ∈ unitH := ⟨hx.1.le,hx.2.le.trans z1.le⟩
      have k := (ratios g.adm a zz hx.2.le).1
      rw [y] at k
      rw [sub_zero,abs_of_pos hx.1]
      apply le_antisymm (by simpa using s x a)
      apply le_of_mul_le_mul_left _ z0
      linarith
    · intro x hx
      rw [sub_zero,abs_of_pos hx.1]
      have q := sub_pos.mpr (hx.2.trans z1)
      have v := sub_pos.mpr h.hw'
      unfold fieldAt pull
      exact le_add_of_nonneg_right (by positivity)
  · by_contra! bad
    have d : c = -t := by linarith [s 1 B,g.adm.nn 1 B]
    subst c
    have st : 0 < -t := pos_of_mul_pos_left (by linarith : 0 < -t*(1-z)) (sub_nonneg.mpr z1.le)
    apply noCone g.variational.int g.adm.cont (w:=w) (μ:=m) (fun _ _ => rfl)
      z0.le le_rfl z1 (.inr rfl) st (sub_pos.mpr h.hw')
    · intro x hx
      have a : x ∈ unitH := ⟨z0.le.trans hx.1.le,hx.2.le⟩
      have k := (ratios g.adm zz a hx.1.le).2
      rw [y] at k
      rw [abs_of_neg (sub_neg.mpr hx.2)]
      apply le_antisymm (by linarith [s x a])
      apply le_of_mul_le_mul_left _ (sub_pos.mpr z1)
      linarith
    · intro x hx
      rw [abs_of_neg (sub_neg.mpr hx.2),neg_sub]
      have u := z0.trans hx.1
      have v := h.hw
      unfold fieldAt pull
      exact le_add_of_nonneg_left (by positivity)

theorem tiltedLine (h : TwoCaps w m F a b) (g : Stationary w m R)
    (f : Gap P D R l r) :
    ∃ s u, goodTilt (s,u) ∧ (∀ x ∈ unitH, R x ≤ tilted (s,u) x) ∧
      ∀ z ∈ Icc l r, R z = tilted (s,u) z := by
  obtain ⟨t,c,k⟩ := f.line
  have j := affineClosed g.adm.cont f.l0 f.r1 f.lt k
  obtain ⟨p,q⟩ := intercepts h g f.l0 f.r1 f.lt j
  have e : c*(t/c)=t := by field_simp
  refine ⟨t/c,c,⟨(lt_div_iff₀ p).mpr (by linarith),p⟩,?_,?_⟩
  · simpa only [tilted,e] using supportLine g.adm f.l0 f.r1 f.lt j
  simpa only [tilted,e] using j
#print axioms tiltedLine
end Gravity

import TiltMiddle
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}
variable {F : ℝ → ℝ} {l r z : ℝ}

theorem Paired.forbidden (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (g : Paired w m U V s u) (c d : ℝ) (ne : c ≠ 0 ∨ d ≠ 0)
    (sg : ∀ x ∈ inside, 0 ≤ (c+d*x)*cutQ w m (U s) (V s) (s,u) x) : False := by
  let Q := cutQ w m (U s) (V s) (s,u)
  let Y := fun x => c*(x^0*Q x)+d*(x^1*Q x)
  have p : goodTilt (s,u) := ⟨g.1,g.2.1⟩
  have i := (cutIntegrable p w m (U s) (V s) 0).const_mul c
  have j := (cutIntegrable p w m (U s) (V s) 1).const_mul d
  have e (x : ℝ) : Y x = (c+d*x)*Q x := by unfold Y;ring
  have n : 0 ≤ᵐ[dx] Y := openAE.mono fun x hx => (sg x hx).trans_eq (e x).symm
  have z : (∫ x, Y x ∂dx) = 0 := by
    unfold Y Q
    rw [integral_add i j,integral_const_mul,integral_const_mul]
    change c*tiltMom w m U V 0 s u+d*tiltMom w m U V 1 s u = 0
    rw [g.2.2.1,g.2.2.2];ring
  have eq := (integral_eq_zero_iff_of_nonneg_ae n (i.add j)).mp z
  obtain ⟨l,t,r⟩ := k.order h g.1
  have sub : Ioo (U s) (V s) ⊆ inside := Ioo_subset_Ioo l r
  have f : rawQ w m (s,u) =ᵐ[volume.restrict (Ioo (U s) (V s))] fun _ => 0 := by
    have y : Q =ᵐ[dx] fun _ => 0 := by
      filter_upwards [eq,skipPoint (-c/d)] with x hx px
      change Y x = 0 at hx
      rw [e] at hx
      apply (mul_eq_zero.mp hx).resolve_left
      intro v
      by_cases q : d = 0
      · rw [q,zero_mul,add_zero] at v
        exact (ne.resolve_right (not_not.mpr q)) v
      exact px ((eq_div_iff q).mpr (by linarith))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub y,ae_restrict_mem
      (μ:=volume) (measurableSet_Ioo (a:=U s) (b:=V s))] with x hx hz
    simpa [Q,cutQ,hz.1.le,hz.2.le] using hx
  have v := Measure.eqOn_Ioo_of_ae_eq volume f (rawContinuous w m p).continuousOn continuousOn_const
  obtain ⟨x,hx,q⟩ := noZeroLine h p sub t
  exact q (v hx)

theorem Paired.hasNeg (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (g : Paired w m U V s u) :
    ∃ x ∈ Icc (U s) (V s), rawQ w m (s,u) x < 0 := by
  by_contra! bad
  apply g.forbidden h k 1 0 (Or.inl one_ne_zero)
  intro x hx
  simp only [zero_mul,add_zero,one_mul,cutQ]
  split
  next i => exact bad _ i
  exact le_max_right _ _
#print axioms Paired.hasNeg
end Gravity

import GapSides
import Family
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}

structure Sheet (w : ℝ) (R : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < w
  small : w < 1
  cont : Continuous (Function.uncurry R)
  level : ∀ m, 1 ≤ m → ∀ x ∈ unitH, IsRadius w m x (R m x)

def BadAt (w : ℝ) (R : ℝ → ℝ → ℝ) (m x : ℝ) := x ∈ inside ∧ ¬ Good w x (R m x)

theorem Sheet.slice (s : Sheet w R) (m : ℝ) : Continuous (R m) :=
  s.cont.comp (continuous_const.prodMk continuous_id)

theorem Sheet.badLimit (s : Sheet w R)
    {M X : ℕ → ℝ} (cm : Tendsto M atTop (𝓝 m)) (cx : Tendsto X atTop (𝓝 x))
    (h : ∀ n, 1 ≤ M n) (e : ∀ n, BadAt w R (M n) (X n)) : BadAt w R m x := by
  have a (n : ℕ) : w/√(X n)+(1-w)/√(1-X n) ≤ M n :=
    le_of_not_gt fun ne => (e n).2 (goodTest s.pos s.small (e n).1
      (s.level _ (h n) _ (Ioo_subset_Icc_self (e n).1)) ne)
  have p := s.pos
  have q := sub_pos.mpr s.small
  have u : w ≤ m*√x := by
    apply ge_of_tendsto (cm.mul cx.sqrt)
    apply Eventually.of_forall
    intro n
    have i := (e n).1.1
    have j := sub_pos.mpr (e n).1.2
    exact (div_le_iff₀ (by positivity)).mp ((le_add_of_nonneg_right (by positivity)).trans (a n))
  have v : 1-w ≤ m*√(1-x) := by
    apply ge_of_tendsto (cm.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub cx).sqrt)
    apply Eventually.of_forall
    intro n
    have i := (e n).1.1
    have j := sub_pos.mpr (e n).1.2
    exact (div_le_iff₀ (by positivity)).mp ((le_add_of_nonneg_left (by positivity)).trans (a n))
  have b : x ∈ inside := by
    constructor
    · by_contra! g
      rw [Real.sqrt_eq_zero_of_nonpos g,mul_zero] at u
      exact p.not_ge u
    · by_contra! g
      rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr g),mul_zero] at v
      exact q.not_ge v
  refine ⟨b,fun j => ?_⟩
  have g := goodOpen p s.small (continuous_snd.continuousAt (x:=(m,x))) s.cont.continuousAt b j
  obtain ⟨n,i⟩ := ((cm.prodMk_nhds cx).eventually g).exists
  exact (e n).2 i

theorem Sheet.mildPast (s : Sheet w R) (hx : x ∈ inside)
    (g : ∀ᶠ t in 𝓝[<] m, Good w x (R t x)) : Mild w x (R m x) := by
  have c : Continuous (fun t => R t x) := s.cont.comp (continuous_id.prodMk continuous_const)
  exact mildClosed s.pos s.small hx tendsto_const_nhds
    (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (g.mono fun _ h => h.mild)

theorem Sheet.eventOfPast (s : Sheet w R) (hm : 1 < m) (e : BadAt w R m x)
    (g : ∀ᶠ y in 𝓝 x, ∀ᶠ t in 𝓝[<] m, Good w y (R t y)) :
    Exceptional w x (R m x) := by
  apply flatLocal s.pos s.small (s.slice m) (s.level _ hm.le) e.1 _ e.2
  filter_upwards [g,Ioo_mem_nhds e.1.1 e.1.2] with y h k
  exact s.mildPast k h
#print axioms Sheet.badLimit
#print axioms Sheet.eventOfPast
end Gravity

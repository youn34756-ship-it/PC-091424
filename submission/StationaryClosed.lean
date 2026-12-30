import LimitTests
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2400000
variable {R S : ℝ → ℝ} {w μ M : ℝ} {f : ℕ → ℝ → ℝ} {m : ℕ → ℝ}

theorem testsToCone (a : Admissible R) (h : radialTotal w R = μ*size R)
    (j : ∀ S, Admissible S → Integrable (testedField w R S) dx ∧
      (∫ x, testedField w R S x ∂dx) ≤ μ*pairing R S) :
    ConeTest (fun x => R x*(fieldAt w x (R x)-μ)) R := by
  let Q := fun x => R x*(fieldAt w x (R x)-μ)
  have eq (S : ℝ → ℝ) : (fun x => Q x*S x) =
      fun x => testedField w R S x-μ*(R x*S x) := by
    funext x; unfold Q testedField;ring
  have k (S : ℝ → ℝ) (b : Admissible S) :
      dualVal Q S = (∫ x, testedField w R S x ∂dx)-μ*pairing R S := by
    unfold dualVal pairing
    rw [←dxUnit,eq,integral_sub (j S b).1 ((pairInt a.cont b.cont).const_mul μ),integral_const_mul]
  constructor
  · have q : Integrable (fun x => Q x*(fun _ : ℝ => (1:ℝ)) x) dx := by
      rw [eq]
      exact (j _ oneAd).1.sub ((pairInt a.cont oneAd.cont).const_mul μ)
    simpa only [mul_one,dxUnit,IntegrableOn,Q] using q
  · change dualVal Q R = 0
    rw [k R a,sub_eq_zero]
    simpa only [radialTotal,radialLoad,pow_two,testedField,pairing,sizeDx] using h
  · intro S c p n
    have b : Admissible S := ⟨c,p,n⟩
    change dualVal Q S ≤ 0
    rw [k S b]
    exact sub_nonpos.mpr (j S b).2

theorem stationaryCompact (hw : 0 < w) (hw' : w < 1)
    (s : ∀ n, Stationary w (m n) (f n)) (ml : Tendsto m atTop (𝓝 μ))
    (p : 0 < M) (bd : ∀ n, M ≤ m n) :
    ∃ (φ : ℕ → ℕ) (R : ℝ → ℝ), StrictMono φ ∧ Stationary w μ R ∧
      ∀ x ∈ inside, Tendsto (fun n => f (φ n) x) atTop (𝓝 (R x)) := by
  have b (n : ℕ) : size (f n) ≤ 1/M := by
    rw [le_div_iff₀ p,mul_comm]
    exact (mul_le_mul_of_nonneg_right (bd n) (s n).pos.le).trans ((s n).sizeBound hw hw')
  have q := one_div_pos.mpr p
  obtain ⟨φ,G,k,a,t⟩ := radiusCompact (fun n => (s n).adm) q b
  have u (n : ℕ) : Stationary w ((m ∘ φ) n) ((f ∘ φ) n) := s _
  have l := ml.comp k.tendsto_atTop
  refine ⟨φ,G,k,⟨a,noCollapse hw hw' (fun n => p.trans_le (bd (φ n))) u l a t,
    testsToCone a (limitRadial hw hw' u l q (fun _ => b _) t) ?_⟩,t⟩
  exact fun S h => limitTest hw hw' u l q (fun _ => b _) a t h

#print axioms stationaryCompact
end Gravity

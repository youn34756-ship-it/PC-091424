import RadiusExistence
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2100000
variable {w μ : ℝ} {R S : ℝ → ℝ}

def score (w μ : ℝ) (R : ℝ → ℝ) := 2*attraction w R - μ*size R

def PenBest (w μ : ℝ) (R : ℝ → ℝ) := ∀ S : ℝ → ℝ, Admissible S →
  score w μ S ≤ score w μ R

theorem zeroAd : Admissible (fun _ => 0) :=
  ⟨continuousOn_const,concaveOn_const _ (convex_Icc 0 1),fun _ _ => le_rfl⟩

theorem scoreUpper (hw : 0 < w) (hw' : w < 1) (p : 0 < μ) (h : Admissible R) :
    score w μ R ≤ 2 := by
  unfold score
  linarith [attractionBound hw hw' R,mul_nonneg p.le h.sizeNN]

theorem penExists (hw : 0 < w) (hw' : w < 1) (p : 0 < μ) :
    ∃ R : ℝ → ℝ, Admissible R ∧ PenBest w μ R := by
  let S := {u : ℝ | ∃ R : ℝ → ℝ, Admissible R ∧ score w μ R = u}
  have ne : S.Nonempty := ⟨_,_,zeroAd,rfl⟩
  have bd : BddAbove S := by
    refine ⟨2,?_⟩
    rintro _ ⟨R,h,rfl⟩
    exact scoreUpper hw hw' p h
  obtain ⟨u,m,tu,i⟩ := exists_seq_tendsto_sSup ne bd
  change ∀ n, ∃ R : ℝ → ℝ, Admissible R ∧ score w μ R = u n at i
  choose f ad j using i
  have g : 0 < (3-u 0)/μ := div_pos (by linarith [scoreUpper hw hw' p (ad 0), j 0]) p
  have vb (n : ℕ) : size (f n) ≤ (3-u 0)/μ := by
    rw [le_div_iff₀ p]
    have l := (m (Nat.zero_le n)).trans_eq (j n).symm
    unfold score at l
    linarith [attractionBound hw hw' (f n)]
  obtain ⟨φ,R,b,a,t⟩ := radiusCompact ad g vb
  have e := sizeLimit (f:=fun n => f (φ n)) (fun n => ad _) g (fun n => vb _) t
  have s := attractionLimit hw hw' (f:=fun n => f (φ n)) (fun n => ad _) t
  have y : Tendsto (fun n => score w μ (f (φ n))) atTop (𝓝 (score w μ R)) :=
    (s.const_mul 2).sub (e.const_mul μ)
  simp only [j] at y
  have q : score w μ R = sSup S := tendsto_nhds_unique y (tu.comp b.tendsto_atTop)
  refine ⟨R,a,?_⟩
  intro B hb
  rw [q]
  exact le_csSup bd ⟨B,hb,rfl⟩

theorem PenBest.best (b : PenBest w μ R) : BestRadius w R := by
  intro S h v
  have k := b S h
  unfold score at k
  rw [v] at k
  linarith
#print axioms penExists
end Gravity

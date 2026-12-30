import LowLevel
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2200000
variable {R S : ℝ → ℝ} {w μ θ : ℝ}

def BackwardBranch (w θ : ℝ) : Prop :=
  ∀ μ : ℝ, θ < μ → ∀ R : ℝ → ℝ, Stationary w μ R → ∀ x ∈ unitH, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m in 𝓝[<] μ, ∃ S : ℝ → ℝ, Stationary w m S ∧ dist (S x) (R x) < ε

def LocalIsolation (w θ : ℝ) : Prop :=
  ∀ μ : ℝ, θ ≤ μ → ∀ R : ℝ → ℝ, Stationary w μ R →
    ∀ (m : ℕ → ℝ) (f g : ℕ → ℝ → ℝ), (∀ n, θ < m n) → Tendsto m atTop (𝓝 μ) →
    (∀ n, Stationary w (m n) (f n)) → (∀ n, Stationary w (m n) (g n)) →
    (∀ x ∈ inside, Tendsto (fun n => f n x) atTop (𝓝 (R x))) →
    (∀ x ∈ inside, Tendsto (fun n => g n x) atTop (𝓝 (R x))) →
    ∃ n, EqOn (f n) (g n) unitH

def splitSet (w θ : ℝ) := {m : ℝ | θ < m ∧
    ∃ R S : ℝ → ℝ, Stationary w m R ∧ Stationary w m S ∧ ¬ EqOn R S unitH}

theorem firstCannotSplit (b : BackwardBranch w θ) (e : μ = sInf (splitSet w θ)) (p : θ < μ)
    (r : Stationary w μ R) (s : Stationary w μ S) : EqOn R S unitH := by
  have bd : BddBelow (splitSet w θ) := ⟨θ,fun _ h => h.1.le⟩
  intro x hx
  by_contra neq
  have d : 0 < dist (R x) (S x)/2 := half_pos (dist_pos.mpr neq)
  obtain ⟨m,⟨A,a,ha⟩,⟨B,k,hk⟩,pm,h⟩ := ((b μ p R r x hx _ d).and
    ((b μ p S s x hx _ d).and
      ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT p) : ∀ᶠ z in 𝓝[<] μ, z ∈ Ioo θ μ)))).exists
  have q : ¬ EqOn A B unitH := by
    intro eq
    rw [eq hx,dist_comm] at ha
    linarith [dist_triangle (R x) (B x) (S x)]
  have u := csInf_le bd (show m ∈ splitSet w θ from ⟨pm,A,B,a,k,q⟩)
  exact h.not_ge (e.le.trans u)

theorem branchUnique (hw : 0 < w) (hw' : w < 1) (ht : 0 < θ) (low : LowConcavity w θ)
    (back : BackwardBranch w θ) (iso : LocalIsolation w θ) : LevelUnique w := by
  intro μ p R S r s
  by_contra bad
  have gt : θ < μ := lt_of_not_ge (fun j => bad (lowUnique hw hw' low p j r s))
  have ne : (splitSet w θ).Nonempty := ⟨μ,gt,R,S,r,s,bad⟩
  have bd : θ ∈ lowerBounds (splitSet w θ) := fun _ h => h.1.le
  let u := sInf (splitSet w θ)
  have hu : θ ≤ u := le_csInf ne bd
  obtain ⟨m,_,ml,t⟩ := exists_seq_tendsto_sInf ne ⟨θ,bd⟩
  have pm (n : ℕ) : θ < m n := (t n).1
  choose f g a b q using fun n => (t n).2
  obtain ⟨φ,F,i,k,y⟩ := stationaryCompact hw hw' a ml ht (fun n => (pm n).le)
  obtain ⟨ψ,G,j,v,z⟩ := stationaryCompact hw hw' (f:=g ∘ φ) (fun n => b (φ n))
    (ml.comp i.tendsto_atTop) ht (fun n => (pm _).le)
  have eq : EqOn F G unitH := by
    rcases hu.eq_or_lt with h|h
    · exact lowUnique hw hw' low (ht.trans_le hu) h.ge k v
    · exact firstCannotSplit back rfl h k v
  have cg (x : ℝ) (hx : x ∈ inside) :
      Tendsto (fun n => g (φ (ψ n)) x) atTop (𝓝 (F x)) := by
    rw [eq (Ioo_subset_Icc_self hx)]
    exact z x hx
  obtain ⟨n,hn⟩ := iso u hu F k ((m ∘ φ) ∘ ψ) ((f ∘ φ) ∘ ψ) ((g ∘ φ) ∘ ψ)
    (fun n => pm _) ((ml.comp i.tendsto_atTop).comp j.tendsto_atTop)
    (fun n => a _) (fun n => b _) (fun x hx => (y x hx).comp j.tendsto_atTop) cg
  exact q (φ (ψ n)) hn
#print axioms branchUnique
end Gravity

import RadiusContinuity
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {w V : ℝ}

theorem cylinderVolume (V : ℝ) (v : 0 ≤ V) :
    Admissible (fun _ => √V) ∧ size (fun _ => √V) = V := by
  refine ⟨⟨continuousOn_const,concaveOn_const _ (convex_Icc 0 1),fun _ _ => sqrt_nonneg _⟩,?_⟩
  unfold size
  simp [Real.sq_sqrt v]

theorem bestExists (hw : 0 < w) (hw' : w < 1) (v : 0 < V) :
    ∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ BestRadius w R := by
  let S := {u : ℝ | ∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ attraction w R = u}
  have ne : S.Nonempty := by
    obtain ⟨a,b⟩ := cylinderVolume V v.le
    exact ⟨_,_,a,b,rfl⟩
  have bd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨R,_,_,rfl⟩
    exact attractionBound hw hw' R
  obtain ⟨u,_,tu,i⟩ := exists_seq_tendsto_sSup ne bd
  change ∀ n, ∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ attraction w R = u n at i
  choose f ad k j using i
  obtain ⟨φ,R,m,a,t⟩ := radiusCompact ad v (fun n => (k n).le)
  have e := sizeLimit (f:=fun n => f (φ n)) (fun n => ad _) v (fun n => (k _).le) t
  simp only [k] at e
  have r : size R = V := tendsto_nhds_unique e tendsto_const_nhds
  have s := attractionLimit hw hw' (f:=fun n => f (φ n)) (fun n => ad _) t
  simp only [j] at s
  have g : attraction w R = sSup S := tendsto_nhds_unique s (tu.comp m.tendsto_atTop)
  refine ⟨R,a,r,?_⟩
  intro B hb vb
  rw [g]
  exact le_csSup bd ⟨B,hb,vb.trans r,rfl⟩

theorem fixedVolumeStructure (hw : 0 < w) (hw' : w < 1) (v : 0 < V)
    (caps : LevelGeometry w) :
    (∃ R : ℝ → ℝ, Admissible R ∧ size R = V ∧ BestRadius w R) ∧
    (∀ R : ℝ → ℝ, Admissible R → size R = V → BestRadius w R → SingleProfile w R) := by
  refine ⟨bestExists hw hw' v,?_⟩
  intro R h e b
  exact optimizerStructure hw hw' caps h (e.symm ▸ v) b
#print axioms bestExists
#print axioms fixedVolumeStructure
end Gravity

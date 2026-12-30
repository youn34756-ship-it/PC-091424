import CapSheet
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}

theorem BadAt.high (e : BadAt w R m x) (s : Sheet w R) (h : 1 ≤ m) : 1 < m :=
  lt_of_not_ge fun k => e.2 (goodLow s.pos s.small e.1
    (s.level _ h _ (Ioo_subset_Icc_self e.1)) k)

theorem Sheet.eventUnique (s : Sheet w R) (hm : 1 ≤ m) (hu : 1 ≤ u)
    (hx : x ∈ inside) (hy : y ∈ inside)
    (e : Exceptional w x (R m x)) (f : Exceptional w y (R u y)) : x = y ∧ m = u := by
  obtain ⟨a,b⟩ := uniqueEvent s.pos s.small hx hy e f
  subst y
  have j := (s.level m hm x (Ioo_subset_Icc_self hx)).2.1 e.1
  rw [b] at j
  exact ⟨rfl,j.symm.trans ((s.level u hu x (Ioo_subset_Icc_self hx)).2.1 f.1)⟩

structure Onset (w : ℝ) (R : ℝ → ℝ → ℝ) (m x : ℝ) : Prop where
  high : 1 < m
  interior : x ∈ inside
  event : Exceptional w x (R m x)
  first : ∀ t, 1 ≤ t → t < m → ∀ y ∈ inside, Good w y (R t y)

def badLevels (w : ℝ) (R : ℝ → ℝ → ℝ) := {m : ℝ | 1 ≤ m ∧ ∃ x, BadAt w R m x}

theorem Sheet.onset (s : Sheet w R) : ∃ m x, Onset w R m x := by
  have ne : (badLevels w R).Nonempty := by
    let z : ℝ := 1/2
    let t := max 1 (fieldAt w z 0)
    have k : 1 ≤ t := le_max_left _ _
    have i : z ∈ inside := ⟨by unfold z;norm_num,by unfold z;norm_num⟩
    refine ⟨t,k,z,i,fun e => ?_⟩
    have j := fieldAnti s.pos s.small i.1 i.2 le_rfl e.1
    rw [(s.level _ k _ (Ioo_subset_Icc_self i)).2.1 e.1] at j
    exact j.not_ge (le_max_right _ _)
  have lb : 1 ∈ lowerBounds (badLevels w R) := fun _ h => h.1
  let v := sInf (badLevels w R)
  have lv : 1 ≤ v := le_csInf ne lb
  obtain ⟨M,_,cm,t⟩ := exists_seq_tendsto_sInf ne ⟨1,lb⟩
  choose X h using fun n => (t n).2
  obtain ⟨x,_,φ,j,k⟩ := isCompact_Icc.tendsto_subseq (fun n => Ioo_subset_Icc_self (h n).1)
  have b : BadAt w R v x := s.badLimit (cm.comp j.tendsto_atTop) k
    (fun n => (t _).1) (fun n => h _)
  have hv := b.high s lv
  have g : ∀ t, 1 ≤ t → t < v → ∀ y ∈ inside, Good w y (R t y) := by
    intro u hu q y hy
    by_contra bad
    exact q.not_ge (csInf_le ⟨1,lb⟩ (show u ∈ badLevels w R from ⟨hu,y,hy,bad⟩))
  refine ⟨v,x,hv,b.1,s.eventOfPast hv b ?_,g⟩
  filter_upwards [Ioo_mem_nhds b.1.1 b.1.2] with y hy
  filter_upwards [Ioo_mem_nhdsLT hv] with u hu
  exact g u hu.1.le hu.2 y hy

theorem Onset.only (a : Onset w R m x) (s : Sheet w R) (e : BadAt w R m y) : x = y := by
  apply (s.eventUnique a.high.le a.high.le a.interior e.1 a.event _).1
  apply s.eventOfPast a.high e
  filter_upwards [Ioo_mem_nhds e.1.1 e.1.2] with z hz
  filter_upwards [Ioo_mem_nhdsLT a.high] with t ht
  exact a.first t ht.1.le ht.2 z hz
#print axioms Sheet.onset
#print axioms Onset.only
end Gravity

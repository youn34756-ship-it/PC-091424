import CapConcave
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 2400000
variable {x r a b w m t : ℝ} {F T : ℝ → ℝ}
variable {R : ℝ → ℝ → ℝ} {y u v : ℝ}

theorem Sheet.atUpper (s : Sheet w R) (o : Onset w R u y) (h : u < m) (hx : x ∈ inside)
    (p : 0 < R m x) (l : 0 < leftEnd w x (R m x)) (r : 0 < rightEnd w x (R m x))
    (k : G2 w x (R m x) ≤ 0) :
    (∀ z ∈ Ioo 0 x, Good w z (R m z)) ∨ (∀ z ∈ Ioo x 1, Good w z (R m z)) := by
  have hm := (o.high.trans h).le
  rcases k.eq_or_lt with e|e
  · by_contra! bad
    obtain ⟨⟨a,ha,q⟩,⟨b,hb,d⟩⟩ := bad
    have c := capCont s.pos s.small (continuousAt_id (x:=x)) (s.slice m).continuousAt hx p
    have f : IsLocalMin (fun z => G2 w z (R m z)) x := by
      change ∀ᶠ z in 𝓝 x, G2 w x (R m x) ≤ G2 w z (R m z)
      rw [e]
      filter_upwards [Ioo_mem_nhds ha.2 hb.1,(s.slice m).continuousAt.eventually (lt_mem_nhds p),
        c.left.eventually (lt_mem_nhds l),c.right.eventually (lt_mem_nhds r)] with z hz i j v
      exact le_of_not_gt fun g => s.unbroken m ⟨hm,a,b,z,⟨⟨ha.1,ha.2.trans hx.2⟩,q⟩,
        ⟨⟨hx.1.trans hb.1,hb.2⟩,d⟩,hz.1,hz.2,i,j,v,g⟩
    have j := f.hasDerivAt_eq_zero (G2D s.pos s.small (s.slice m) (s.level m hm) hx p)
    rw [zeroDG2 hx p e] at j
    have v : Exceptional w x (R m x) := ⟨p,l.le,r.le,e,(div_eq_zero_iff.mp j).resolve_right p.ne'⟩
    exact h.ne (s.eventUnique o.high.le hm o.interior hx o.event v).2
  exact s.outer hm hx ⟨p,l,r,e⟩

theorem Sheet.geometry (s : Sheet w R) (o : Onset w R u y) : LevelGeometry w := by
  intro m hm F cf lev x hx p t l r e
  rcases le_or_gt m u with k|k
  · left
    have i : Icc 0 x ⊆ unitH := Icc_subset_Icc le_rfl hx.2.le
    exact ⟨convex_Icc _ _,fun _ ha _ hb => (s.low o m hm k F cf lev).2 (i ha) (i hb)⟩
  have j (z : ℝ) (hz : z ∈ inside) : F z = R m z :=
    radiusEq (lev z (Ioo_subset_Icc_self hz)) (s.level m (o.high.trans k).le z (Ioo_subset_Icc_self hz))
  obtain ⟨eq,g⟩ := supportData s.pos s.small cf lev hx p e
  subst t
  rw [j x hx] at p l r g
  have a : 0 < leftEnd w x (R m x) := by unfold leftEnd;linarith
  have b : 0 < rightEnd w x (R m x) := by unfold rightEnd;linarith
  rcases s.atUpper o k hx p a b g with d|d
  · left
    have i : Ioo 0 x ⊆ inside := Ioo_subset_Ioo le_rfl hx.2.le
    apply mildConcave s.pos s.small cf lev i
    intro z hz
    rw [j z (i hz)]
    exact (d z hz).mild
  · right
    have i : Ioo x 1 ⊆ inside := Ioo_subset_Ioo hx.1.le le_rfl
    apply mildConcave s.pos s.small cf lev i
    intro z hz
    rw [j z (i hz)]
    exact (d z hz).mild

theorem capsSolved (hw : 0 < w) (hw' : w < 1) : LevelGeometry w ∧
    ∃ θ : ℝ, 1 < θ ∧ LowConcavity w θ ∧
      ∃ x r, x ∈ inside ∧ Exceptional w x r ∧ fieldAt w x r = θ := by
  obtain ⟨R,c,l⟩ := family hw hw' zero_lt_one
  have s : Sheet w R := ⟨hw,hw',c,l⟩
  obtain ⟨θ,x,o⟩ := s.onset
  exact ⟨s.geometry o,θ,o.high,s.low o,x,R θ x,o.interior,o.event,
    (l θ o.high.le x (Ioo_subset_Icc_self o.interior)).2.1 o.event.1⟩
#print axioms capsSolved
end Gravity

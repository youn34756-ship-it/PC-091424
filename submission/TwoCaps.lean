import TiltSummit
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

variable {R : ℝ → ℝ → ℝ} {F : ℝ → ℝ}

structure TwoCaps (w m : ℝ) (F : ℝ → ℝ) (a b : ℝ) : Prop where
  hw : 0 < w
  hw' : w < 1
  high : 1 < m
  cont : Continuous F
  level : ∀ x ∈ unitH, IsRadius w m x (F x)
  edges : 0 < a ∧ a < b ∧ b < 1
  left : StrictConcaveOn ℝ (Icc 0 a) F
  right : StrictConcaveOn ℝ (Icc b 1) F
  noPeak : ∀ x ∈ Ioo a b, ∀ t : ℝ, 0 < F x → 0 < F x-t*x → 0 < F x+t*(1-x) →
    (∀ᶠ z in 𝓝 x, F z ≤ F x+t*(z-x)) → False

theorem Sheet.caps (h : Sheet w R) (o : Onset w R u y) (hm : u < m)
    (ne : ¬ ConcaveOn ℝ unitH (R m)) : ∃ a b, TwoCaps w m (R m) a b := by
  have p := o.high.trans hm
  have l := h.level m p.le
  let D := {x | BadAt w R m x}
  have d : D ⊆ unitH := fun _ hx => Ioo_subset_Icc_self hx.1
  have c : IsCompact D := by
    apply isCompact_Icc.of_isClosed_subset _ d
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨X,k,t⟩ := mem_closure_iff_seq_limit.mp hx
    exact h.badLimit tendsto_const_nhds t (fun _ => p.le) k
  have i : D.Nonempty := by
    by_contra! z
    apply ne (mildConcave h.pos h.small (h.slice m) l Subset.rfl _)
    intro x hx
    apply Good.mild
    exact Classical.byContradiction fun g => Set.notMem_empty x (z ▸ (show x ∈ D from ⟨hx,g⟩))
  obtain ⟨a,ha,k⟩ := c.exists_isLeast i
  obtain ⟨b,hb,j⟩ := c.exists_isGreatest i
  have la (z : ℝ) (hz : z ∈ Ioo 0 a) : Good w z (R m z) := by
    by_contra q
    exact hz.2.not_ge (k ⟨⟨hz.1,hz.2.trans ha.1.2⟩,q⟩)
  have rb (z : ℝ) (hz : z ∈ Ioo b 1) : Good w z (R m z) := by
    by_contra q
    exact hz.1.not_ge (j ⟨⟨hb.1.1.trans hz.1,hz.2⟩,q⟩)
  have ab : a < b := by
    refine (k hb).lt_of_ne ?_
    intro e
    apply ne (mildConcave h.pos h.small (h.slice m) l Subset.rfl _)
    intro z hz
    rcases lt_trichotomy z a with t|t|t
    · exact (la z ⟨hz.1,t⟩).mild
    · subst z
      have v : ∀ᶠ z in 𝓝[<] a, Good w z (R m z) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT ha.1.1) la
      exact (endData h.pos h.small (h.slice m) l ha.1 v ha.2).1
    · exact (rb z ⟨e.ge.trans_lt t,hz.2⟩).mild
  refine ⟨a,b,h.pos,h.small,p,h.slice m,l,⟨ha.1.1,ab,hb.1.2⟩,
    strictCap h.pos h.small (h.slice m) l (Ioo_subset_Ioo le_rfl ha.1.2.le) la,
    strictCap h.pos h.small (h.slice m) l (Ioo_subset_Ioo hb.1.1.le le_rfl) rb,?_⟩
  intro z hz t q i j k
  have z0 : z ∈ inside := ⟨ha.1.1.trans hz.1,hz.2.trans hb.1.2⟩
  obtain ⟨g,f⟩ := supportData h.pos h.small (h.slice m) l z0 q k
  subst t
  rcases h.atUpper o hm z0 q (by unfold leftEnd;linarith)
      (by unfold rightEnd;linarith) f with r|r
  · exact ha.2 (r a ⟨ha.1.1,hz.1⟩)
  exact hb.2 (r b ⟨hz.2,hb.1.2⟩)

structure Summits (F U V : ℝ → ℝ) (a b : ℝ) : Prop where
  left : ∀ s, -1 < s → ContinuousAt U s ∧ Summit F 0 a s (U s)
  right : ∀ s, -1 < s → ContinuousAt V s ∧ Summit F b 1 s (V s)

theorem TwoCaps.select (h : TwoCaps w m F a b) : ∃ U V, Summits F U V a b := by
  obtain ⟨i,j,k⟩ := h.edges
  obtain ⟨U,u⟩ := summitSelect h.cont le_rfl i.le (j.trans k).le h.left
  obtain ⟨V,v⟩ := summitSelect h.cont (i.trans j).le k.le le_rfl h.right
  exact ⟨U,V,u,v⟩

theorem TwoCaps.unique (h : TwoCaps w m F a b) (k : Summits F U V a b)
    (geo : ∀ s u, Paired w m U V s u → TwoLobes w m U V s u)
    (p : Paired w m U V s u) (q : Paired w m U V t v) : s = t ∧ u = v := by
  have cu := fun s hs => (k.left s hs).1
  have cv := fun s hs => (k.right s hs).1
  apply tiltRootUnique cu cv _ geo p q
  apply tiltRadial h.hw h.hw' (zero_lt_one.trans h.high) cu cv
  intro x hx
  have i := (k.left x hx).2.domain
  have j := (k.right x hx).2.domain
  exact ⟨i.1,(i.2.trans_lt h.edges.2.1).trans_le j.1,j.2⟩
#print axioms Sheet.caps
#print axioms TwoCaps.unique
end Gravity

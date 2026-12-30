import TwoCaps
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}
variable {U V : ℝ → ℝ} {p : Tilt}

variable {R F S : ℝ → ℝ} {l r : ℝ}

theorem Wings.ext (h : Wings w m a b p l r) (k : Wings w m a b p s t) : l = s ∧ r = t := by
  obtain ⟨i,j,g,q,z⟩ := h.edges
  obtain ⟨i',j',_,q',z'⟩ := k.edges
  constructor
  · rcases lt_trichotomy l s with d|d|d
    · obtain ⟨x,u,v⟩ := exists_between d
      exact False.elim ((h.pos x u (by linarith) (Or.inl (by linarith))).not_ge
        (k.neg x ⟨by linarith,by linarith⟩ (Or.inl v)).le)
    · exact d
    obtain ⟨x,u,v⟩ := exists_between d
    exact False.elim ((k.pos x u (by linarith) (Or.inl (by linarith))).not_ge
      (h.neg x ⟨by linarith,by linarith⟩ (Or.inl v)).le)
  · rcases lt_trichotomy r t with d|d|d
    · obtain ⟨x,u,v⟩ := exists_between d
      exact False.elim ((k.pos x (by linarith) v (Or.inr (by linarith))).not_ge
        (h.neg x ⟨by linarith,by linarith⟩ (Or.inr u)).le)
    · exact d
    obtain ⟨x,u,v⟩ := exists_between d
    exact False.elim ((h.pos x (by linarith) v (Or.inr (by linarith))).not_ge
      (k.neg x ⟨by linarith,by linarith⟩ (Or.inr u)).le)

def Located (w m : ℝ) (F U V R : ℝ → ℝ) :=
  ∃ s u l r, Paired w m U V s u ∧ Wings w m (U s) (V s) (s,u) l r ∧
    ∀ z ∈ unitH, R z = if l ≤ z ∧ z ≤ r then tilted (s,u) z else F z

def RootGeometry (w : ℝ) := ∀ (m a b : ℝ) (F U V : ℝ → ℝ),
  TwoCaps w m F a b → Summits F U V a b →
    ∀ s u, Paired w m U V s u → TwoLobes w m U V s u

def StationaryLocation (w : ℝ) := ∀ (m a b : ℝ) (F U V : ℝ → ℝ),
  TwoCaps w m F a b → ¬ ConcaveOn ℝ unitH F → Summits F U V a b →
    ∀ R, Stationary w m R → Located w m F U V R

theorem tiltLevel (hw : 0 < w) (hw' : w < 1)
    (g : RootGeometry w) (k : StationaryLocation w) : LevelUnique w := by
  intro m hm R S r s
  obtain ⟨B,c,h⟩ := family hw hw' zero_lt_one
  have y : Sheet w B := ⟨hw,hw',c,h⟩
  obtain ⟨t,x,o⟩ := y.onset
  rcases le_or_gt m t with lo|hi
  · exact lowUnique hw hw' (y.low o) hm lo r s
  have j := h m (o.high.trans hi).le
  by_cases d : ConcaveOn ℝ unitH (B m)
  · have a : Admissible (B m) := ⟨(y.slice m).continuousOn,d,fun z hz => (j z hz).1⟩
    exact (belowThreshold r a j).trans (belowThreshold s a j).symm
  obtain ⟨a,b,f⟩ := y.caps o hi d
  obtain ⟨U,V,z⟩ := f.select
  obtain ⟨t₁,u,l₁,r₁,p,A,i⟩ := k _ _ _ _ _ _ f d z _ r
  obtain ⟨t₂,v,l₂,r₂,q,D,j⟩ := k _ _ _ _ _ _ f d z _ s
  obtain ⟨rfl,rfl⟩ := f.unique z (g _ _ _ _ _ _ f z) p q
  obtain ⟨rfl,rfl⟩ := A.ext D
  intro x hx
  exact (i x hx).trans (j x hx).symm

theorem tiltReduction {W : ℝ} (hw : 0 < w) (hw' : w < 1) (v : 0 < W)
    (g : RootGeometry w) (k : StationaryLocation w) :
    ∃ R : ℝ → ℝ, Admissible R ∧ size R = W ∧ SingleProfile w R ∧ BestRadius w R ∧
      ∀ S : ℝ → ℝ, Admissible S → size S = W → ¬ EqOn R S unitH →
        attraction w S < attraction w R :=
  allVolumes hw hw' v (capsSolved hw hw').1 (tiltLevel hw hw' g k)
#print axioms tiltReduction
end Gravity

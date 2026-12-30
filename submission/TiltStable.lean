import TiltFreeze
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {a b c d s t u v x y w m : ℝ}

variable {l r : ℝ} {U V : ℝ → ℝ}

def Paired (w m : ℝ) (U V : ℝ → ℝ) (s u : ℝ) :=
  TiltRoot (tiltMom w m U V 0) (tiltMom w m U V 1) s u

def TwoLobes (w m : ℝ) (U V : ℝ → ℝ) (s u : ℝ) :=
  ∃ l r d p e n n' Z Y,
    Wings w m (U s) (V s) (s,u) l r ∧ BeltData u (u*s) w m l d p e r n n' Z Y

theorem tiltStable (cu : ContinuousAt U s) (cv : ContinuousAt V s)
    (h : Paired w m U V s u) (b : TwoLobes w m U V s u) :
    StableZero (tiltMom w m U V 0) (tiltMom w m U V 1) s u := by
  obtain ⟨l,r,d,z,e,n,n',Z,Y,k,g⟩ := b
  have i : moment 0 (cutQ w m (U s) (V s) (s,u)) = 0 := h.2.2.1
  have j : moment 1 (cutQ w m (U s) (V s) (s,u)) = 0 := h.2.2.2
  have zi := i
  have zj := j
  rw [k.rawMoment] at i j
  have a := stableIntegral g (by simpa [rawQ] using i) (by simpa [rawQ] using j)
  let H (n : ℕ) (q : Tilt) := moment n (cutRate w m (U s) (V s) (s,u) q)
  have c (n : ℕ) : ContinuousAt (H n) (s,u) :=
    momentCont (rateMeas w m (U s) (V s) (s,u)) (secBound k.valid w m (U s) (V s))
      ((openAE.and k.clear).mono fun x hx => rateCont k.valid (Ioo_subset_Icc_self hx.1) hx.2) n
  have f : 0 < H 0 (s,u) ∧ 0 < H 0 (s,u)*H 2 (s,u)-H 1 (s,u)^2 := by
    unfold H
    rw [k.diag,k.diag,k.diag]
    simpa using a
  refine ⟨H 0,H 1,H 2,c 0,c 1,c 2,f.1,f.2,?_⟩
  filter_upwards [freeze k cu cv,momentChange k.valid w m (U s) (V s) 0,
    momentChange k.valid w m (U s) (V s) 1] with q eq b d
  unfold tiltMom H
  rw [eq]
  rw [zi] at b
  rw [zj] at d
  simp only [Nat.reduceAdd] at b d
  constructor <;> linarith

theorem tiltRootUnique (cu : ∀ s, -1 < s → ContinuousAt U s)
    (cv : ∀ s, -1 < s → ContinuousAt V s)
    (mass : RadialSystem (tiltMom w m U V 0) (tiltMom w m U V 1))
    (geo : ∀ s u, Paired w m U V s u → TwoLobes w m U V s u)
    (h : Paired w m U V s u) (k : Paired w m U V t v) : s = t ∧ u = v :=
  mass.unique (fun x y j => tiltStable (cu x j.1) (cv x j.1) j (geo x y j)) h k
#print axioms tiltStable
#print axioms tiltRootUnique
end Gravity

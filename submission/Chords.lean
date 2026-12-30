import Sections
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B C : Set Plane} {a b x y z u v : ℝ}

def chordSet (A : Set Plane) := {p : Plane | 0 ≤ p.2 ∧
  ∃ t : ℝ, (p.1,t) ∈ A ∧ (p.1,t+p.2) ∈ A}

def Mixes (A B C : Set Plane) (a b : ℝ) :=
  ∀ p ∈ A, ∀ q ∈ B, a • p+b • q ∈ C

theorem chordCompact (h : IsCompact A) : IsCompact (chordSet A) := by
  let S := {p : Plane × Plane | p.1.1 = p.2.1 ∧ p.1.2 ≤ p.2.2}
  let f := fun p : Plane × Plane => (p.1.1,p.2.2-p.1.2)
  have k : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_eq continuous_fst.fst continuous_snd.fst
    exact isClosed_le continuous_fst.snd continuous_snd.snd
  have e : chordSet A = f '' ((A ×ˢ A) ∩ S) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨i,t,j,l⟩
      refine ⟨((x,t),(x,t+y)),⟨⟨j,l⟩,rfl,le_add_of_nonneg_right i⟩,?_⟩
      simp [f]
    rintro ⟨⟨⟨x,y⟩,⟨z,t⟩⟩,⟨⟨i,j⟩,e,v⟩,ef⟩
    rw [←ef]
    change x = z at e
    subst z
    exact ⟨sub_nonneg.mpr v,y,i,by simpa [f] using j⟩
  rw [e]
  exact ((h.prod h).inter_right k).image (by unfold f;fun_prop)

theorem chordMix (g : Mixes A B C a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mixes (chordSet A) (chordSet B) (chordSet C) a b := by
  rintro ⟨x,y⟩ ⟨i,t,j,k⟩ ⟨u,v⟩ ⟨p,z,q,r⟩
  refine ⟨add_nonneg (mul_nonneg ha i) (mul_nonneg hb p),a*t+b*z,g _ j _ q,?_⟩
  have l := g _ k _ r
  change (a*x+b*u,a*(t+y)+b*(z+v)) ∈ C at l
  rw [show a*(t+y)+b*(z+v)=a*t+b*z+(a*y+b*v) by ring] at l
  exact l

theorem chordConvex (g : Convex ℝ A) : Convex ℝ (chordSet A) :=
  fun x hx y hy _ _ ha hb s =>
    chordMix (A:=A) (B:=A) (C:=A) (fun _ j _ k => g j k ha hb s) ha hb x hx y hy

theorem chordSection (c : IsCompact A) (h : Convex ℝ A) (x : ℝ) :
    volume.real (sectionAt (chordSet A) x) = volume.real (sectionAt A x) := by
  rcases (sectionAt A x).eq_empty_or_nonempty with e|n
  · have j : sectionAt (chordSet A) x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨_,t,i,_⟩
      exact Set.notMem_empty t (e ▸ (show t ∈ sectionAt A x from i))
    simp [e,j]
  obtain ⟨a,b,k,v⟩ := intervalForm (sectionCompact c x) (sectionConvex h x) n
  have p (z : ℝ) : (x,z) ∈ A ↔ z ∈ Icc a b := Set.ext_iff.mp v z
  have q : sectionAt (chordSet A) x = Icc 0 (b-a) := by
    ext y
    change (0 ≤ y ∧ ∃ z : ℝ, (x,z) ∈ A ∧ (x,z+y) ∈ A) ↔ _
    simp only [p,mem_Icc]
    constructor
    · rintro ⟨i,z,⟨j,_⟩,_,l⟩
      exact ⟨i,by linarith⟩
    rintro ⟨i,j⟩
    exact ⟨i,a,⟨le_rfl,k⟩,by linarith,by linarith⟩
  rw [q,v,Real.volume_real_Icc,Real.volume_real_Icc,sub_zero]

theorem chordArea (c : IsCompact A) (h : Convex ℝ A) :
    volume.real (chordSet A) = volume.real A := by
  have j := chordCompact c
  rw [(sectionsVolume j.measurableSet j.measure_lt_top.ne).2,
    (sectionsVolume c.measurableSet c.measure_lt_top.ne).2]
  exact integral_congr_ae (Eventually.of_forall (chordSection c h))
#print axioms chordArea
end Gravity

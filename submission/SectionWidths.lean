import Chords
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B C : Set Plane} {a b x y z u v : ℝ}

def widthAt (A : Set Plane) (x : ℝ) := volume.real (horizontal A x)
def meanWidth (A : Set Plane) (u : ℝ) := ∫ t in (0:ℝ)..1, widthAt A (u*t)

structure Spans (A : Set Plane) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  range : ∀ p ∈ A, p.2 ∈ Icc 0 u
  full : ∀ z ∈ Icc (0:ℝ) 1, (horizontal A (u*z)).Nonempty

theorem chordSpan (c : IsCompact A) (k : Convex ℝ A) (n : A.Nonempty) :
    ∃ u, Spans (chordSet A) u := by
  obtain ⟨⟨x,y⟩,h⟩ := n
  have i : (x,0) ∈ chordSet A := ⟨le_rfl,y,h,by simpa⟩
  obtain ⟨⟨w,v⟩,j,g⟩ := (chordCompact c).exists_isMaxOn ⟨_,i⟩ continuous_snd.continuousOn
  refine ⟨v,j.1,fun p hp => ⟨hp.1,g hp⟩,?_⟩
  intro z hz
  have q := chordConvex k i j (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  change ((1-z)*x+z*w,(1-z)*0+z*v) ∈ chordSet A at q
  rw [mul_zero,zero_add,mul_comm z v] at q
  exact ⟨_,q⟩

theorem widthIntegral (c : IsCompact A) (u : ℝ) :
    IntervalIntegrable (fun t => widthAt A (u*t)) volume 0 1 := by
  by_cases e : u = 0
  · subst u
    simp only [zero_mul];exact intervalIntegrable_const
  have h : IntervalIntegrable (widthAt A) volume 0 u := (horizontalsVolume c).1.intervalIntegrable
  simpa only [zero_div,div_self e] using h.comp_mul_left (c:=u)

theorem widthScale (A : Set Plane) (u : ℝ) :
    u*meanWidth A u = ∫ t in (0:ℝ)..u, widthAt A t := by
  by_cases e : u = 0
  · simp [e]
  unfold meanWidth
  rw [intervalIntegral.integral_comp_mul_left _ e,mul_zero,mul_one,smul_eq_mul,
    mul_inv_cancel_left₀ e]

theorem spanArea (c : IsCompact A) (h : Spans A u) : volume.real A = u*meanWidth A u := by
  rw [widthScale,intervalIntegral.integral_of_le h.nonneg,←integral_Icc_eq_integral_Ioc,
    (horizontalsVolume c).2]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have e : horizontal A x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun y hy => hx (h.range (y,x) hy))
  simp [widthAt,e]

theorem partialArea (c : IsCompact A) (hu : 0 ≤ u) : u*meanWidth A u ≤ volume.real A := by
  rw [widthScale,intervalIntegral.integral_of_le hu,(horizontalsVolume c).2]
  exact setIntegral_le_integral (horizontalsVolume c).1 (Eventually.of_forall
    fun _ => measureReal_nonneg)

theorem widthAdd (c : IsCompact A) (k : Convex ℝ A) (n : (horizontal A x).Nonempty)
    (d : IsCompact B) (i : Convex ℝ B) (p : (horizontal B y).Nonempty)
    (f : IsCompact C) (g : Convex ℝ C) (m : Mixes A B C a b) :
    a*widthAt A x+b*widthAt B y ≤ widthAt C (a*x+b*y) := by
  obtain ⟨l,r,j,h⟩ := intervalForm (horizCompact c x) (horizConvex k x) n
  obtain ⟨s,t,u,v⟩ := intervalForm (horizCompact d y) (horizConvex i y) p
  have z : Icc (a*l+b*s) (a*r+b*t) ⊆ horizontal C (a*x+b*y) := by
    apply (horizConvex g _).ordConnected.out
    · exact m (l,x) (show l ∈ horizontal A x by rw [h];exact left_mem_Icc.mpr j)
        (s,y) (show s ∈ horizontal B y by rw [v];exact left_mem_Icc.mpr u)
    exact m (r,x) (show r ∈ horizontal A x by rw [h];exact right_mem_Icc.mpr j)
      (t,y) (show t ∈ horizontal B y by rw [v];exact right_mem_Icc.mpr u)
  refine le_trans ?_ (measureReal_mono z (horizCompact f _).measure_lt_top.ne)
  unfold widthAt
  rw [h,v,Real.volume_real_Icc,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr j),max_eq_left (sub_nonneg.mpr u)]
  apply le_max_of_le_left
  exact le_of_eq (by ring)
#print axioms widthAdd
#print axioms spanArea
end Gravity

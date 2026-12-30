import SectionWidths
open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 1800000
variable {A B C : Set Plane} {a b x y z u v : ℝ}

theorem widthCS (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*√(u*x)+b*√(v*y))^2 ≤ (a*u+b*v)*(a*x+b*y) := by
  rw [Real.sqrt_mul hu,Real.sqrt_mul hv]
  have d : (a*u+b*v)*(a*x+b*y) - (a*(√u*√x)+b*(√v*√y))^2 =
      a*b*(√u*√y-√v*√x)^2 := by
    simp only [sub_sq,add_sq,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv,Real.sq_sqrt hx,Real.sq_sqrt hy]
    ring
  exact sub_nonneg.mp (d.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem meanWidthNonneg (A : Set Plane) (u : ℝ) : 0 ≤ meanWidth A u :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => measureReal_nonneg)

theorem brunnSpans (c : IsCompact A) (k : Convex ℝ A) (n : Spans A u)
    (d : IsCompact B) (i : Convex ℝ B) (p : Spans B v)
    (f : IsCompact C) (g : Convex ℝ C) (m : Mixes A B C a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*√(volume.real A)+b*√(volume.real B) ≤ √(volume.real C) := by
  have h : a*meanWidth A u+b*meanWidth B v ≤ meanWidth C (a*u+b*v) := by
    unfold meanWidth
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add ((widthIntegral c u).const_mul a) ((widthIntegral d v).const_mul b)]
    apply intervalIntegral.integral_mono_on zero_le_one
      (((widthIntegral c u).const_mul a).add ((widthIntegral d v).const_mul b)) (widthIntegral f _)
    intro x hx
    rw [show (a*u+b*v)*x=a*(u*x)+b*(v*x) by ring]
    exact widthAdd c k (n.full x hx) d i (p.full x hx) f g m
  have e := add_nonneg (mul_nonneg ha n.nonneg) (mul_nonneg hb p.nonneg)
  rw [spanArea c n,spanArea d p]
  apply Real.le_sqrt_of_sq_le
  exact (widthCS n.nonneg p.nonneg (meanWidthNonneg A u) (meanWidthNonneg B v) ha hb).trans
    ((mul_le_mul_of_nonneg_left h e).trans (partialArea f e))

/-- Planar Brunn–Minkowski, including zero-area convex sets, by measuring
the vertical chords and integrating the horizontal widths. -/
theorem brunnPlane (c : IsCompact A) (k : Convex ℝ A) (n : A.Nonempty)
    (d : IsCompact B) (i : Convex ℝ B) (p : B.Nonempty)
    (f : IsCompact C) (g : Convex ℝ C) (m : Mixes A B C a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*√(volume.real A)+b*√(volume.real B) ≤ √(volume.real C) := by
  obtain ⟨u,h⟩ := chordSpan c k n
  obtain ⟨v,j⟩ := chordSpan d i p
  rw [←chordArea c k,←chordArea d i,←chordArea f g]
  exact brunnSpans (chordCompact c) (chordConvex k) h (chordCompact d) (chordConvex i) j
    (chordCompact f) (chordConvex g) (chordMix m ha hb) ha hb
#print axioms brunnPlane
end Gravity

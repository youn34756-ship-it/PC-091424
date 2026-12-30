import EndLimits
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {G R : ℝ → ℝ} {x M : ℝ}

def inset (x s : ℝ) := (1-s)*x+s/2

theorem insetMem (hx : x ∈ unitH) {s : ℝ} (hs : s ∈ inside) : inset x s ∈ inside := by
  have p := sub_pos.mpr hs.2
  have q := hs.1
  unfold inset
  exact ⟨by have := hx.1; positivity,by linarith [mul_le_mul_of_nonneg_left hx.2 p.le]⟩

theorem insetLimit (h : ContinuousOn R unitH) (hx : x ∈ unitH) :
    Tendsto (fun s => R (inset x s)) (𝓝[>] 0) (𝓝 (R x)) := by
  apply (h x hx).tendsto.comp (f:=inset x)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have c : Continuous (inset x) := by unfold inset; fun_prop
    simpa [inset] using (c.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α:=ℝ))] with s hs
    exact Ioo_subset_Icc_self (insetMem hx hs)

theorem extendAdmissible (h : InteriorLimit G) (c : ContinuousOn R unitH)
    (e : EqOn R G inside) : Admissible R := by
  refine ⟨c,⟨convex_Icc 0 1,?_⟩,?_⟩
  · intro x hx y hy a b ha hb s
    have k := (convex_Icc (𝕜:=ℝ) 0 1) hx hy ha hb s
    simp only [smul_eq_mul] at k ⊢
    apply le_of_tendsto_of_tendsto (((insetLimit c hx).const_mul a).add
      ((insetLimit c hy).const_mul b)) (insetLimit c k)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α:=ℝ))] with t ht
    have ax := insetMem hx ht
    have ay := insetMem hy ht
    have z := h.conc.2 ax ay ha hb s
    simp only [smul_eq_mul] at z
    rw [e ax,e ay,e (insetMem k ht),
      show inset (a*x+b*y) t = a*inset x t+b*inset y t by
        unfold inset
        linarith [congrArg (fun u => u*t) s]]
    exact z
  · intro x hx
    apply ge_of_tendsto (insetLimit c hx)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α:=ℝ))] with t ht
    rw [e (insetMem hx ht)]
    exact h.nn _ (insetMem hx ht)

theorem radiusCompact {f : ℕ → ℝ → ℝ} (ad : ∀ n, Admissible (f n)) (p : 0 < M)
    (bd : ∀ n, size (f n) ≤ M) :
    ∃ (φ : ℕ → ℕ) (R : ℝ → ℝ), StrictMono φ ∧ Admissible R ∧
      ∀ x ∈ inside, Tendsto (fun n => f (φ n) x) atTop (𝓝 (R x)) := by
  obtain ⟨φ,G,j,k⟩ := subRadius ad (show 0 < √(32*M) by positivity)
    (fun n z hz => (heightBound (ad n) hz).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (bd n) (by norm_num))))
  have h := innerLimit (f:=fun n => f (φ n)) (fun n => ad _) k
  obtain ⟨R,c,e⟩ := continuousExtension h
  exact ⟨φ,R,j,extendAdmissible h c e,fun x hx => by rw [e hx]; exact k x hx⟩
#print axioms radiusCompact
end Gravity

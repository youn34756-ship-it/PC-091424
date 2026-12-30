import RadiusRatios
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Gravity
set_option maxHeartbeats 2000000
variable {R : ℝ → ℝ} {x y M ε : ℝ}

theorem gapBound (h : Admissible R) (hx : x ∈ inside) (hy : y ∈ inside)
    (xy : x < y) (b : R x ≤ M) (u : (y-x)*M < x*ε) (v : (y-x)*M < (1-x)*ε) :
    dist (R x) (R y) < ε := by
  obtain ⟨p,q⟩ := ratios h (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) xy.le
  have g := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr xy.le)
  rw [Real.dist_eq,abs_lt]
  exact ⟨lt_of_mul_lt_mul_left (by linarith : x*(-ε) < x*(R x-R y)) hx.1.le,
    lt_of_mul_lt_mul_left (by linarith : (1-x)*(R x-R y)<(1-x)*ε) (sub_nonneg.mpr hx.2.le)⟩

theorem subRadius {f : ℕ → ℝ → ℝ} (ad : ∀ n, Admissible (f n)) (p : 0 < M)
    (bd : ∀ n, ∀ z ∈ unitH, f n z ≤ M) :
    ∃ (φ : ℕ → ℕ) (G : ℝ → ℝ), StrictMono φ ∧
      ∀ x ∈ inside, Tendsto (fun n => f (φ n) x) atTop (𝓝 (G x)) := by
  let a (n : ℕ) (q : ℚ) : Icc (0:ℝ) M :=
    ⟨f n (clip q),(ad n).nn _ (clipMem _),bd n _ (clipMem _)⟩
  obtain ⟨g,φ,j,k⟩ := CompactSpace.tendsto_subseq a
  have rats (q : ℚ) (hq : (q:ℝ) ∈ inside) : CauchySeq (fun n => f (φ n) q) := by
    have t := (continuous_subtype_val.tendsto (g q)).comp ((tendsto_pi_nhds.mp k) q)
    change Tendsto (fun n => f (φ n) (clip q)) atTop (𝓝 (g q).val) at t
    rw [clipped (Ioo_subset_Icc_self hq)] at t
    exact t.cauchySeq
  have every (x : ℝ) (hx : x ∈ inside) : ∃ z, Tendsto (fun n => f (φ n) x) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro e he
    have ux := hx.1
    have vx := sub_pos.mpr hx.2
    have y : x < min 1 (min (x+x*(e/3)/M) (x+(1-x)*(e/3)/M)) :=
      lt_min hx.2 (lt_min (lt_add_of_pos_right _ (by positivity))
        (lt_add_of_pos_right _ (by positivity)))
    obtain ⟨q,xq,qh⟩ := exists_rat_btwn y
    obtain ⟨q1,qa⟩ := lt_min_iff.mp qh
    obtain ⟨u,v⟩ := lt_min_iff.mp qa
    have qi : (q:ℝ) ∈ inside := ⟨hx.1.trans xq,q1⟩
    have near (n : ℕ) : dist (f (φ n) x) (f (φ n) q) < e/3 :=
      gapBound (ad _) hx qi xq (bd _ x (Ioo_subset_Icc_self hx))
        ((lt_div_iff₀ p).mp (by linarith)) ((lt_div_iff₀ p).mp (by linarith))
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (rats q qi) (e/3) (by linarith)
    refine ⟨N,fun m hm n hn => ?_⟩
    have r := hN m hm n hn
    linarith [near m,near n,dist_comm (f (φ n) x) (f (φ n) q),
      dist_triangle (f (φ m) x) (f (φ m) q) (f (φ n) q),
      dist_triangle (f (φ m) x) (f (φ n) q) (f (φ n) x)]
  choose! G t using every
  exact ⟨φ,G,j,t⟩
#print axioms subRadius
end Gravity

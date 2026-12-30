import LevelTangent
noncomputable section
namespace Gravity
open Jets
set_option maxHeartbeats 4000000
def jetX2 (x t : ℝ) := (-9:ℝ)*t^2*x^2 + (12:ℝ)*t^2*x^0 + (48:ℝ)*t^1*x^1 + (18:ℝ)*t^0*x^2 + (-9:ℝ)*t^0*x^0
def jetT2 (x t : ℝ) := (-6:ℝ)*t^1*x^3 + (24:ℝ)*t^1*x^1 + (24:ℝ)*t^0*x^2 + (-6:ℝ)*t^0*x^0

theorem jetD2 {x t : ℝ → ℝ} {z a b : ℝ} (hx : HasDerivAt x a z) (ht : HasDerivAt t b z) :
    HasDerivAt (fun y => jet2 (x y) (t y)) (jetX2 (x z) (t z)*a + jetT2 (x z) (t z)*b) z := by
  have d := ((((((((hasDerivAt_const z (-3:ℝ)).fun_mul (ht.fun_pow 2)).fun_mul (hx.fun_pow 3)).add (((hasDerivAt_const z (12:ℝ)).fun_mul (ht.fun_pow 2)).fun_mul hx)).add (((hasDerivAt_const z (24:ℝ)).fun_mul ht).fun_mul (hx.fun_pow 2))).sub ((hasDerivAt_const z (6:ℝ)).fun_mul ht)).add ((hasDerivAt_const z (6:ℝ)).fun_mul (hx.fun_pow 3))).sub ((hasDerivAt_const z (9:ℝ)).fun_mul hx))
  apply d.congr_deriv
  unfold jetX2 jetT2
  norm_num
  ring

def jetX3 (x t : ℝ) := (135:ℝ)*t^3*x^2 + (-60:ℝ)*t^3*x^0 + (144:ℝ)*t^2*x^3 + (-486:ℝ)*t^2*x^1 + (-540:ℝ)*t^1*x^2 + (135:ℝ)*t^1*x^0 + (-96:ℝ)*t^0*x^3 + (144:ℝ)*t^0*x^1
def jetT3 (x t : ℝ) := (135:ℝ)*t^2*x^3 + (-180:ℝ)*t^2*x^1 + (72:ℝ)*t^1*x^4 + (-486:ℝ)*t^1*x^2 + (72:ℝ)*t^1*x^0 + (-180:ℝ)*t^0*x^3 + (135:ℝ)*t^0*x^1

theorem jetD3 {x t : ℝ → ℝ} {z a b : ℝ} (hx : HasDerivAt x a z) (ht : HasDerivAt t b z) :
    HasDerivAt (fun y => jet3 (x y) (t y)) (jetX3 (x z) (t z)*a + jetT3 (x z) (t z)*b) z := by
  have d := ((((((((((((hasDerivAt_const z (45:ℝ)).fun_mul (ht.fun_pow 3)).fun_mul (hx.fun_pow 3)).sub (((hasDerivAt_const z (60:ℝ)).fun_mul (ht.fun_pow 3)).fun_mul hx)).add (((hasDerivAt_const z (36:ℝ)).fun_mul (ht.fun_pow 2)).fun_mul (hx.fun_pow 4))).sub (((hasDerivAt_const z (243:ℝ)).fun_mul (ht.fun_pow 2)).fun_mul (hx.fun_pow 2))).add ((hasDerivAt_const z (36:ℝ)).fun_mul (ht.fun_pow 2))).sub (((hasDerivAt_const z (180:ℝ)).fun_mul ht).fun_mul (hx.fun_pow 3))).add (((hasDerivAt_const z (135:ℝ)).fun_mul ht).fun_mul hx)).sub ((hasDerivAt_const z (24:ℝ)).fun_mul (hx.fun_pow 4))).add ((hasDerivAt_const z (72:ℝ)).fun_mul (hx.fun_pow 2))).sub (hasDerivAt_const z (9:ℝ)))
  apply d.congr_deriv
  unfold jetX3 jetT3
  norm_num
  ring

#print axioms jetD2
end Gravity

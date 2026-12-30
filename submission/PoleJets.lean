import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Gravity.Jets
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

def minor2 (d p t : ℝ) :=
  -4 * d^3 * t -
  8 * d^2 * p * t^2 +
  6 * d^2 * p -
  7 * d^2 * t^2 +
  2 * d^2 +
  16 * d * p^2 * t -
  15 * d * p * t^3 +
  7 * d * p * t +
  6 * d * t +
  2 * p^3 * t^2 -
  4 * p^3 +
  17 * p^2 * t^2 +
  4 * p^2 +
  13 * p * t^2 +
  5 * p -
  2 * t^2 -
  3

def minor3 (d p t : ℝ) :=
  24 * d^5 * t^2 -
  6 * d^5 +
  40 * d^4 * p * t^3 -
  90 * d^4 * p * t +
  36 * d^4 * t^3 -
  9 * d^4 * t -
  162 * d^3 * p^2 * t^2 +
  48 * d^3 * p^2 +
  60 * d^3 * p * t^4 -
  39 * d^3 * p * t^2 -
  24 * d^3 * p +
  48 * d^3 * t^2 -
  17 * d^3 -
  30 * d^2 * p^3 * t^3 +
  120 * d^2 * p^3 * t -
  123 * d^2 * p^2 * t^3 -
  198 * d^2 * p^2 * t +
  204 * d^2 * p * t^3 -
  186 * d^2 * p * t +
  87 * d^2 * t^3 -
  78 * d^2 * t +
  24 * d * p^4 * t^2 -
  16 * d * p^4 -
  45 * d * p^3 * t^4 -
  144 * d * p^3 * t^2 +
  96 * d * p^3 +
  120 * d * p^2 * t^4 -
  441 * d * p^2 * t^2 +
  54 * d * p^2 +
  165 * d * p * t^4 -
  354 * d * p * t^2 -
  34 * d * p -
  81 * d * t^2 +
  24 * d +
  6 * p^4 * t^3 +
  96 * p^4 * t -
  176 * p^3 * t^3 +
  114 * p^3 * t -
  354 * p^2 * t^3 -
  24 * p^2 * t -
  156 * p * t^3 -
  6 * p * t +
  16 * t^3 +
  36 * t

def high (d p : ℝ) :=
  -1536 * d^8 -
  3840 * d^6 * p^2 -
  21312 * d^6 * p +
  1432 * d^6 -
  352 * d^4 * p^4 -
  54672 * d^4 * p^3 -
  86760 * d^4 * p^2 +
  1092 * d^4 * p +
  3258 * d^4 +
  3072 * d^2 * p^6 -
  32960 * d^2 * p^5 -
  173664 * d^2 * p^4 -
  151728 * d^2 * p^3 -
  19088 * d^2 * p^2 +
  21714 * d^2 * p -
  1449 * d^2 -
  69984 * p^6 -
  162000 * p^5 -
  120264 * p^4 -
  8876 * p^3 +
  17496 * p^2 +
  2160 * p -
  864

def small (b p : ℝ) :=
  -1536 * b^8 -
  3840 * b^7 * p^2 -
  9024 * b^7 * p +
  1432 * b^7 -
  352 * b^6 * p^4 -
  31632 * b^6 * p^3 -
  1896 * b^6 * p^2 -
  7500 * b^6 * p +
  3258 * b^6 +
  3072 * b^5 * p^6 -
  31552 * b^5 * p^5 -
  12576 * b^5 * p^4 -
  38352 * b^5 * p^3 -
  1976 * b^5 * p^2 +
  8682 * b^5 * p -
  1449 * b^5 -
  6144 * b^4 * p^7 -
  6176 * b^4 * p^6 -
  65904 * b^4 * p^5 -
  18648 * b^4 * p^4 +
  7212 * b^4 * p^3 -
  6384 * b^4 * p^2 +
  5058 * b^4 * p -
  864 * b^4 +
  3072 * b^3 * p^8 -
  31552 * b^3 * p^7 -
  12576 * b^3 * p^6 -
  38352 * b^3 * p^5 -
  1976 * b^3 * p^4 +
  8682 * b^3 * p^3 -
  1449 * b^3 * p^2 -
  352 * b^2 * p^8 -
  31632 * b^2 * p^7 -
  1896 * b^2 * p^6 -
  7500 * b^2 * p^5 +
  3258 * b^2 * p^4 -
  3840 * b * p^8 -
  9024 * b * p^7 +
  1432 * b * p^6 -
  1536 * p^8

def wide (b p k : ℝ) :=
  4 * b^3 * k +
  6 * b^3 * p +
  2 * b^3 -
  8 * b^2 * k^2 * p -
  7 * b^2 * k^2 -
  16 * b^2 * k * p^2 -
  19 * b^2 * k * p -
  6 * b^2 * k -
  4 * b^2 * p^3 -
  8 * b^2 * p^2 +
  b^2 * p -
  3 * b^2 +
  15 * b * k^3 * p +
  2 * b * k^2 * p^3 +
  33 * b * k^2 * p^2 +
  27 * b * k^2 * p -
  2 * b * k^2 +
  16 * b * k * p^3 +
  19 * b * k * p^2 +
  6 * b * k * p +
  6 * b * p^3 +
  2 * b * p^2 -
  15 * k^3 * p^2 -
  8 * k^2 * p^3 -
  7 * k^2 * p^2 -
  4 * k * p^3

def middle (b p k : ℝ) :=
  6 * b^6 -
  24 * b^5 * k^2 -
  90 * b^5 * k * p -
  9 * b^5 * k -
  48 * b^5 * p^2 -
  6 * b^5 * p +
  17 * b^5 +
  40 * b^4 * k^3 * p +
  36 * b^4 * k^3 +
  162 * b^4 * k^2 * p^2 +
  159 * b^4 * k^2 * p -
  48 * b^4 * k^2 +
  120 * b^4 * k * p^3 +
  162 * b^4 * k * p^2 -
  150 * b^4 * k * p -
  78 * b^4 * k +
  16 * b^4 * p^4 +
  48 * b^4 * p^3 -
  66 * b^4 * p^2 -
  17 * b^4 * p -
  24 * b^4 -
  60 * b^3 * k^4 * p -
  30 * b^3 * k^3 * p^3 -
  283 * b^3 * k^3 * p^2 +
  60 * b^3 * k^3 * p +
  87 * b^3 * k^3 -
  24 * b^3 * k^2 * p^4 -
  342 * b^3 * k^2 * p^3 +
  84 * b^3 * k^2 * p^2 +
  498 * b^3 * k^2 * p +
  81 * b^3 * k^2 -
  144 * b^3 * k * p^4 -
  30 * b^3 * k * p^3 +
  294 * b^3 * k * p^2 +
  150 * b^3 * k * p +
  36 * b^3 * k -
  16 * b^3 * p^5 -
  48 * b^3 * p^4 +
  66 * b^3 * p^3 +
  17 * b^3 * p^2 +
  24 * b^3 * p +
  45 * b^2 * k^4 * p^3 +
  60 * b^2 * k^4 * p^2 -
  165 * b^2 * k^4 * p +
  66 * b^2 * k^3 * p^4 +
  310 * b^2 * k^3 * p^3 -
  546 * b^2 * k^3 * p^2 -
  330 * b^2 * k^3 * p +
  16 * b^2 * k^3 +
  24 * b^2 * k^2 * p^5 +
  342 * b^2 * k^2 * p^4 -
  84 * b^2 * k^2 * p^3 -
  498 * b^2 * k^2 * p^2 -
  81 * b^2 * k^2 * p +
  120 * b^2 * k * p^5 +
  162 * b^2 * k * p^4 -
  150 * b^2 * k * p^3 -
  78 * b^2 * k * p^2 +
  48 * b^2 * p^5 +
  6 * b^2 * p^4 -
  17 * b^2 * p^3 -
  45 * b * k^4 * p^4 -
  60 * b * k^4 * p^3 +
  165 * b * k^4 * p^2 -
  30 * b * k^3 * p^5 -
  283 * b * k^3 * p^4 +
  60 * b * k^3 * p^3 +
  87 * b * k^3 * p^2 -
  162 * b * k^2 * p^5 -
  159 * b * k^2 * p^4 +
  48 * b * k^2 * p^3 -
  90 * b * k * p^5 -
  9 * b * k * p^4 -
  6 * b * p^5 +
  60 * k^4 * p^4 +
  40 * k^3 * p^5 +
  36 * k^3 * p^4 +
  24 * k^2 * p^5

def jet1 (x t : ℝ) :=
  -3 * t * x -
  2 * x^2 +
  1

def jet2 (x t : ℝ) :=
  -3 * t^2 * x^3 +
  12 * t^2 * x +
  24 * t * x^2 -
  6 * t +
  6 * x^3 -
  9 * x

def jet3 (x t : ℝ) :=
  45 * t^3 * x^3 -
  60 * t^3 * x +
  36 * t^2 * x^4 -
  243 * t^2 * x^2 +
  36 * t^2 -
  180 * t * x^3 +
  135 * t * x -
  24 * x^4 +
  72 * x^2 -
  9

def jet4 (x t : ℝ) :=
  45 * t^4 * x^5 -
  540 * t^4 * x^3 +
  360 * t^4 * x -
  1080 * t^3 * x^4 +
  2460 * t^3 * x^2 -
  240 * t^3 -
  360 * t^2 * x^5 +
  3690 * t^2 * x^3 -
  1620 * t^2 * x +
  1440 * t * x^4 -
  2160 * t * x^2 +
  180 * t +
  120 * x^5 -
  600 * x^3 +
  225 * x

theorem pair2 (x y t : ℝ) :
    jet1 x t * (1) * jet2 y (-t) * (1+x^2)^1 +
      jet2 x t * jet1 y (-t) * (1+y^2)^1 =
      3*(x+y)*minor2 (x-y) (x*y) t := by
  unfold jet1 jet2 minor2
  ring

theorem pair3 (x y t : ℝ) :
    jet1 x t * (-1) * jet3 y (-t) * (1+x^2)^2 +
      jet3 x t * jet1 y (-t) * (1+y^2)^2 =
      3*(x+y)*minor3 (x-y) (x*y) t := by
  unfold jet1 jet3 minor3
  ring

theorem scalesmall (x y : ℝ) :
    small (y^2) (x*y) =
    high (x-y) (x*y) * y^8 := by
  unfold small high
  ring

theorem scalewide (x y t : ℝ) :
    wide (y^2) (x*y) (y*t) =
    minor2 (x-y) (x*y) t * y^4 := by
  unfold wide minor2
  ring

theorem scalemiddle (x y t : ℝ) :
    middle (y^2) (x*y) (y*t) =
    minor3 (x-y) (x*y) t * y^7 := by
  unfold middle minor3
  ring

end Gravity.Jets

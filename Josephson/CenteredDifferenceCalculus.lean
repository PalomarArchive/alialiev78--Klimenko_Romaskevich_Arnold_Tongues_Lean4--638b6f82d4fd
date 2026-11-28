module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Josephson.BiasDerivative
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! Cubic cancellation for centered differences about a fixed real parameter. -/

@[expose] public section

open Asymptotics Filter Real
open scoped Topology

namespace Josephson

/-- The cosine linearization error is bounded by the squared increment. -/
theorem abs_cos_add_sub_cos_add_sin_mul_le (x u : ℝ) :
    |cos (x + u) - cos x + sin x * u| ≤ |u| ^ 2 := by
  simpa only [add_sub_cancel_left] using abs_cos_taylor x (x + u)

/-- The difference of two cosine linearization errors is cubic when the two
increments have a quadratic sum and a linear difference. -/
theorem abs_cos_add_sub_cos_add_add_sin_mul_le (x u v : ℝ) :
    |cos (x + u) - cos (x + v) + sin x * (u - v)| ≤
      |u + v| * |u - v| + |u - v| ^ 3 := by
  let m := (u + v) / 2
  let d := (u - v) / 2
  have hdecomp : cos (x + u) - cos (x + v) + sin x * (u - v) =
      2 * (sin x - sin (x + m)) * sin d + 2 * sin x * (d - sin d) := by
    rw [cos_sub_cos, show (x + u + (x + v)) / 2 = x + m by unfold m; ring,
      show (x + u - (x + v)) / 2 = d by unfold d; ring]
    have hd : 2 * d = u - v := by unfold d; ring
    rw [← hd]
    ring
  have hsin : |sin x - sin (x + m)| ≤ |m| := by
    simpa only [show x - (x + m) = -m by ring, abs_neg] using abs_sin_sub_sin_le x (x + m)
  have hfirst : |2 * (sin x - sin (x + m)) * sin d| ≤ 2 * |m| * |d| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsin (by norm_num))
      (abs_sin_le_abs (x := d)) (abs_nonneg _) (by positivity)
  have hsecond : |2 * sin x * (d - sin d)| ≤ 2 * 1 * (|d| ^ 3 / 6) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one x) (by norm_num))
      (abs_sub_sin_le d) (abs_nonneg _) (by positivity)
  rw [hdecomp]
  calc
    _ ≤ 2 * |m| * |d| + 2 * 1 * (|d| ^ 3 / 6) :=
      (abs_add_le _ _).trans (add_le_add hfirst hsecond)
    _ ≤ _ := by
      simp only [m, d, abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
      nlinarith only [mul_nonneg (abs_nonneg (u + v)) (abs_nonneg (u - v)),
        pow_nonneg (abs_nonneg (u - v)) 3]

/-- A cubic error for a centered difference identifies its linear coefficient
with the derivative at the center. -/
theorem deriv_eq_of_centered_difference_cubic {F : ℝ → ℝ} {b d m C : ℝ}
    (hF : HasDerivAt F d b) (hC : 0 ≤ C)
    (herr : ∀ h : ℝ, |F (b + h) - F (b - h) - 2 * h * m| ≤ C * |h| ^ 3) : d = m := by
  let G (h : ℝ) := F (b + h) - F (b - h)
  have hplus : HasDerivAt (fun h : ℝ ↦ b + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add b
  have hminus : HasDerivAt (fun h : ℝ ↦ b - h) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub b
  have hd : HasDerivAt G (2 * d) 0 := by
    have hp := hF.comp_of_eq 0 hplus (by simp)
    have hn := hF.comp_of_eq 0 hminus (by simp)
    have ht := hp.sub hn
    convert ht using 1 <;> first | rfl | ring
  have ho : (fun h : ℝ ↦ G h - h * (2 * m)) =O[𝓝 0] fun h ↦ h ^ 3 := by
    refine IsBigO.of_bound |C| (Eventually.of_forall fun h ↦ ?_)
    simpa only [G, Real.norm_eq_abs, abs_pow, abs_of_nonneg hC,
      show h * (2 * m) = 2 * h * m by ring] using herr h
  have hm : HasDerivAt G (2 * m) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hr := ho.trans_isLittleO (isLittleO_pow_id (𝕜 := ℝ) (by norm_num : (1 : ℕ) < 3))
    simpa only [G, zero_add, add_zero, sub_zero, sub_self, smul_eq_mul] using hr
  linarith only [hd.unique hm]

end Josephson

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Derivative control from a decay bound and a uniform centered difference. -/

@[expose] public section

open Filter Function Real
open scoped Topology

namespace Josephson

private theorem log_div_shift_le {z h : ℝ} (hz : 2 ≤ z) (hh : |h| ≤ 1) :
    (1 + log (z + h)) / (z + h) ≤ 4 * ((1 + log z) / z) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  have hz₀ : 0 < z := by linarith only [hz]
  have hzh₀ : 0 < z + h := by linarith only [hz, hl]
  have hlog₀ : 0 ≤ log z := log_nonneg (by linarith only [hz])
  have hlog := log_le_log hzh₀ (show z + h ≤ 2 * z by linarith only [hz, hu])
  rw [log_mul two_ne_zero hz₀.ne'] at hlog
  have hlog₂ := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hnum : 1 + log (z + h) ≤ 2 * (1 + log z) := by
    linarith only [hlog, hlog₂, hlog₀]
  calc
    _ ≤ (2 * (1 + log z)) / (z + h) := div_le_div_of_nonneg_right hnum hzh₀.le
    _ ≤ (2 * (1 + log z)) / (z / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hz, hl])
    _ = _ := by ring

/-- If a function is bounded by `K * (1 + log z) / z` near infinity and its
central differences have a uniform cubic remainder, its derivative on the
square-root scale is bounded by a logarithmic-over-sixth-root error. -/
theorem eventually_abs_sqrt_mul_deriv_le_of_centered_difference {F : ℝ → ℝ} {K C Z : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hbound : ∀ z ≥ Z, |F z| ≤ K * ((1 + log z) / z))
    (hcenter : ∀ z h : ℝ, |F (z + h) - F (z - h) - 2 * h * deriv F z| ≤ C * |h| ^ 3) :
    ∀ᶠ z : ℝ in atTop, |√z * deriv F z| ≤ (4 * K + C / 2) * ((1 + log z) / z ^ (1 / 6 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (max 2 (Z + 1))] with z hz
  have hz₂ : 2 ≤ z := (le_max_left _ _).trans hz
  have hz₀ : 0 < z := by linarith only [hz₂]
  have hzZ : Z + 1 ≤ z := (le_max_right _ _).trans hz
  let s := z ^ (1 / 6 : ℝ)
  let h := (s ^ 2)⁻¹
  let u := 1 + log z
  have hs₁ : 1 ≤ s := one_le_rpow (by linarith only [hz₂]) (by norm_num)
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs₁)
  have hhabs : |h| ≤ 1 := by rw [abs_of_pos hh]; exact hh₁
  have hsix : s ^ 6 = z := by
    dsimp only [s]
    rw [← rpow_mul_natCast hz₀.le _ 6]
    norm_num
  have hsqrt : √z = s ^ 3 := by
    dsimp only [s]
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hz₀.le _ 3]
    norm_num
  have hplus : |F (z + h)| ≤ 4 * K * (u / z) := by
    exact (hbound _ (by linarith only [hzZ, hh])).trans
      ((mul_le_mul_of_nonneg_left (log_div_shift_le hz₂ hhabs) hK).trans_eq (by unfold u; ring))
  have hminus : |F (z - h)| ≤ 4 * K * (u / z) := by
    rw [sub_eq_add_neg]
    have hshift := log_div_shift_le (h := -h) hz₂ (by simpa only [abs_neg] using hhabs)
    exact (hbound _ (by linarith only [hzZ, hh₁])).trans
      ((mul_le_mul_of_nonneg_left hshift hK).trans_eq (by unfold u; ring))
  have hrem : |F (z + h) - F (z - h) - 2 * h * deriv F z| ≤ C * h ^ 3 := by
    simpa only [abs_of_pos hh] using hcenter z h
  have habs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsplit : 2 * h * deriv F z = (F (z + h) - F (z - h)) -
      (F (z + h) - F (z - h) - 2 * h * deriv F z) := by ring
  have hscaled : (2 * h) * |deriv F z| ≤ 8 * K * (u / z) + C * h ^ 3 := by
    calc
      _ = |2 * h * deriv F z| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
      _ ≤ |F (z + h) - F (z - h)| + |F (z + h) - F (z - h) - 2 * h * deriv F z| :=
        (congrArg abs hsplit).le.trans (habs _ _)
      _ ≤ (|F (z + h)| + |F (z - h)|) + C * h ^ 3 := add_le_add (habs _ _) hrem
      _ ≤ _ := by linarith only [hplus, hminus]
  have hlog : 0 ≤ log z := log_nonneg (by linarith only [hz₂])
  change |√z * deriv F z| ≤ (4 * K + C / 2) * (u / s)
  calc
    _ = (√z / (2 * h)) * ((2 * h) * |deriv F z|) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      field_simp [hh.ne']
    _ ≤ (√z / (2 * h)) * (8 * K * (u / z) + C * h ^ 3) :=
      mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (4 * K * u + C / 2) / s := by
      rw [hsqrt, ← hsix]
      dsimp only [h]
      field_simp [hs.ne']
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hs.le
      dsimp only [u]
      nlinarith only [mul_nonneg hC hlog]

/-- A uniformly cubic symmetric difference transfers logarithmic-over-linear
decay of a function to a vanishing square-root-scaled derivative. -/
theorem tendsto_sqrt_mul_deriv_of_centered_difference {F : ℝ → ℝ} {K C Z : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hbound : ∀ z ≥ Z, |F z| ≤ K * ((1 + log z) / z))
    (hcenter : ∀ z h : ℝ, |F (z + h) - F (z - h) - 2 * h * deriv F z| ≤ C * |h| ^ 3) :
    Tendsto (fun z : ℝ ↦ √z * deriv F z) atTop (𝓝 0) := by
  have hinv : Tendsto (fun z : ℝ ↦ 1 / z ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : 0 < (1 / 6 : ℝ)))
  have hlog : Tendsto (fun z : ℝ ↦ log z / z ^ (1 / 6 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 6) (by norm_num)).tendsto_div_nhds_zero
  have hrate : Tendsto (fun z : ℝ ↦ (1 + log z) / z ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hinv.add hlog
  have hupper := hrate.const_mul (4 * K + C / 2)
  rw [mul_zero] at hupper
  exact squeeze_zero_norm'
    ((eventually_abs_sqrt_mul_deriv_le_of_centered_difference hK hC hbound hcenter).mono
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hz)) hupper

end Josephson

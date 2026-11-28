module

public import Josephson.AsymmetricForcing
public import Josephson.GeneralizedForcing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! A cosine forcing with a slowly oscillating multiplier near its zeros. -/

@[expose] public section

open Function Real Set intervalIntegral
open scoped Interval NNReal

namespace Josephson

/-- The multiplier in the response oscillates at the scale `log (1 + |log (|u|)|)`. -/
noncomputable def slowOscillatingResponse (u : ℝ) : ℝ :=
  u * (1 + (1 / 4) * sin (log (1 + |log (|u|)|)))

/-- The slow response applied to the usual cosine forcing. -/
noncomputable def slowOscillatingForcing (t : ℝ) : ℝ := slowOscillatingResponse (cos t)

theorem slowOscillatingForcing_apply (t : ℝ) :
    slowOscillatingForcing t = slowOscillatingResponse (cos t) := rfl

theorem slowOscillatingResponse_odd (u : ℝ) :
    slowOscillatingResponse (-u) = -slowOscillatingResponse u := by
  simp [slowOscillatingResponse]

private theorem slow_factor_bounds (x : ℝ) :
    (3 / 4 : ℝ) ≤ 1 + (1 / 4) * sin x ∧ 1 + (1 / 4) * sin x ≤ 5 / 4 :=
  ⟨by linarith only [neg_one_le_sin x], by linarith only [sin_le_one x]⟩

theorem slowOscillatingResponse_bounds (u : ℝ) :
    (3 / 4 : ℝ) * |u| ≤ |slowOscillatingResponse u| ∧
      |slowOscillatingResponse u| ≤ (5 / 4 : ℝ) * |u| := by
  obtain ⟨h₁, h₂⟩ := slow_factor_bounds (log (1 + |log (|u|)|))
  rw [slowOscillatingResponse, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans h₁)]
  constructor
  · rw [mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg u)
  · rw [mul_comm (5 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg u)

theorem slowOscillatingResponse_lower_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    (3 / 4 : ℝ) * u ≤ slowOscillatingResponse u := by
  rw [slowOscillatingResponse, mul_comm (3 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (slow_factor_bounds _).1 hu

private theorem mul_abs_log_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * |log y - log x| ≤ y - x := by
  have hy := hx.trans_le hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hx hxy)), ← log_div hy.ne' hx.ne']
  calc
    _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    _ = y - x := by field_simp

private theorem abs_log_one_add_abs_sub_le (x y : ℝ) :
    |log (1 + |y|) - log (1 + |x|)| ≤ |y - x| := by
  wlog hxy : |x| ≤ |y| generalizing x y
  · rw [abs_sub_comm (log (1 + |y|)), abs_sub_comm y]
    exact this y x (le_of_not_ge hxy)
  calc
    _ ≤ (1 + |x|) * |log (1 + |y|) - log (1 + |x|)| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith only [abs_nonneg x])
    _ ≤ (1 + |y|) - (1 + |x|) :=
      mul_abs_log_sub_le (by positivity) (by linarith only [hxy])
    _ = |y| - |x| := by ring
    _ ≤ |y - x| := abs_sub_abs_le_abs_sub _ _

private theorem slow_response_positive_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |slowOscillatingResponse x - slowOscillatingResponse y| ≤ 2 * |x - y| := by
  have hy := hx.trans_le hxy
  let q : ℝ → ℝ := fun t ↦ log (1 + |log (|t|)|)
  let m : ℝ → ℝ := fun t ↦ 1 + (1 / 4) * sin (q t)
  have hm (t : ℝ) : |m t| ≤ 5 / 4 := by
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans (slow_factor_bounds (q t)).1)]
    exact (slow_factor_bounds (q t)).2
  have hdiff : |m y - m x| ≤ (1 / 4) * |log y - log x| := by
    have hd : m y - m x = (1 / 4) * (sin (q y) - sin (q x)) := by dsimp [m]; ring
    rw [hd, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hq : |q y - q x| ≤ |log y - log x| := by
      simpa only [q, abs_of_pos hx, abs_of_pos hy] using abs_log_one_add_abs_sub_le (log x) (log y)
    exact mul_le_mul_of_nonneg_left ((abs_sin_sub_sin_le _ _).trans hq) (by norm_num)
  rw [abs_sub_comm (slowOscillatingResponse x), abs_sub_comm x,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  calc
    |slowOscillatingResponse y - slowOscillatingResponse x| =
        |(y - x) * m y + x * (m y - m x)| := by
      change |y * m y - x * m x| = _
      ring_nf
    _ ≤ |(y - x) * m y| + |x * (m y - m x)| := abs_add_le _ _
    _ ≤ (y - x) * (5 / 4) + x * ((1 / 4) * |log y - log x|) := by
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_pos hx]
      exact add_le_add (mul_le_mul_of_nonneg_left (hm y) (sub_nonneg.mpr hxy))
        (mul_le_mul_of_nonneg_left hdiff hx.le)
    _ = (y - x) * (5 / 4) + (1 / 4) * (x * |log y - log x|) := by ring
    _ ≤ 2 * (y - x) := by linarith only [mul_abs_log_sub_le hx hxy, hxy]

theorem slowOscillatingResponse_lipschitz : LipschitzWith 2 slowOscillatingResponse := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (slowOscillatingResponse x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  by_cases hx : 0 < x
  · exact slow_response_positive_diff hx hxy
  by_cases hy : y < 0
  · simpa only [slowOscillatingResponse_odd, neg_sub_neg] using
      slow_response_positive_diff (neg_pos.mpr hy) (neg_le_neg hxy)
  have hx₀ := le_of_not_gt hx
  have hy₀ := le_of_not_gt hy
  have h := (slowOscillatingResponse_bounds x).2
  have h' := (slowOscillatingResponse_bounds y).2
  have htri : |slowOscillatingResponse x - slowOscillatingResponse y| ≤
      |slowOscillatingResponse x| + |slowOscillatingResponse y| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (slowOscillatingResponse x) (-slowOscillatingResponse y)
  rw [abs_of_nonpos hx₀] at h
  rw [abs_of_nonneg hy₀] at h'
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith only [h, h', htri, hx₀, hy₀]

theorem slowOscillatingForcing_even (t : ℝ) :
    slowOscillatingForcing (-t) = slowOscillatingForcing t := by
  simp only [slowOscillatingForcing, cos_neg]

theorem slowOscillatingForcing_periodic : Periodic slowOscillatingForcing period := by
  intro t
  simp [slowOscillatingForcing, period]

theorem slowOscillatingForcing_lipschitz : LipschitzWith 2 slowOscillatingForcing := by
  simpa only [mul_one, Function.comp_def, ← slowOscillatingForcing_apply] using
    slowOscillatingResponse_lipschitz.comp Real.lipschitzWith_cos

theorem slowOscillatingForcing_bound (t : ℝ) : |slowOscillatingForcing t| ≤ 5 / 4 := by
  rw [slowOscillatingForcing_apply]
  exact (slowOscillatingResponse_bounds (cos t)).2.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one t)
      (by norm_num : (0 : ℝ) ≤ 5 / 4))

theorem slowOscillatingForcing_sublevel : ForcingSublevelBound slowOscillatingForcing 4 12 := by
  apply forcingSublevelBound_of_cosine_lower
  intro t
  rw [slowOscillatingForcing_apply]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4) (abs_nonneg _)).trans
    (slowOscillatingResponse_bounds (cos t)).1

theorem slowOscillatingForcing_antiperiodic (t : ℝ) :
    slowOscillatingForcing (t + π) = -slowOscillatingForcing t := by
  simp only [slowOscillatingForcing_apply, cos_add_pi, slowOscillatingResponse_odd]

theorem slowOscillatingForcing_mean_zero :
    (∫ t in (0 : ℝ)..period, slowOscillatingForcing t) = 0 := by
  have hc := slowOscillatingForcing_lipschitz.continuous
  have hshift : (fun t ↦ slowOscillatingForcing (t + π)) = fun t ↦ -slowOscillatingForcing t :=
    funext slowOscillatingForcing_antiperiodic
  have hi := integral_comp_add_right (a := (0 : ℝ)) (b := π) slowOscillatingForcing π
  rw [hshift, zero_add, show π + π = period by unfold period; ring, integral_neg] at hi
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π period), ← hi, add_neg_cancel]

theorem slowOscillatingForcing_zero : slowOscillatingForcing (π / 2) = 0 := by
  simp only [slowOscillatingForcing_apply, cos_pi_div_two, slowOscillatingResponse, zero_mul]

theorem slowOscillatingForcing_center_left (u : ℝ) :
    slowOscillatingForcing (π / 2 - u) = slowOscillatingResponse (sin u) := by
  rw [slowOscillatingForcing_apply, ← sin_pi_div_two_sub, sub_sub_cancel]

theorem slowOscillatingForcing_center_right (u : ℝ) :
    slowOscillatingForcing (π / 2 + u) = -slowOscillatingResponse (sin u) := by
  rw [slowOscillatingForcing_apply, add_comm, cos_add_pi_div_two, slowOscillatingResponse_odd]

theorem slowOscillatingForcing_primitive_center_lower :
    (3 / 4 : ℝ) ≤ responsePrimitive slowOscillatingForcing (π / 2) := by
  have hpi : 0 ≤ π / 2 := by positivity
  have hc := slowOscillatingForcing_lipschitz.continuous
  have h := integral_mono_on (μ := MeasureTheory.volume) hpi
    ((continuous_cos.const_mul (3 / 4 : ℝ)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)
    (fun t ht ↦ slowOscillatingResponse_lower_of_nonneg
      (cos_nonneg_of_mem_Icc ⟨(by linarith only [hpi, ht.1]), ht.2⟩))
  rw [integral_const_mul, integral_cos, sin_pi_div_two, sin_zero, sub_zero, mul_one] at h
  exact h

/-- The forcing has a uniform linear lower bound on both sides of the central zero. -/
theorem slowOscillatingForcing_center_size {u : ℝ} (hu : 0 ≤ u) (huπ : u ≤ π / 2) :
    (1 / 4 : ℝ) * u ≤ |slowOscillatingForcing (π / 2 - u)| ∧
      (1 / 4 : ℝ) * u ≤ |slowOscillatingForcing (π / 2 + u)| := by
  have hsin := mul_le_sin hu huπ
  have hu' : (1 / 2 : ℝ) * u ≤ sin u :=
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])) hu).trans hsin
  have h := (slowOscillatingResponse_bounds (sin u)).1
  rw [abs_of_nonneg ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hu).trans hu')] at h
  rw [slowOscillatingForcing_center_left, slowOscillatingForcing_center_right, abs_neg]
  have hh : (1 / 4 : ℝ) * u ≤ |slowOscillatingResponse (sin u)| := by linarith only [h, hu', hu]
  exact ⟨hh, hh⟩

end Josephson

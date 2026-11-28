module

public import Josephson.Oscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Cancellation over a period

The regularizer has zero mean when the constant drift is zero. Its mean
changes by only `O(1/z)` when the drift is bounded by `√z`. Keeping this
signed mean is important for a bound uniform in the damping parameter.
-/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval

namespace Josephson

theorem continuous_regularizer {p z : ℝ} (hz : 0 < z) : Continuous (regularizer p z) :=
  continuous_iff_continuousAt.mpr fun t ↦ (regularizer_hasDerivAt hz t).continuousAt

theorem abs_sub_le_abs_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

private theorem regularizer_mean_zero {z : ℝ} (hz : 0 < z) :
    (∫ t in (0 : ℝ)..period, regularizer 0 z t) = 0 := by
  let w := regularizer 0 z
  have hw : Continuous w := continuous_regularizer hz
  have heq : (fun t ↦ w (t + π)) = fun t ↦ -w t := by
    funext t
    simp [w, regularizer, phaseSlope, mul_neg, neg_div]
  have h := integral_comp_add_right (a := (0 : ℝ)) (b := π) w π
  rw [heq, integral_neg, zero_add, show π + π = period by unfold period; ring] at h
  change (∫ t in (0 : ℝ)..period, w t) = 0
  rw [← integral_add_adjacent_intervals (hw.intervalIntegrable 0 π)
    (hw.intervalIntegrable π period), ← h, add_neg_cancel]

private theorem regularizer_difference {p z : ℝ} (hz : 0 < z) (hp : |p| ≤ √z)
    (t : ℝ) : |regularizer p z t - regularizer 0 z t| ≤
      (2 * |p| / z) * peakKernel z t := by
  let d := phaseSlope p z t
  let v := z * cos t
  let s := √z
  let A := d ^ 2 + z
  let B := v ^ 2 + z
  have hds : d = p + v := rfl
  have hv : v = d - p := by rw [hds]; ring
  have hs : 0 < s := sqrt_pos.2 hz
  have hz' := sq_sqrt hz.le
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hbound : |z - d * v| ≤ 2 * A := by
    have hvb : |v| ≤ |d| + s := by
      rw [hv]
      exact (abs_sub_le_abs_add d p).trans (add_le_add_right hp _)
    have hadd := mul_le_mul_of_nonneg_left hvb (abs_nonneg d)
    have hsq := sq_nonneg (|d| - s)
    have ha := (abs_sub_le_abs_add z (d * v)).trans_eq
      (by rw [abs_of_pos hz, abs_mul])
    dsimp [A]
    nlinarith only [ha, hadd, hsq, sq_abs d, hz', show s ^ 2 = z from hz',
      sq_nonneg d, hz]
  have hid : regularizer p z t - regularizer 0 z t =
      p * (z - d * v) / (A * B) := by
    change d / A - (0 + v) / ((0 + v) ^ 2 + z) = _
    rw [zero_add]
    change d / A - v / B = _
    field_simp
    dsimp [A, B]
    rw [hds]
    ring
  have hkernel : peakKernel z t = z / B := by
    unfold peakKernel B v
    field_simp
    ring
  rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos hA hB), hkernel]
  calc
    _ ≤ |p| * (2 * A) / (A * B) := by gcongr
    _ = _ := by field_simp

theorem abs_integral_regularizer {p z : ℝ} (hz : 0 < z) (hp : |p| ≤ √z) :
    |∫ t in (0 : ℝ)..period, regularizer p z t| ≤ 32 / z := by
  have hT : period ∈ Icc 0 period := ⟨by unfold period; positivity, le_rfl⟩
  have hc := continuous_regularizer (p := p) hz
  have h₀ := continuous_regularizer (p := 0) hz
  have hk := ((continuous_peakKernel hz.le).const_mul (2 * |p| / z)).intervalIntegrable
    (μ := MeasureTheory.volume)
    (0 : ℝ) period
  have hI := abs_integral_le_of_pointwise hT.1 hk fun t _ ↦ regularizer_difference hz hp t
  rw [integral_sub (hc.intervalIntegrable _ _) (h₀.intervalIntegrable _ _),
    regularizer_mean_zero hz, sub_zero, integral_const_mul] at hI
  calc
    _ ≤ (2 * |p| / z) * (16 / √z) :=
      hI.trans (mul_le_mul_of_nonneg_left (integral_peakKernel hz hT) (by positivity))
    _ ≤ (2 * √z / z) * (16 / √z) := by gcongr
    _ = _ := by field_simp; norm_num

/-- The bound on the absolute integral of the regularizer, used for
the parts of the phase derivative which are already small. -/
theorem abs_integral_regularizer_mul {p z V : ℝ} (hz : 4 ≤ z) (hp : |p| ≤ √z)
    {u : ℝ → ℝ} (hV : 0 ≤ V) (hu : ∀ t ∈ Icc 0 period, |u t| ≤ V) :
    |∫ t in (0 : ℝ)..period, regularizer p z t * u t| ≤ 48 * V / √z := by
  have hz₀ : 0 < z := by linarith
  have hs : 0 < √z := sqrt_pos.2 hz₀
  have hT : period ∈ Icc 0 period := ⟨by unfold period; positivity, le_rfl⟩
  have hI := abs_integral_le_of_pointwise hT.1
    (((continuous_logKernel hz₀).const_mul (3 * V)).intervalIntegrable _ _)
    (f := fun t ↦ regularizer p z t * u t) fun t ht ↦ by
      rw [abs_mul]
      rw [show 3 * V * logKernel z t = (3 * logKernel z t) * V by ring]
      exact mul_le_mul (regularizer_bounds hz₀ hp t).2.1 (hu t ht)
        (abs_nonneg _) (by have := logKernel_nonneg hz₀.le t; positivity)
  rw [integral_const_mul] at hI
  calc
    _ ≤ (3 * V) * ((8 / z) * log z) :=
      hI.trans (mul_le_mul_of_nonneg_left (integral_logKernel hz hT) (by positivity))
    _ ≤ (3 * V) * ((8 / z) * (2 * √z)) := by gcongr; exact log_le_two_sqrt hz₀
    _ = _ := by
      have hs' := sq_sqrt hz₀.le
      field_simp
      nlinarith only [congrArg (fun r : ℝ ↦ V * r) hs']

private theorem abs_integral_regularizer_cos_double {p z c : ℝ}
    (hz : 4 ≤ z) (hp : |p| ≤ √z) :
    |∫ t in (0 : ℝ)..period, regularizer p z t * cos (2 * (c + p * t + z * sin t))|
      ≤ 148 / z := by
  have hz₀ : 0 < z := by linarith
  have hs : 0 < √z := sqrt_pos.2 hz₀
  have hsz := sq_sqrt hz₀.le
  have hT : period ∈ Icc 0 period := ⟨by unfold period; positivity, le_rfl⟩
  let θ : ℝ → ℝ := fun t ↦ c + p * t + z * sin t
  let F : ℝ → ℝ := fun t ↦ sin (2 * θ t) / 2
  have hθ (t : ℝ) : HasDerivAt θ (phaseSlope p z t) t := by
    convert (((hasDerivAt_id t).const_mul p).const_add c).add
      ((hasDerivAt_sin t).const_mul z) using 1
    · rfl
    · simp [phaseSlope]
  have hF (t : ℝ) : HasDerivAt F (phaseSlope p z t * cos (2 * θ t)) t := by
    convert (((hθ t).const_mul 2).sin).div_const 2 using 1
    ring
  have hFb (t : ℝ) : |F t| ≤ 1 := by
    have h := abs_sin_le_one (2 * θ t)
    dsimp [F]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hosc := weighted_oscillation hz hp hT (M := 1 / √z) (U := 0) (by positivity) le_rfl
    (F := F) (f := fun t ↦ cos (2 * θ t)) (g := regularizer p z)
    (g' := regularizerDeriv p z) (u := fun _ ↦ 0)
    (fun t _ ↦ by simpa only [add_zero] using (hF t).hasDerivWithinAt)
    (fun t _ ↦ (regularizer_hasDerivAt hz₀ t).hasDerivWithinAt)
    (continuous_cos.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt))).continuousOn
    (continuous_regularizerDeriv hz₀).continuousOn continuousOn_const
    (fun t _ ↦ hFb t) (fun _ _ ↦ abs_cos_le_one _)
    (fun t _ ↦ (regularizer_bounds hz₀ hp t).1) (by simp)
  have herr := abs_integral_le_of_pointwise hT.1
    (((continuous_peakKernel hz₀.le).const_mul (3 / √z)).intervalIntegrable _ _)
    (f := fun t ↦ regularizer p z t * regularizerDeriv p z t * F t) fun t _ ↦ by
      obtain ⟨hr, _, hr', _⟩ := regularizer_bounds hz₀ hp t
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (1 / √z * (3 * peakKernel z t)) * 1 := by
          have hzK := peakKernel_nonneg hz₀.le t
          gcongr
          exact hFb t
        _ = _ := by ring
  rw [integral_const_mul] at herr
  have herr' : |∫ t in (0 : ℝ)..period, regularizer p z t * regularizerDeriv p z t * F t|
      ≤ 48 / z := by
    refine herr.trans ((mul_le_mul_of_nonneg_left (integral_peakKernel hz₀ hT)
      (by positivity : 0 ≤ 3 / √z)).trans_eq ?_)
    field_simp
    linarith
  have hosc' : |(∫ t in (0 : ℝ)..period, regularizer p z t * cos (2 * θ t)) +
    (∫ t in (0 : ℝ)..period, regularizer p z t * regularizerDeriv p z t * F t)|
      ≤ 100 / z := hosc.trans_eq (by simp only [mul_zero, add_zero]; field_simp; linarith)
  have hbound := (abs_sub_le_abs_add
    ((∫ t in (0 : ℝ)..period, regularizer p z t * cos (2 * θ t)) +
      (∫ t in (0 : ℝ)..period, regularizer p z t * regularizerDeriv p z t * F t))
    (∫ t in (0 : ℝ)..period, regularizer p z t * regularizerDeriv p z t * F t))
  rw [add_sub_cancel_right] at hbound
  exact hbound.trans ((add_le_add hosc' herr').trans_eq (by ring))

/-- The squared cosine contributes a signed mean at second order. -/
theorem abs_integral_regularizer_cos_sq {p z c : ℝ} (hz : 4 ≤ z) (hp : |p| ≤ √z) :
    |∫ t in (0 : ℝ)..period, regularizer p z t * (cos (c + p * t + z * sin t)) ^ 2|
      ≤ 90 / z := by
  have hz₀ : 0 < z := by linarith
  let θ : ℝ → ℝ := fun t ↦ c + p * t + z * sin t
  let w := regularizer p z
  have hθ : Continuous θ := (continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul continuous_sin)
  have hw : Continuous w := continuous_regularizer hz₀
  have hcos : Continuous (fun t ↦ w t * cos (2 * θ t)) :=
    hw.mul (continuous_cos.comp (hθ.const_mul 2))
  have heq : (∫ t in (0 : ℝ)..period, w t * cos (θ t) ^ 2) =
      (1 / 2) * ((∫ t in (0 : ℝ)..period, w t) +
        (∫ t in (0 : ℝ)..period, w t * cos (2 * θ t))) := by
    rw [← integral_add (hw.intervalIntegrable 0 period) (hcos.intervalIntegrable 0 period),
      ← integral_const_mul]
    apply integral_congr
    intro t _
    change w t * cos (θ t) ^ 2 = 1 / 2 * (w t + w t * cos (2 * θ t))
    rw [cos_two_mul]
    ring
  change |∫ t in (0 : ℝ)..period, w t * cos (θ t) ^ 2| ≤ _
  rw [heq, abs_mul, abs_of_pos (by norm_num : 0 < (1 : ℝ) / 2)]
  have ha := (abs_add_le (∫ t in (0 : ℝ)..period, w t)
    (∫ t in (0 : ℝ)..period, w t * cos (2 * θ t))).trans
    (add_le_add (abs_integral_regularizer hz₀ hp) (abs_integral_regularizer_cos_double hz hp))
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end Josephson

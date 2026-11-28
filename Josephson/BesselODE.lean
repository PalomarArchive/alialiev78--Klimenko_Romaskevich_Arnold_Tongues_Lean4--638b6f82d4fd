module

public import Josephson.Model
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Differential equation for the integer-order Bessel integral

The first two parameter derivatives follow by differentiation under the integral.
The Bessel differential equation follows by integrating a total time derivative
over the forcing period.
-/

@[expose] public section

open Filter MeasureTheory Real intervalIntegral
open scoped Topology Interval

namespace Josephson

private noncomputable def besselAngle (k : ℤ) (z t : ℝ) : ℝ :=
  (k : ℝ) * t - z * sin t

/-- The first parameter derivative of the integer-order Bessel integral. -/
noncomputable def besselJ_deriv (k : ℤ) (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, sin ((k : ℝ) * t - z * sin t) * sin t) / period

/-- The second parameter derivative of the integer-order Bessel integral. -/
noncomputable def besselJ_deriv2 (k : ℤ) (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, -(sin t) ^ 2 * cos ((k : ℝ) * t - z * sin t)) / period

private theorem continuous_besselAngle (k : ℤ) (z : ℝ) :
    Continuous (besselAngle k z) :=
  (continuous_const.mul continuous_id).sub (continuous_const.mul continuous_sin)

private theorem hasDerivAt_besselAngle_param (k : ℤ) (z t : ℝ) :
    HasDerivAt (fun w ↦ besselAngle k w t) (-sin t) z := by
  convert (hasDerivAt_const z ((k : ℝ) * t)).sub
     ((hasDerivAt_id z).mul_const (sin t)) using 1
  · rfl
  · ring

private theorem hasDerivAt_besselAngle_time (k : ℤ) (z t : ℝ) :
    HasDerivAt (besselAngle k z) ((k : ℝ) - z * cos t) t := by
  convert ((hasDerivAt_id t).const_mul (k : ℝ)).sub
    ((hasDerivAt_sin t).const_mul z) using 1
  · rfl
  · ring

private theorem hasDerivAt_bessel_integral {f g : ℝ → ℝ → ℝ} (z : ℝ)
    (hf : ∀ x, Continuous (f x)) (hg : Continuous (g z))
    (hd : ∀ x t, HasDerivAt (fun w ↦ f w t) (g x t) x)
    (hb : ∀ x t, ‖g x t‖ ≤ 1) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..period, f x t) (∫ t in (0 : ℝ)..period, g z t) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (bound := fun _ ↦ 1) (s := Set.univ)
    (Filter.univ_mem : Set.univ ∈ 𝓝 z)
    (Eventually.of_forall fun x ↦ (hf x).aestronglyMeasurable)
    ((hf z).intervalIntegrable _ _) hg.aestronglyMeasurable
    (Eventually.of_forall fun t _ x _ ↦ hb x t) (intervalIntegrable_const)
    (Eventually.of_forall fun t _ x _ ↦ hd x t)).2

theorem hasDerivAt_besselJ (k : ℤ) (z : ℝ) :
    HasDerivAt (besselJ k) (besselJ_deriv k z) z := by
  have h := hasDerivAt_bessel_integral
    (f := fun w t ↦ cos (besselAngle k w t))
    (g := fun w t ↦ sin (besselAngle k w t) * sin t)
    z (fun w ↦ continuous_cos.comp (continuous_besselAngle k w))
    ((continuous_sin.comp (continuous_besselAngle k z)).mul continuous_sin)
    (fun w t ↦ by
      convert (hasDerivAt_besselAngle_param k w t).cos using 1
      ring)
    (fun w t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ 1 * 1 := mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  change HasDerivAt
    (fun w ↦ (∫ t in (0 : ℝ)..period, cos (besselAngle k w t)) / period)
    ((∫ t in (0 : ℝ)..period, sin (besselAngle k z t) * sin t) / period) z
  exact h.div_const period

theorem hasDerivAt_besselJ_deriv (k : ℤ) (z : ℝ) :
    HasDerivAt (besselJ_deriv k) (besselJ_deriv2 k z) z := by
  have h := hasDerivAt_bessel_integral
    (f := fun w t ↦ sin (besselAngle k w t) * sin t)
    (g := fun w t ↦ -(sin t) ^ 2 * cos (besselAngle k w t))
    z (fun w ↦ (continuous_sin.comp (continuous_besselAngle k w)).mul continuous_sin)
    ((continuous_sin.pow 2).neg.mul (continuous_cos.comp (continuous_besselAngle k z)))
    (fun w t ↦ by
      convert ((hasDerivAt_besselAngle_param k w t).sin).mul_const (sin t) using 1
      ring)
    (fun w t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ 1 * 1 := mul_le_mul (sin_sq_le_one t) (abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  change HasDerivAt
    (fun w ↦ (∫ t in (0 : ℝ)..period, sin (besselAngle k w t) * sin t) / period)
    ((∫ t in (0 : ℝ)..period, -(sin t) ^ 2 * cos (besselAngle k z t)) / period) z
  exact h.div_const period

/-- The integral normalization of `besselJ` satisfies the Bessel equation
at every real argument, including zero in its polynomial form. -/
theorem besselJ_ode (k : ℤ) (z : ℝ) :
    z ^ 2 * besselJ_deriv2 k z + z * besselJ_deriv k z +
      (z ^ 2 - (k : ℝ) ^ 2) * besselJ k z = 0 := by
  let f₀ : ℝ → ℝ := fun t ↦ cos (besselAngle k z t)
  let f₁ : ℝ → ℝ := fun t ↦ sin (besselAngle k z t) * sin t
  let f₂ : ℝ → ℝ := fun t ↦ -(sin t) ^ 2 * cos (besselAngle k z t)
  let d : ℝ → ℝ := fun t ↦
    (z ^ 2 * cos t ^ 2 - (k : ℝ) ^ 2) * cos (besselAngle k z t) +
      z * sin t * sin (besselAngle k z t)
  let G : ℝ → ℝ := fun t ↦ -((k : ℝ) + z * cos t) * sin (besselAngle k z t)
  have hG (t : ℝ) : HasDerivAt G (d t) t := by
    have hcoef : HasDerivAt (fun w ↦ -((k : ℝ) + z * cos w)) (z * sin t) t := by
      convert (((hasDerivAt_cos t).const_mul z).const_add (k : ℝ)).neg using 1
      ring
    convert hcoef.mul (hasDerivAt_besselAngle_time k z t).sin using 1
    dsimp [d]
    ring
  have hc : Continuous d :=
    (((continuous_cos.pow 2).const_mul (z ^ 2)).sub continuous_const).mul
      (continuous_cos.comp (continuous_besselAngle k z)) |>.add
      ((continuous_sin.const_mul z).mul (continuous_sin.comp (continuous_besselAngle k z)))
  have hzero : (∫ t in (0 : ℝ)..period, d t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG t) (hc.intervalIntegrable _ _)]
    have hT : sin (besselAngle k z period) = 0 := by
      have hangle : besselAngle k z period = ((2 * k : ℤ) : ℝ) * π := by
        simp only [besselAngle, period, sin_two_pi, mul_zero, sub_zero, Int.cast_mul, Int.cast_ofNat]
        ring
      rw [hangle, sin_int_mul_pi]
    have h₀ : sin (besselAngle k z 0) = 0 := by simp [besselAngle]
    simp [G, hT, h₀]
  have hf₀ : Continuous f₀ := continuous_cos.comp (continuous_besselAngle k z)
  have hf₁ : Continuous f₁ := (continuous_sin.comp (continuous_besselAngle k z)).mul continuous_sin
  have hf₂ : Continuous f₂ := (continuous_sin.pow 2).neg.mul hf₀
  have hsum : (∫ t in (0 : ℝ)..period, d t) =
      z ^ 2 * (∫ t in (0 : ℝ)..period, f₂ t) + z * (∫ t in (0 : ℝ)..period, f₁ t) +
        (z ^ 2 - (k : ℝ) ^ 2) * (∫ t in (0 : ℝ)..period, f₀ t) := by
    calc
      _ = ∫ t in (0 : ℝ)..period,
          (z ^ 2 * f₂ t + z * f₁ t) + (z ^ 2 - (k : ℝ) ^ 2) * f₀ t := by
        apply integral_congr
        intro t _
        dsimp only [d, f₀, f₁, f₂]
        linear_combination (z ^ 2 * cos (besselAngle k z t)) * (cos_sq_add_sin_sq t)
      _ = _ := by
        have hi₂ := (hf₂.const_mul (z ^ 2)).intervalIntegrable (μ := volume) 0 period
        have hi₁ := (hf₁.const_mul z).intervalIntegrable (μ := volume) 0 period
        have hi₀ := (hf₀.const_mul (z ^ 2 - (k : ℝ) ^ 2)).intervalIntegrable (μ := volume) 0 period
        rw [integral_add (hi₂.add hi₁) hi₀, integral_add hi₂ hi₁]
        simp only [intervalIntegral.integral_const_mul]
  change z ^ 2 * ((∫ t in (0 : ℝ)..period, f₂ t) / period) +
    z * ((∫ t in (0 : ℝ)..period, f₁ t) / period) +
    (z ^ 2 - (k : ℝ) ^ 2) * ((∫ t in (0 : ℝ)..period, f₀ t) / period) = 0
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc, ← add_div,
    ← hsum, hzero, zero_div]

theorem besselJ_neg_order_neg (k : ℤ) (z : ℝ) : besselJ (-k) (-z) = besselJ k z := by
  unfold besselJ
  congr 1
  apply integral_congr
  intro t _
  dsimp only
  rw [Int.cast_neg, show (-(k : ℝ)) * t - (-z) * sin t = -((k : ℝ) * t - z * sin t) by ring,
    cos_neg]

/-- Reflection of the argument contributes the integer-order parity sign. -/
theorem besselJ_neg_arg (k : ℤ) (z : ℝ) : besselJ k (-z) = (-1 : ℝ) ^ k * besselJ k z := by
  let f : ℝ → ℝ := fun t ↦ cos (besselAngle k z t)
  let g : ℝ → ℝ := fun t ↦ cos (besselAngle k (-z) t)
  have hg : Continuous g := continuous_cos.comp (continuous_besselAngle k (-z))
  have hπ : (fun t ↦ g (t + π)) = fun t ↦ (-1 : ℝ) ^ k * f t := by
    funext t
    change cos (besselAngle k (-z) (t + π)) = _
    have hphase : besselAngle k (-z) (t + π) = besselAngle k z t + (k : ℝ) * π := by
      simp only [besselAngle, sin_add_pi]
      ring
    simp only [f, hphase, cos_add_int_mul_pi]
  have hT : (fun t ↦ g (t + period)) = g := by
    funext t
    change cos (besselAngle k (-z) (t + period)) = cos (besselAngle k (-z) t)
    have hphase : besselAngle k (-z) (t + period) =
        besselAngle k (-z) t + (k : ℝ) * (2 * π) := by
      simp only [besselAngle, period, sin_add_two_pi, mul_add]
      ring
    rw [hphase, cos_add_int_mul_two_pi]
  have hs := integral_comp_add_right (a := (0 : ℝ)) (b := π) g period
  rw [hT, zero_add] at hs
  have htranslate :
      (∫ t in (0 : ℝ)..period, g (t + π)) = ∫ t in (0 : ℝ)..period, g t := by
    rw [integral_comp_add_right g π, zero_add,
      show period + π = π + period by ring,
      ← integral_add_adjacent_intervals (hg.intervalIntegrable π period)
        (hg.intervalIntegrable period (π + period)),
      ← hs, add_comm,
      integral_add_adjacent_intervals (hg.intervalIntegrable 0 π) (hg.intervalIntegrable π period)]
  rw [hπ, intervalIntegral.integral_const_mul] at htranslate
  change (∫ t in (0 : ℝ)..period, g t) / period =
    (-1 : ℝ) ^ k * ((∫ t in (0 : ℝ)..period, f t) / period)
  rw [← htranslate, mul_div_assoc]

end Josephson

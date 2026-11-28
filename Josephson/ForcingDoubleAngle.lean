module

public import Josephson.TransverseForcing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! A second integration by parts for the double-frequency term. -/

@[expose] public section

open Real MeasureTheory Set intervalIntegral
open scoped Interval NNReal

namespace Josephson

/-- The oscillatory part of the signed regularizer has the square of the
large-forcing decay of the first oscillatory estimate. -/
theorem forcing_double_angle_bound {g : ℝ → ℝ} {Lg : ℝ≥0} {N z : ℝ}
    (hg : LipschitzWith Lg g) (hN : 0 ≤ N) (hgN : ∀ t, |g t| ≤ N)
    (hz : 0 < z) (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) :
    |∫ t in (0 : ℝ)..period,
      rationalWeight z (z * g t) * cos (2 * (z * responsePrimitive g t))| ≤
      (1 + 3 * (Lg : ℝ)) / √z * (∫ t in (0 : ℝ)..period, forcingPeakKernel g z t) := by
  let R : ℝ → ℝ := fun t ↦ rationalWeight z (z * g t)
  let K := forcingPeakKernel g z
  let w : ℝ → ℝ := fun t ↦ 2 * (z * responsePrimitive g t)
  let S : ℝ → ℝ := fun t ↦ sin (w t)
  let J : ℝ → ℝ := fun t ↦ cos (w t)
  have hRlip : LipschitzWith (⟨1 / z, by positivity⟩ * (⟨z, hz.le⟩ * Lg)) R := by
    convert (rationalWeight_lipschitz hz).comp (affine_lipschitz hg 0 hz.le) using 1
    funext t
    simp only [R, Function.comp_apply, zero_add]
  have hw (t : ℝ) : HasDerivAt w (2 * (z * g t)) t :=
    ((responsePrimitive_deriv hg.continuous t).const_mul z).const_mul 2
  have hwLip : LipschitzWith ⟨2 * z * N, by positivity⟩ w := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hw t).differentiableAt)
    intro t
    change ‖deriv w t‖ ≤ 2 * z * N
    rw [(hw t).deriv, Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 2 * z)]
    exact mul_le_mul_of_nonneg_left (hgN t) (by positivity)
  have hSac : AbsolutelyContinuousOnInterval S 0 period :=
    (Real.lipschitzWith_sin.comp hwLip).lipschitzOnWith.absolutelyContinuousOnInterval
  have hRac : AbsolutelyContinuousOnInterval R 0 period :=
    hRlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hgac : AbsolutelyContinuousOnInterval g 0 period :=
    hg.lipschitzOnWith.absolutelyContinuousOnInterval
  let F : ℝ → ℝ := fun t ↦ R t * R t
  have hFac : AbsolutelyContinuousOnInterval F 0 period := hRac.fun_mul hRac
  let err : ℝ → ℝ := fun t ↦ R t * K t * J t - R t * deriv R t * S t
  have hJ : ContinuousOn J (uIcc 0 period) :=
    (continuous_cos.comp hwLip.continuous).continuousOn
  have hK := continuous_forcingPeakKernel hg.continuous hz.le
  have hJI : IntervalIntegrable (fun t ↦ R t * J t) volume 0 period :=
    (hRac.continuousOn.mul hJ).intervalIntegrable
  have hEI : IntervalIntegrable err volume 0 period :=
    (((hRac.continuousOn.mul hK.continuousOn).mul hJ).intervalIntegrable).sub
      ((hRac.intervalIntegrable_deriv.continuousOn_mul hRac.continuousOn).mul_continuousOn
        hSac.continuousOn)
  have hFTC := hFac.integral_deriv_mul_eq_sub hSac
  have hrewrite : (∫ t in (0 : ℝ)..period, deriv F t * S t + F t * deriv S t) =
      ∫ t in (0 : ℝ)..period, 2 * (R t * J t - err t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hgac.ae_differentiableAt] with t ht hti
    have ht' := ht (by
      rw [uIcc_of_le period_pos.le]
      rw [uIoc_of_le period_pos.le] at hti
      exact ⟨hti.1.le, hti.2⟩)
    have hRt : DifferentiableAt ℝ R t := by
      change DifferentiableAt ℝ (rationalWeight z ∘ fun u ↦ z * g u) t
      exact ((rationalWeight_hasDerivAt hz (z * g t)).comp t
        (ht'.hasDerivAt.const_mul z)).differentiableAt
    have hFt : deriv F t = 2 * R t * deriv R t := by
      exact (hRt.hasDerivAt.mul hRt.hasDerivAt).deriv.trans (by ring)
    have hSt : deriv S t = 2 * (z * g t) * J t := by
      exact ((hw t).sin).deriv.trans (by dsimp [J]; ring)
    have hW : R t * (z * g t) = 1 - K t := by
      have hd : (z * g t) ^ 2 + z ≠ 0 := by positivity
      have hz' : 1 + z * g t ^ 2 ≠ 0 := by positivity
      dsimp [R, K, rationalWeight, forcingPeakKernel]
      field_simp [hd, hz']
      ring
    change deriv F t * S t + F t * deriv S t = 2 * (R t * J t - err t)
    rw [hFt, hSt]
    unfold F err
    linear_combination (2 * R t * J t) * hW
  have hS₀ : S 0 = 0 := by simp [S, w, responsePrimitive]
  have hST : S period = 0 := by simp [S, w, responsePrimitive, hgzero]
  rw [hrewrite, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hJI hEI,
    hS₀, hST, mul_zero, mul_zero, sub_zero] at hFTC
  have heleq : (∫ t in (0 : ℝ)..period, R t * J t) = ∫ t in (0 : ℝ)..period, err t := by
    linarith only [hFTC]
  change |∫ t in (0 : ℝ)..period, R t * J t| ≤ _
  rw [heleq, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le period_pos.le _
    ((continuous_const.mul hK).intervalIntegrable _ _)
  filter_upwards [hgac.ae_differentiableAt] with t ht hti
  have ht' := ht (by
    rw [uIcc_of_le period_pos.le]
    exact ⟨hti.1.le, hti.2⟩)
  have hp : |(0 : ℝ)| ≤ √z := by simp
  have hR : |R t| ≤ 1 / √z := by
    simpa only [R, zero_add] using (rationalWeight_bounds g hz hp t).1
  have hRp : |deriv R t| ≤ 3 * K t * (Lg : ℝ) := by
    simpa only [R, K, zero_add] using deriv_rationalWeight_bound hg hz hp t ht'
  have hK₀ : 0 ≤ K t := by dsimp [K, forcingPeakKernel]; positivity
  have h₁ : |R t * K t * J t| ≤ (1 / √z * K t) * 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hK₀]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hR hK₀) (abs_cos_le_one _) (abs_nonneg _)
      (by positivity)
  have h₂ : |R t * deriv R t * S t| ≤ (1 / √z * (3 * K t * (Lg : ℝ))) * 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hR hRp (abs_nonneg _) (by positivity)) (abs_sin_le_one _)
      (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs]
  have he : |err t| ≤ |R t * K t * J t| + |R t * deriv R t * S t| := by
    simpa only [err, sub_eq_add_neg, abs_neg] using abs_add_le
      (R t * K t * J t) (-(R t * deriv R t * S t))
  exact he.trans ((add_le_add h₁ h₂).trans_eq (by
    change _ = (1 + 3 * (Lg : ℝ)) / √z * K t
    ring))

end Josephson

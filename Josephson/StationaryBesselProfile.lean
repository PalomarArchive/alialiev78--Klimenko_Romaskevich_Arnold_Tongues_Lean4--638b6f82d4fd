module

public import Josephson.CorrectedBesselEstimate
public import Josephson.StationaryPhaseGlobal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The real, period-normalized profile in equation (28). -/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped BigOperators Interval Topology

namespace Josephson

/-- The leading term after scaling the generalized Bessel integral by √z. -/
noncomputable def stationaryBesselProfile (g : ℝ → ℝ) (k : ℤ) (s : Finset ℝ) (z : ℝ) : ℝ :=
  ∑ t ∈ s,
    cos (z * responsePrimitive g t + (k : ℝ) * t + (π / ((4 : ℕ) : ℝ)) * Real.sign (deriv g t)) /
      √(period * |deriv g t|)

/-- The complex amplitude whose real part after multiplication by the
oscillatory phase is the integrand of the generalized Bessel integral. -/
noncomputable def stationaryBesselAmplitude (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ))

private theorem norm_factor_eq (d : ℝ) :
    2 * √(π / (2 * |d|)) / period = 1 / √(period * |d|) := by
  by_cases hd : d = 0
  · simp [hd]
  have hd₀ : 0 < |d| := abs_pos.mpr hd
  have hperiod₀ : 0 < period * |d| := mul_pos period_pos hd₀
  have hsq : (2 * √(π / (2 * |d|)) / period) ^ 2 =
      (1 / √(period * |d|)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow,
      Real.sq_sqrt hperiod₀.le]
    unfold period
    field_simp [hd₀.ne', Real.pi_pos.ne']
  refine (sq_eq_sq₀ (div_nonneg ?_ period_pos.le) (by positivity)).mp hsq
  positivity

private theorem stationaryContribution_re_div {g : ℝ → ℝ}
    (hg : Continuous g) (k : ℤ) (z t : ℝ) :
    (stationaryContribution (responsePrimitive g) (stationaryBesselAmplitude k) z t).re /
        period =
      cos (z * responsePrimitive g t + (k : ℝ) * t + (π / 4) * Real.sign (deriv g t)) /
        √(period * |deriv g t|) := by
  have hderiv : deriv (responsePrimitive g) = g :=
    funext fun t ↦ (responsePrimitive_deriv hg t).deriv
  unfold stationaryContribution stationaryHalfCoefficient stationaryBesselAmplitude
  rw [hderiv]
  have he :
      (2 : ℂ) * Complex.exp (Complex.I * ((z * responsePrimitive g t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) *
          (√(π / (2 * |deriv g t|)) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign (deriv g t) * (π / 4) : ℝ) : ℂ))) =
        ((2 * √(π / (2 * |deriv g t|)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((z * responsePrimitive g t + (k : ℝ) * t +
            (π / 4) * Real.sign (deriv g t) : ℝ) : ℂ)) := by
    rw [mul_comm (π / 4) (Real.sign (deriv g t))]
    push_cast
    simp only [mul_add, Complex.exp_add]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [mul_comm (2 * _), mul_div_assoc, norm_factor_eq]
  ring

/-- The real part of the scaled complex integral for the generalized Bessel amplitude. -/
theorem scaledPhaseIntegral_re {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) (z : ℝ) :
    (scaledPhaseIntegral (responsePrimitive g) (stationaryBesselAmplitude k) a b z).re =
      √z * (∫ t in a..b, cos (z * responsePrimitive g t + (k : ℝ) * t)) := by
  have hcG : Continuous (responsePrimitive g) := continuous_iff_continuousAt.2
    fun t ↦ (responsePrimitive_deriv hg t).continuousAt
  have hpred (t : ℝ) :
      stationaryBesselAmplitude k t * Complex.exp (Complex.I * ((z * responsePrimitive g t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((z * responsePrimitive g t + (k : ℝ) * t : ℝ) : ℂ)) := by
    unfold stationaryBesselAmplitude
    rw [← Complex.exp_add, Complex.ofReal_add, mul_add, add_comm]
  have hc : Continuous (fun t : ℝ ↦
      Complex.exp (Complex.I * ((z * responsePrimitive g t + (k : ℝ) * t : ℝ) : ℂ))) := by
    fun_prop
  unfold scaledPhaseIntegral
  simp_rw [hpred]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  congr 1
  have hi := (hc.intervalIntegrable (μ := volume) a b).1
  change RCLike.re (∫ t in Ioc a b,
      Complex.exp (Complex.I * ((z * responsePrimitive g t + (k : ℝ) * t : ℝ) : ℂ))) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    change (Complex.exp (Complex.I * ((z * responsePrimitive g t + (k : ℝ) * t : ℝ) : ℂ))).re = _
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- Take the real part of a stationary-phase expansion and divide by the period. -/
theorem stationaryBesselProfile_of_complex {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) (s : Finset ℝ)
    (h : Tendsto (fun z : ℝ ↦ scaledPhaseIntegral (responsePrimitive g)
      (stationaryBesselAmplitude k) a b z -
        ∑ t ∈ s, stationaryContribution (responsePrimitive g) (stationaryBesselAmplitude k) z t)
        atTop (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ √z * ((∫ t in a..b, cos (z * responsePrimitive g t + (k : ℝ) * t)) /
      period) - stationaryBesselProfile g k s z) atTop (𝓝 0) := by
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  have hdiv : Tendsto (fun z : ℝ ↦
      (scaledPhaseIntegral (responsePrimitive g) (stationaryBesselAmplitude k) a b z -
        ∑ t ∈ s, stationaryContribution (responsePrimitive g) (stationaryBesselAmplitude k) z t).re /
        period) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re, zero_div] using hr.div_const period
  refine hdiv.congr' (Eventually.of_forall fun z ↦ ?_)
  rw [Complex.sub_re, sub_div, scaledPhaseIntegral_re hg hab, mul_div_assoc]
  congr 1
  rw [← Complex.reCLM_apply, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  exact stationaryContribution_re_div hg k z t

end Josephson

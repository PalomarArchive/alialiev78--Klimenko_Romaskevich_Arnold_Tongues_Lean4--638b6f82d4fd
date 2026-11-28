module

public import Josephson.EvenForcingBessel
public import Josephson.OneSidedBesselProfile
import Mathlib.Tactic

/-! Reconstruct the real Bessel integral from its centered complex halves. -/

@[expose] public section

open Function Real intervalIntegral
open scoped Interval

namespace Josephson

/-- The scaled integral on a side of \(\pi/2\), with the order-dependent
amplitude retained and the phase at the center removed. -/
noncomputable def centeredBesselHalfAmplitude (g : ℝ → ℝ) (k : ℤ) (side z : ℝ) : ℂ :=
  (√z : ℂ) * ∫ u in (0 : ℝ)..π / 2, stationaryBesselAmplitude k (π / 2 + side * u) *
    Complex.exp (Complex.I *
      ((z * (responsePrimitive g (π / 2 + side * u) - responsePrimitive g (π / 2)) : ℝ) : ℂ))

/-- Add the centered complex halves, restore the phase at the center, and take
the real part to recover the scaled Bessel integral at any integer order. -/
theorem sqrt_mul_forcedBesselJ_eq_variable_phase_halves {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g period) (hzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (heven : ∀ t, g (-t) = g t) (k : ℤ) (z : ℝ) :
    √z * forcedBesselJ g k (-z) =
      (Complex.exp (Complex.I * ((z * responsePrimitive g (π / 2) : ℝ) : ℂ)) *
        (centeredBesselHalfAmplitude g k (-1) z + centeredBesselHalfAmplitude g k 1 z)).re / π := by
  let Q := responsePrimitive g
  let phase := Complex.exp (Complex.I * ((z * Q (π / 2) : ℝ) : ℂ))
  let f (t : ℝ) :=
    stationaryBesselAmplitude k t * Complex.exp (Complex.I * ((z * (Q t - Q (π / 2)) : ℝ) : ℂ))
  have hQ : Continuous Q := continuous_iff_continuousAt.mpr
    fun t ↦ (responsePrimitive_deriv hg t).continuousAt
  have hf : Continuous f := by unfold f stationaryBesselAmplitude; fun_prop
  have hphase (t : ℝ) : phase * f t =
      stationaryBesselAmplitude k t * Complex.exp (Complex.I * ((z * Q t : ℝ) : ℂ)) := by
    have he :
        phase * Complex.exp (Complex.I * ((z * (Q t - Q (π / 2)) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((z * Q t : ℝ) : ℂ)) := by
      unfold phase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold f
    rw [← mul_left_comm, he]
  have hl : (∫ u in (0 : ℝ)..π / 2, f (π / 2 - u)) = ∫ t in (0 : ℝ)..π / 2, f t := by
    simpa only [sub_self, sub_zero] using
      integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
  have hr : (∫ u in (0 : ℝ)..π / 2, f (π / 2 + u)) = ∫ t in (π / 2 : ℝ)..π, f t := by
    simpa only [add_zero, add_halves] using
      integral_comp_add_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
  have hsum :
      phase * (centeredBesselHalfAmplitude g k (-1) z + centeredBesselHalfAmplitude g k 1 z) =
        scaledPhaseIntegral (responsePrimitive g) (stationaryBesselAmplitude k) 0 π z := by
    simp only [centeredBesselHalfAmplitude, neg_one_mul, one_mul, ← sub_eq_add_neg, ← mul_add]
    change phase * ((↑(√z) : ℂ) * ((∫ u in (0 : ℝ)..π / 2, f (π / 2 - u)) +
       (∫ u in (0 : ℝ)..π / 2, f (π / 2 + u)))) = _
    rw [hl, hr, integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), mul_left_comm phase, ← intervalIntegral.integral_const_mul]
    simp only [hphase, scaledPhaseIntegral, Q]
  change _ = (phase * _).re / π
  rw [hsum, scaledPhaseIntegral_re hg pi_pos.le,
    forcedBesselJ_even_half_period hg hper hzero heven]
  ring

private theorem variable_phase_norm_factor {d : ℝ} (hd : 0 < d) :
    2 * √(π / (2 * d)) / π = √(2 / (π * d)) := by
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [div_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ π / (2 * d)),
    sq_sqrt (by positivity : 0 ≤ 2 / (π * d))]
  field_simp [pi_pos.ne', hd.ne']

/-- The normalized real combination of two equal one-sided contributions,
with an arbitrary complex factor in place of the central phase. -/
theorem variable_phase_stationary_coefficient_complex (k : ℤ) (w : ℂ)
    {d : ℝ} (hd : 0 < d) :
    (w * (stationarySideCoefficient (stationaryBesselAmplitude k) (π / 2) (-d) +
        stationarySideCoefficient (stationaryBesselAmplitude k) (π / 2) (-d))).re / π =
      √(2 / (π * d)) *
        (w * Complex.exp (Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ))).re := by
  unfold stationarySideCoefficient stationaryBesselAmplitude
  simp only [Real.sign_of_neg (neg_lt_zero.mpr hd), abs_neg, abs_of_pos hd, neg_one_mul]
  have h :
      Complex.exp (Complex.I * (((k : ℝ) * (π / 2) : ℝ) : ℂ)) *
          (√(π / (2 * d)) : ℂ) * Complex.exp (Complex.I * ((-(π / 4) : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (((k : ℝ) * (π / 2) : ℝ) : ℂ)) *
          (√(π / (2 * d)) : ℂ) * Complex.exp (Complex.I * ((-(π / 4) : ℝ) : ℂ)) =
        ((2 * √(π / (2 * d)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ)) := by
    rw [sub_eq_add_neg ((k : ℝ) * (π / 2))]
    push_cast
    simp only [mul_add, Complex.exp_add]
    ring
  rw [h, mul_left_comm w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm (2 * _), mul_div_assoc, variable_phase_norm_factor hd]
  ring

/-- The normalized real combination of two quadratic contributions of equal
negative slope retains both the central phase and the order phase. -/
theorem variable_phase_stationary_coefficient (k : ℤ) (θ : ℝ) {d : ℝ} (hd : 0 < d) :
    (Complex.exp (Complex.I * (θ : ℂ)) *
      (stationarySideCoefficient (stationaryBesselAmplitude k) (π / 2) (-d) +
        stationarySideCoefficient (stationaryBesselAmplitude k) (π / 2) (-d))).re / π =
      √(2 / (π * d)) * cos (θ + (k : ℝ) * (π / 2) - π / 4) := by
  have hphase :
      Complex.I * (θ : ℂ) + Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ) =
        Complex.I * ((θ + (k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [variable_phase_stationary_coefficient_complex k _ hd, ← Complex.exp_add, hphase,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

end Josephson

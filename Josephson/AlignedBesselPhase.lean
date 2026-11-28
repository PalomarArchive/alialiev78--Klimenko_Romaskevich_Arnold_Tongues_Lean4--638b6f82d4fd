module

public import Josephson.EvenForcingBessel
public import Josephson.OneSidedBesselProfile
import Mathlib.Tactic

/-! Real Bessel limits at frequencies aligned with the central phase. -/

@[expose] public section

open Filter Function Real intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- The scaled integral on a side of \(\pi/2\), after removing the
oscillatory phase at the center. The side parameter is \(1\) or \(-1\). -/
noncomputable def centeredBesselHalf (g : ℝ → ℝ) (side z : ℝ) : ℂ :=
  (√z : ℂ) * (∫ u in (0 : ℝ)..π / 2, Complex.exp (Complex.I *
    ((z * (responsePrimitive g (π / 2 + side * u) - responsePrimitive g (π / 2)) : ℝ) : ℂ)))

/-- The complex phase is one at an integer number of complete turns. -/
theorem exp_I_mul_eq_one_of_int_turn {x : ℝ}
    (hx : ∃ m : ℤ, x = (m : ℝ) * (2 * π)) :
    Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := hx
  rw [hm]
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

/-- Add the two centered halves and take the real part at an aligned
frequency to recover the scaled zero-order Bessel integral. -/
theorem sqrt_mul_forcedBesselJ_eq_centered_halves {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g period) (hzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (heven : ∀ t, g (-t) = g t) (z : ℝ)
    (hphase : Complex.exp (Complex.I * ((z * responsePrimitive g (π / 2) : ℝ) : ℂ)) = 1) :
    √z * forcedBesselJ g 0 (-z) =
      (centeredBesselHalf g (-1) z + centeredBesselHalf g 1 z).re / π := by
  let f := fun t : ℝ ↦ Complex.exp (Complex.I * ((z * responsePrimitive g t : ℝ) : ℂ))
  have hG : Continuous (responsePrimitive g) := continuous_iff_continuousAt.2
    fun t ↦ (responsePrimitive_deriv hg t).continuousAt
  have hf : Continuous f := by unfold f; fun_prop
  have hshift (t : ℝ) :
      Complex.exp (Complex.I *
        ((z * (responsePrimitive g t - responsePrimitive g (π / 2)) : ℝ) : ℂ)) = f t := by
    rw [mul_sub, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add,
      Complex.exp_neg, hphase, inv_one, mul_one]
  have hl : (∫ u in (0 : ℝ)..π / 2, f (π / 2 - u)) = ∫ t in (0 : ℝ)..π / 2, f t := by
    simpa only [sub_self, sub_zero] using
      integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
  have hr : (∫ u in (0 : ℝ)..π / 2, f (π / 2 + u)) = ∫ t in (π / 2 : ℝ)..π, f t := by
    simpa only [add_zero, add_halves] using
      integral_comp_add_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
  have hsum : centeredBesselHalf g (-1) z + centeredBesselHalf g 1 z =
      scaledPhaseIntegral (responsePrimitive g) (stationaryBesselAmplitude 0) 0 π z := by
    simp only [centeredBesselHalf, hshift, neg_one_mul, one_mul, ← mul_add, ← sub_eq_add_neg]
    rw [hl, hr, integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    simp [scaledPhaseIntegral, stationaryBesselAmplitude, f]
  rw [hsum, scaledPhaseIntegral_re hg pi_pos.le, forcedBesselJ_even_half_period hg hper hzero heven]
  ring

/-- Two equal one-sided quadratic contributions at a maximum have this
real normalized leading coefficient at aligned frequencies. -/
theorem aligned_stationary_coefficient {d : ℝ} (hd : 0 < d) :
    (stationarySideCoefficient (fun _ ↦ (1 : ℂ)) 0 (-d) +
      stationarySideCoefficient (fun _ ↦ (1 : ℂ)) 0 (-d)).re / π =
      1 / √(π * d) := by
  unfold stationarySideCoefficient
  rw [Real.sign_of_neg (neg_lt_zero.mpr hd)]
  simp only [abs_neg, abs_of_pos hd, one_mul, neg_one_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, cos_neg, cos_pi_div_four]
  have hprod : 0 ≤ π * d := mul_nonneg pi_pos.le hd.le
  apply (sq_eq_sq₀ (div_nonneg (by positivity) pi_pos.le) (by positivity)).mp
  have halg :
      √(π / (2 * d)) * (√2 / 2) + √(π / (2 * d)) * (√2 / 2) =
        √(π / (2 * d)) * √2 := by ring
  rw [halg, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ π / (2 * d)),
    Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), div_pow, Real.sq_sqrt hprod]
  field_simp [hd.ne', pi_pos.ne']

end Josephson

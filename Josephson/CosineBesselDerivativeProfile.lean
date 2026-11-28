module

public import Josephson.BesselExactAsymptotics
import Mathlib.Tactic

/-! The derivative profile of the classical Bessel integral at negative argument. -/

@[expose] public section

open Filter Real
open scoped Topology

namespace Josephson

/-- With respect to the positive frequency, the scaled derivative of the
negative-argument Bessel integral has the classical sine profile. -/
theorem besselJ_negative_argument_derivative_exact_asymptotic (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 1,
      |√z * deriv (fun w ↦ besselJ k (-w)) z +
        √(2 / π) * sin (z + (k : ℝ) * (π / 2) - π / 4)| ≤ C / z := by
  obtain ⟨C, hC, hpair⟩ := besselJ_integer_exact_asymptotic (-k)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hreflect : (fun w ↦ besselJ k (-w)) = besselJ (-k) := by
    funext w
    simpa only [neg_neg] using besselJ_neg_order_neg (-k) w
  rw [hreflect, (hasDerivAt_besselJ (-k) z).deriv]
  simpa only [Int.cast_neg, neg_mul, sub_neg_eq_add] using (hpair z hz).2

theorem tendsto_sqrt_mul_besselJ_negative_argument_derivative_error (k : ℤ) :
    Tendsto (fun z : ℝ ↦ √z * deriv (fun w ↦ besselJ k (-w)) z +
      √(2 / π) * sin (z + (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := besselJ_negative_argument_derivative_exact_asymptotic k
  apply squeeze_zero_norm' (a := fun z : ℝ ↦ C / z)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    simpa only [Real.norm_eq_abs] using hC z hz
  · simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul C

end Josephson

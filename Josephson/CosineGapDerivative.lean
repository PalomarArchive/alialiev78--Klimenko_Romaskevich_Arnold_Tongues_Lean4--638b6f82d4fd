module

public import Josephson.CosineBesselDerivativeProfile
import Josephson.ForcedBesselGapDerivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! The signed-gap derivative in the original cosine-forced equation. -/

@[expose] public section

open Filter Real intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- At fixed damping and order, the classical signed bias gap has the sine
derivative profile associated with the negative-argument Bessel integral. -/
theorem cosineForcing_signed_gap_deriv_asymptotic {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let q := (k : ℝ) * (π / 2) - π / 4
    let D := fun z : ℝ ↦ phaseBias (μ * z) μ k π - phaseBias (μ * z) μ k 0
    Tendsto (fun z ↦ √z * deriv D z + 2 * √(2 / π) * sin (z + q)) atTop (𝓝 0) := by
  intro q D
  let J (z : ℝ) := besselJ k (-z)
  have hzero : (∫ t in (0 : ℝ)..period, cos t) = 0 := by
    rw [integral_cos, sin_zero, sub_zero]
    exact sin_two_pi
  have htransfer : Tendsto (fun z : ℝ ↦ √z * (deriv D z - 2 * deriv J z)) atTop (𝓝 0) := by
    simpa only [forcedPhaseBias_cos, forcedBesselJ_cos] using
      (forcedBessel_gap_derivative_fixed_damping (g := cos) (L₀ := 1) (L₁ := 1) (L₂ := 1)
        (L₃ := period) (by norm_num) (by norm_num) (by norm_num) period_pos
        lipschitzWith_cos cos_periodic cos_neg abs_cos_le_one hzero forcingSublevelBound_cos hμ k).2
  have hsine : Tendsto (fun z : ℝ ↦ √z * deriv J z + √(2 / π) * sin (z + q)) atTop (𝓝 0) := by
    simpa only [J, q, ← add_sub_assoc] using tendsto_sqrt_mul_besselJ_negative_argument_derivative_error k
  have h := htransfer.add (hsine.const_mul 2)
  rw [mul_zero, add_zero] at h
  refine h.congr (fun z ↦ ?_)
  ring

end Josephson

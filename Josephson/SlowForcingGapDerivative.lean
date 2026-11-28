module

public import Josephson.ForcedBesselGapDerivative
public import Josephson.SlowForcingBesselDerivative
import Josephson.ForcedBesselParameterDerivative
import Mathlib.Tactic

/-! The leading sine in the derivative of the slow forcing's signed gap. -/

@[expose] public section

open Filter Real
open scoped Interval Topology

namespace Josephson

/-- The derivative of the signed difference of the two bias branches has
the modulated sine profile at each fixed damping and winding. -/
theorem slowOscillatingForcing_signed_gap_deriv_asymptotic {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let p := responsePrimitive slowOscillatingForcing (π / 2)
    let q := (k : ℝ) * (π / 2) - π / 4
    let D := fun z : ℝ ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k π -
      forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0
    Tendsto (fun z ↦ √z * deriv D z + 2 * p * slowOscillatingEnvelope z * sin (z * p + q))
      atTop (𝓝 0) := by
  intro p q D
  let J (z : ℝ) := forcedBesselJ slowOscillatingForcing k (-z)
  let G := responsePrimitive slowOscillatingForcing
  let W (z : ℝ) := (∫ t in (0 : ℝ)..period, G t * sin (z * G t + (k : ℝ) * t)) / period
  let P (z : ℝ) := p * slowOscillatingEnvelope z * sin (z * p + q)
  have htransfer : Tendsto (fun z : ℝ ↦ √z * (deriv D z - 2 * deriv J z)) atTop (𝓝 0) :=
    (forcedBessel_gap_derivative_fixed_damping (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic slowOscillatingForcing_even
      (fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num))
      slowOscillatingForcing_mean_zero slowOscillatingForcing_sublevel hμ k).2
  have hj (z : ℝ) : deriv J z = -W z := by
    simpa only [J, W, G, add_comm (z * responsePrimitive slowOscillatingForcing _)] using
      (hasDerivAt_forcedBesselJ_neg slowOscillatingForcing_lipschitz.continuous k z).deriv
  have hsine : Tendsto (fun z : ℝ ↦ √z * W z - P z) atTop (𝓝 0) := by
    simpa only [W, P, G, p, q, ← add_sub_assoc] using
      slowOscillatingForcing_weighted_sine_asymptotic k
  have h := htransfer.sub (hsine.const_mul 2)
  rw [mul_zero, sub_zero] at h
  refine h.congr (fun z ↦ ?_)
  rw [hj]
  unfold P
  ring

end Josephson

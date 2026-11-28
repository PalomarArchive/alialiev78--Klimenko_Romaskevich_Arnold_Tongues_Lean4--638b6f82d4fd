module

public import Josephson.BesselAbel
public import Josephson.BesselLaplace
import Mathlib.Tactic

/-! Exact order-zero Bessel asymptotics from the resonant Laplace limit. -/

@[expose] public section

namespace Josephson

/-- The order-zero Bessel integral and its derivative have explicit leading harmonics,
with a common inverse-argument error for the scaled functions. -/
theorem besselJ_zero_exact_asymptotic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1,
      |Real.sqrt t * besselJ 0 t - (Real.cos t + Real.sin t) / Real.sqrt Real.pi| ≤ C / t ∧
      |Real.sqrt t * besselJ_deriv 0 t - (-Real.sin t + Real.cos t) / Real.sqrt Real.pi| ≤ C / t := by
  obtain ⟨a, b, C, _, hC, h⟩ := besselJ_positive_argument_harmonic_pair 0
  have hf : Continuous (besselJ 0) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_besselJ 0 t).continuousAt
  have hsq (ε : ℝ) (hε : 0 < ε) :
      (((ε : ℂ) + Complex.I) ^ (2 : ℕ) + 1) * realLaplace (besselJ 0) ((ε : ℂ) + Complex.I) ^ (2 : ℕ) = 1 :=
    besselJ0Laplace_sq _ (by simpa using hε)
  have hre (ε : ℝ) (hε : 0 < ε) :
      0 ≤ (realLaplace (besselJ 0) ((ε : ℂ) + Complex.I)).re :=
    (besselJ0Laplace_re_pos _ (by simpa using hε)).le
  obtain ⟨ha, hb⟩ := harmonic_coefficients_of_laplace_square hf (fun t ht ↦ (h t ht).1) hsq hre
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hc : a * Real.cos t + b * Real.sin t = (Real.cos t + Real.sin t) / Real.sqrt Real.pi := by
    rw [ha, hb]
    ring
  have hs : -a * Real.sin t + b * Real.cos t = (-Real.sin t + Real.cos t) / Real.sqrt Real.pi := by
    rw [ha, hb]
    ring
  simpa only [hc, hs] using h t ht

end Josephson

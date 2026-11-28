module

public import Josephson.AdjacencyAsymptotics
public import Josephson.BesselZeroAsymptotic

/-! The exact classical Bessel phase and its boundary-bias consequence. -/

@[expose] public section

open Real

namespace Josephson

private theorem besselZeroExpansion : BesselHarmonicExpansion 0 :=
  besselJ_zero_expansion_of_cartesian besselJ_zero_exact_asymptotic

/-- The exact leading harmonic for the Bessel integral and its derivative. -/
theorem besselJ_integer_exact_asymptotic (k : ℤ) : BesselHarmonicExpansion k :=
  besselJ_integer_exact_asymptotic_of_zero besselZeroExpansion k

/-- The negative-argument Bessel expansion immediately following equation (9). -/
theorem besselJ_negative_argument_exact_asymptotic (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 1,
      |besselJ k (-z) - √(2 / π) / √z * cos (-z - (k : ℝ) * (π / 2) + π / 4)| ≤
        C / (z * √z) :=
  besselJ_negative_argument_exact_asymptotic_of_zero besselZeroExpansion k

/-- The normalized bias expansion with the signs and phase implied by (8) and (9). -/
theorem boundary_bias_trigonometric_asymptotic {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ b ≥ B,
      |phaseBias b μ k 0 / μ - (k : ℝ) +
        √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)| ≤ C / b ∧
      |phaseBias b μ k π / μ - (k : ℝ) -
        √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)| ≤ C / b :=
  boundary_bias_trigonometric_asymptotic_of_zero besselZeroExpansion hμ k

/-- At unit damping and order zero, the phase printed in arXiv v3's (10)
does not give the claimed error, regardless of the leading sign. -/
theorem boundary_bias_printed_phase_false (σ : ℝ) :
    ¬ ∃ B C : ℝ, ∀ b ≥ B,
      |phaseBias b 1 0 0 - σ * √(2 / (π * b)) * cos (b + π / 4)| ≤
        C * (log b / b) :=
  boundary_bias_printed_phase_false_of_zero besselZeroExpansion σ


/-- For fixed damping, large adjacencies lie within an inverse-square-root
error of the zeros predicted by the leading trigonometric profile. -/
theorem adjacency_near_phase_grid {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ b ≥ B,
      phaseBias b μ k 0 = phaseBias b μ k π →
      ∃ m : ℤ, |b / μ + (k : ℝ) * (π / 2) - 3 * π / 4 - (m : ℝ) * π| ≤ C / √b :=
  adjacency_near_phase_grid_of_zero besselZeroExpansion hμ k

end Josephson

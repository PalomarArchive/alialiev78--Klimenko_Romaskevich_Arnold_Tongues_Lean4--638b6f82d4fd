module

public import Josephson.ForcingStability
import Mathlib.Tactic

/-! Continuity of the general fixed-phase return bias in the forcing amplitude. -/

@[expose] public section

open Real intervalIntegral
open scoped Interval NNReal

namespace Josephson

private theorem forcedPhaseBias_rescale_forcing (g : ℝ → ℝ) (b μ : ℝ) (k : ℤ) (x₀ : ℝ) :
    forcedPhaseBias (fun t ↦ b * g t) 1 μ k x₀ = forcedPhaseBias g b μ k x₀ := by
  have hscale (t : ℝ) : 1 / μ * (b * g t) = b / μ * g t := by ring
  simp only [forcedPhaseBias, ForcedReturns, forcedPoincare, IsForcedTrajectory, hscale]

/-- The return bias is Lipschitz in the forcing amplitude, with constant given
by a global supremum bound on the forcing. -/
theorem forcedPhaseBias_lipschitz_amplitude {g : ℝ → ℝ} {N : ℝ≥0} {μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (k : ℤ) (x₀ : ℝ) :
    LipschitzWith N (fun b ↦ forcedPhaseBias g b μ k x₀) := by
  apply LipschitzWith.of_dist_le_mul
  intro b b'
  have hclose (t : ℝ) : |b * g t - b' * g t| ≤ (N : ℝ) * |b - b'| := by
    rw [show b * g t - b' * g t = (b - b') * g t by ring, abs_mul, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left (hgN t) (abs_nonneg _)
  have hbound (c t : ℝ) : |c * g t| ≤ |c| * (N : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hgN t) (abs_nonneg c)
  have hzero (c : ℝ) : (∫ t in (0 : ℝ)..period, c * g t) = 0 := by
    rw [integral_const_mul, hgzero, mul_zero]
  have h := forcedPhaseBias_abs_sub_le_of_forcing hμ (hg.const_mul b) (hg.const_mul b')
    (hbound b) (hbound b') (hzero b) (hzero b') (fun t _ ↦ hclose t) 1 k x₀
  rw [forcedPhaseBias_rescale_forcing, forcedPhaseBias_rescale_forcing, abs_one, one_mul] at h
  simpa only [Real.dist_eq] using h

end Josephson

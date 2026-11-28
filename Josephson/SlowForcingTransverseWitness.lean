module

public import Josephson.SlowForcingUniqueAdjacencies
public import Josephson.SlowForcingGapDerivative
import Mathlib.Tactic

/-! An admissible slow-modulated forcing with transverse boundary coincidences. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval Topology

namespace Josephson

/-- For an admissible slowly oscillating forcing, the signed gap has a
modulated sine derivative. Each sufficiently late phase cell contains
exactly one coincidence, and every sufficiently late coincidence is simple. -/
theorem exists_admissible_forcing_with_transverse_adjacencies :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      (let p := responsePrimitive g (π / 2)
       0 < p ∧ ∀ μ > 0, ∀ k : ℤ,
        let q := (k : ℝ) * (π / 2) - π / 4
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        let D := fun z : ℝ ↦ V π z - V 0 z
        Tendsto (fun z ↦ √z * deriv D z + 2 * p * slowOscillatingEnvelope z * sin (z * p + q))
          atTop (𝓝 0) ∧
        ∃ T > 0,
          (∀ z ≥ T, V 0 z = V π z → deriv D z ≠ 0) ∧
          ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
            z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
              V 0 z = V π z) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel,
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower,
    fun μ hμ k ↦ ?_⟩
  exact ⟨slowOscillatingForcing_signed_gap_deriv_asymptotic hμ k,
    slowOscillatingForcing_unique_adjacencies hμ k⟩

end Josephson

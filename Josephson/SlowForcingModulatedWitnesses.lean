module

public import Josephson.SlowForcingFullCluster
public import Josephson.SlowForcingPhaseCluster
public import Josephson.SlowForcingAdjacencies
import Mathlib.Tactic

/-! The modulation, phase ranges, and tongue geometry in one admissible forcing. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval Topology

namespace Josephson

/-- An admissible even forcing exhibits global slow modulation at every
integer order and exact limit intervals both with and without a prescribed
limiting central phase. -/
theorem exists_admissible_forcing_with_modulated_bessel_ranges :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ k : ℤ, Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) -
        slowOscillatingEnvelope z * cos (z * responsePrimitive g (π / 2) +
          (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0)) ∧
      (∀ (k : ℤ) (l : ℝ), (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
        Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop (𝓝 l)) ↔
          l ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4))))) ∧
      (∀ (k : ℤ) (θ l : ℝ), (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
        Tendsto (fun n ↦ Complex.exp (Complex.I *
          ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ))) atTop
          (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) ∧
        Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop (𝓝 l)) ↔
          l ∈ Icc
            (min (√(2 / (π * (5 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))
              (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4)))
            (max (√(2 / (π * (5 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))
              (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4)))) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel, ?_,
    slowOscillatingForcing_modulated_bessel_asymptotic, slowOscillatingForcing_bessel_cluster_iff,
    slowOscillatingForcing_bessel_phase_cluster_iff⟩
  exact (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower

/-- The same admissible forcing gives a modulated width profile and
unbounded coincidences of the two return-bias branches at every order
and every fixed positive damping. -/
theorem exists_admissible_forcing_with_modulated_width_and_adjacencies :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
          cos (z * responsePrimitive g (π / 2) + (k : ℝ) * (π / 2) - π / 4)
        Tendsto (fun z : ℝ ↦ √z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) -
          (2 / μ) * |P z|) atTop (𝓝 0) ∧
        Tendsto (fun z : ℝ ↦ √z * ((V 0 z + V π z) / (2 * μ) - (k : ℝ))) atTop (𝓝 0)) ∧
      (∀ μ > 0, ∀ (k : ℤ) (R : ℝ), ∃ z > max R 0,
        forcedPhaseBias g (μ * z) μ k 0 = forcedPhaseBias g (μ * z) μ k π ∧
        ∀ x, ForcedReturns g (μ * z) μ k x (forcedPhaseBias g (μ * z) μ k 0)) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel, ?_,
    fun μ hμ k ↦ slowOscillatingForcing_modulated_width_midpoint hμ k,
    fun μ hμ k ↦ slowOscillatingForcing_modulated_adjacencies hμ k⟩
  exact (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower

end Josephson

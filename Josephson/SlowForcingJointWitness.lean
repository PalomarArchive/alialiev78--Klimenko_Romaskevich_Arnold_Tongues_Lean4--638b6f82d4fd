module

public import Josephson.SlowForcingModulatedWitnesses
public import Josephson.SlowForcingTransverseWitness
public import Josephson.SlowForcingTongueClusters
import Mathlib.Tactic

/-! A common witness for the slowly oscillating example. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval Topology

namespace Josephson

/-- One admissible slowly oscillating forcing realizes the Bessel ranges,
modulated width and midpoint profiles, exact physical endpoint and width
cluster sets, and late transverse coincidences with linear width cusps. -/
theorem exists_admissible_forcing_with_joint_bessel_width_and_adjacencies :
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
              (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4)))) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
          cos (z * responsePrimitive g (π / 2) + (k : ℝ) * (π / 2) - π / 4)
        Tendsto (fun z : ℝ ↦ √z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) -
          (2 / μ) * |P z|) atTop (𝓝 0) ∧
        Tendsto (fun z : ℝ ↦ √z * ((V 0 z + V π z) / (2 * μ) - (k : ℝ))) atTop (𝓝 0)) ∧
      (∀ μ > 0, ∀ (k : ℤ) (R : ℝ), ∃ z > max R 0,
        forcedPhaseBias g (μ * z) μ k 0 = forcedPhaseBias g (μ * z) μ k π ∧
        ∀ x, ForcedReturns g (μ * z) μ k x (forcedPhaseBias g (μ * z) μ k 0)) ∧
      (let p := responsePrimitive g (π / 2)
       ∀ μ > 0, ∀ k : ℤ,
        let q := (k : ℝ) * (π / 2) - π / 4
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        let D := fun z : ℝ ↦ V π z - V 0 z
        Tendsto (fun z ↦ √z * deriv D z + 2 * p * slowOscillatingEnvelope z * sin (z * p + q))
          atTop (𝓝 0) ∧
        ∃ T > 0,
          (∀ z ≥ T, V 0 z = V π z → deriv D z ≠ 0) ∧
          ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
            z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
              V 0 z = V π z) ∧
      (∀ μ > 0, ∀ (k : ℤ) (l : ℝ × ℝ),
        (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
          Tendsto (fun n ↦
            (√(z n) * (forcedPhaseBias g (μ * z n) μ k 0 - (k : ℝ) * μ),
             √(z n) * (forcedPhaseBias g (μ * z n) μ k π - (k : ℝ) * μ)))
            atTop (𝓝 l)) ↔
          l.1 = -l.2 ∧ l.2 ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4))))) ∧
      (∀ μ > 0, ∀ (k : ℤ) (l : ℝ),
        (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
          Tendsto (fun n ↦
            let a₀ := forcedPhaseBias g (μ * z n) μ k 0
            let aπ := forcedPhaseBias g (μ * z n) μ k π
            √(z n) * (max a₀ aπ - min a₀ aπ)) atTop (𝓝 l)) ↔
          l ∈ Icc 0 (2 * √(2 / (π * (3 / 4))))) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let V := fun (x u : ℝ) ↦ forcedPhaseBias g u μ k x
        let D := fun u : ℝ ↦ V π u - V 0 u
        ∃ B > 0, ∀ b ≥ B, V 0 b = V π b →
          0 < |deriv D b| ∧
            Tendsto (fun u ↦ (max (V 0 u) (V π u) - min (V 0 u) (V π u)) / |u - b|)
              (𝓝[≠] b) (𝓝 |deriv D b|)) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel,
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower,
    slowOscillatingForcing_modulated_bessel_asymptotic, slowOscillatingForcing_bessel_cluster_iff,
    slowOscillatingForcing_bessel_phase_cluster_iff,
    fun μ hμ k ↦ slowOscillatingForcing_modulated_width_midpoint hμ k,
    fun μ hμ k ↦ slowOscillatingForcing_modulated_adjacencies hμ k,
    fun μ hμ k ↦ ⟨slowOscillatingForcing_signed_gap_deriv_asymptotic hμ k,
      slowOscillatingForcing_unique_adjacencies hμ k⟩,
    fun μ hμ k l ↦ slowOscillatingForcing_physical_endpoint_cluster_iff hμ k l,
    fun μ hμ k l ↦ slowOscillatingForcing_physical_width_cluster_iff hμ k l,
    fun μ hμ k ↦ slowOscillatingForcing_width_cusp_at_late_adjacencies hμ k⟩

end Josephson

module

public import Josephson.SlowForcingGridExistence
public import Josephson.SlowForcingGridLocalization
public import Josephson.SlowForcingGridSpacing
public import Josephson.SlowForcingAdjacencyDiscreteness
public import Josephson.SlowForcingBesselGrid
import Mathlib.Tactic

/-! The modulated example localizes adjacencies in phase and at Bessel zeros. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval Topology

namespace Josephson

/-- An admissible forcing has a closed discrete coincidence set, with a
shrinking phase localization and an asymptotically spaced sequence of
coincidences for each fixed winding and positive damping. -/
theorem exists_admissible_forcing_with_localized_adjacencies :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let p := responsePrimitive g (π / 2)
        let q := (k : ℝ) * (π / 2) - π / 4
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        IsClosed {b : ℝ | forcedPhaseBias g b μ k 0 = forcedPhaseBias g b μ k π} ∧
        IsDiscrete {b : ℝ | forcedPhaseBias g b μ k 0 = forcedPhaseBias g b μ k π} ∧
        (∀ ε > 0,
          (∃ Z > 0, ∀ z ≥ Z, V 0 z = V π z →
            ∃ n : ℕ, |z * p + q - ((n : ℝ) * π + π / 2)| < ε) ∧
          (∃ N : ℕ, ∀ n ≥ N, ∃ z > 0, V 0 z = V π z ∧
            |z * p + q - ((n : ℝ) * π + π / 2)| < ε)) ∧
        (∃ N : ℕ, ∃ z : ℕ → ℝ, StrictMono z ∧ Tendsto z atTop atTop ∧
          (∀ n, 0 < z n ∧ V 0 (z n) = V π (z n) ∧
            ((↑(n + N) : ℝ) * π - q) / p < z n ∧ z n < ((↑(n + 1 + N) : ℝ) * π - q) / p ∧
            ∀ x, ForcedReturns g (μ * z n) μ k x (V 0 (z n))) ∧
          Tendsto (fun n ↦ z n - (((↑(n + N) : ℝ) * π + π / 2 - q) / p)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ μ * z (n + 1) - μ * z n) atTop (𝓝 (μ * (π / p))))) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel,
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower,
    fun μ hμ k ↦ ?_⟩
  have hdisc := slowOscillatingForcing_closed_discrete_boundary_coincidences hμ k
  refine ⟨hdisc.1, hdisc.2, ?_, ?_⟩
  · intro ε hε
    exact ⟨by simpa only [← add_sub_assoc] using
        slowOscillatingForcing_adjacency_near_phase_grid hμ k hε,
      by simpa only [← add_sub_assoc] using
        slowOscillatingForcing_adjacency_exists_near_phase_grid hμ k hε⟩
  · obtain ⟨N, z, hmono, hz, hcell, hcenter, _, hspacing⟩ :=
      slowOscillatingForcing_adjacency_grid_spacing hμ k
    exact ⟨N, z, hmono, hz, hcell, hcenter, hspacing⟩

/-- An admissible forcing has a modulated stationary-phase profile and a
two-sided quantitative correspondence between late Bessel zeros and late
coincidences of the tongue boundaries. -/
theorem exists_admissible_forcing_with_bessel_adjacency_comparison :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ k : ℤ, Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) -
        slowOscillatingEnvelope z * cos (z * responsePrimitive g (π / 2) +
          (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0)) ∧
      (∀ k : ℤ,
        let p := responsePrimitive g (π / 2)
        let q := (k : ℝ) * (π / 2) - π / 4
        ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
          z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
          forcedBesselJ g k (-z) = 0) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let Adj := fun z : ℝ ↦ forcedPhaseBias g (μ * z) μ k 0 = forcedPhaseBias g (μ * z) μ k π
        let J := fun z : ℝ ↦ forcedBesselJ g k (-z)
        ∃ C Z : ℝ, 0 < C ∧ 0 < Z ∧
          (∀ z ≥ Z, Adj z → ∃ y > 0, J y = 0 ∧ |y - z| ≤ C * ((1 + log z) / √z)) ∧
          (∀ y ≥ Z, J y = 0 → ∃ z > 0, Adj z ∧ |z - y| ≤ C * ((1 + log y) / √y))) := by
  exact ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel,
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower,
    slowOscillatingForcing_modulated_bessel_asymptotic,
    slowOscillatingForcing_bessel_existsUnique_zero_in_phase_cell,
    fun μ hμ k ↦ slowOscillatingForcing_bessel_adjacency_comparison hμ k⟩

end Josephson

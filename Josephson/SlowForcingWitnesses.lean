module

public import Josephson.SlowForcingAlignedCluster
import Mathlib.Tactic

/-! Package the exact interval of leading amplitudes with the forcing hypotheses. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval Topology

namespace Josephson

/-- The Section 5 forcing class contains an example whose zero-order real
Bessel integral has an entire interval of scaled limits at identical
central phase. -/
theorem exists_admissible_forcing_with_aligned_bessel_interval :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      ∀ l : ℝ, (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
        (∀ n, Complex.exp (Complex.I * ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ)) = 1) ∧
        Tendsto (fun n ↦ √(z n) * forcedBesselJ g 0 (-(z n))) atTop (𝓝 l)) ↔
          l ∈ Icc (1 / √(π * (5 / 4))) (1 / √(π * (3 / 4))) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel, ?_,
    slowOscillatingForcing_aligned_bessel_cluster_iff⟩
  exact (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower

end Josephson

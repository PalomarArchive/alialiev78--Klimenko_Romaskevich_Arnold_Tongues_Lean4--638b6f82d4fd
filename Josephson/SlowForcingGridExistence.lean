module

public import Josephson.SlowForcingAdjacencies
import Josephson.PhaseGridZeros
import Mathlib.Tactic

/-! An adjacency close to each sufficiently late zero of the modulated cosine. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

/-- Each sufficiently late zero of the leading cosine has a boundary
coincidence within any prescribed phase tolerance. -/
theorem slowOscillatingForcing_adjacency_exists_near_phase_grid {μ ε : ℝ}
    (hμ : 0 < μ) (k : ℤ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℝ, 0 < z ∧
      forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0 =
        forcedPhaseBias slowOscillatingForcing (μ * z) μ k π ∧
      |z * responsePrimitive slowOscillatingForcing (π / 2) +
        (k : ℝ) * (π / 2) - π / 4 - ((n : ℝ) * π + π / 2)| < ε := by
  let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  let q := (k : ℝ) * (π / 2) - π / 4
  let H (z : ℝ) := √z * (V π z - V 0 z)
  let A (z : ℝ) := 2 * slowOscillatingEnvelope z
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  have hcont (x : ℝ) : Continuous (V x) :=
    slowOscillatingForcing_continuous_phaseBias_scaled hμ k x
  have hH : Continuous H := continuous_sqrt.mul ((hcont π).sub (hcont 0))
  have hc : 0 < √(1 / π) := sqrt_pos.2 (one_div_pos.2 pi_pos)
  have hA (z : ℝ) : √(1 / π) ≤ A z := by
    dsimp only [A]
    linarith only [slowOscillatingEnvelope_lower z, hc]
  have hlim : Tendsto (fun z : ℝ ↦ H z - A z * cos (z * p + q)) atTop (𝓝 0) := by
    simpa only [H, V, A, p, q, ← add_sub_assoc, mul_assoc] using
      slowOscillatingForcing_modulated_signed_gap hμ k
  obtain ⟨N, hN⟩ := exists_zero_near_cosine_grid hH hp hc hε hA hlim
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨z, hz, hzero, hnear⟩ := hN n hn
  have heq : V 0 z = V π z :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sqrt_pos.2 hz).ne')).symm
  refine ⟨z, hz, heq, ?_⟩
  simpa only [p, q, ← add_sub_assoc] using hnear

end Josephson

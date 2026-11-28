module

public import Josephson.PhaseGridZeros
public import Josephson.SlowForcingAdjacencies
import Mathlib.Tactic

/-! Asymptotic spacing of a sequence of adjacencies for the slow oscillating forcing. -/

@[expose] public section

open Filter Real
open scoped Topology

namespace Josephson

/-- One adjacency can be selected from each sufficiently late phase cell of the
modulated forcing. The selected amplitudes approach their predicted centers and
their successive spacings converge in both rescaled and physical amplitude. -/
theorem slowOscillatingForcing_adjacency_grid_spacing {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let p := responsePrimitive slowOscillatingForcing (π / 2)
    let q := (k : ℝ) * (π / 2) - π / 4
    let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
    ∃ N : ℕ, ∃ z : ℕ → ℝ, StrictMono z ∧ Tendsto z atTop atTop ∧
      (∀ n, 0 < z n ∧ V 0 (z n) = V π (z n) ∧
        ((↑(n + N) : ℝ) * π - q) / p < z n ∧ z n < ((↑(n + 1 + N) : ℝ) * π - q) / p ∧
        ∀ x, ForcedReturns slowOscillatingForcing (μ * z n) μ k x (V 0 (z n))) ∧
      Tendsto (fun n ↦ z n - (((↑(n + N) : ℝ) * π + π / 2 - q) / p)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 (π / p)) ∧
      Tendsto (fun n ↦ μ * z (n + 1) - μ * z n) atTop (𝓝 (μ * (π / p))) := by
  intro p q V
  let H (z : ℝ) := √z * (V π z - V 0 z)
  let A (z : ℝ) := 2 * slowOscillatingEnvelope z
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  have hcont (x : ℝ) : Continuous (V x) := slowOscillatingForcing_continuous_phaseBias_scaled hμ k x
  have hH : Continuous H := continuous_sqrt.mul ((hcont π).sub (hcont 0))
  have ha : 0 < √(1 / π) := sqrt_pos.2 (one_div_pos.2 pi_pos)
  have hA (z : ℝ) : √(1 / π) ≤ A z := by
    dsimp only [A]
    linarith only [slowOscillatingEnvelope_lower z, ha]
  have hloc : Tendsto (fun z : ℝ ↦ H z - A z * cos (z * p + q)) atTop (𝓝 0) := by
    simpa only [H, V, A, p, q, ← add_sub_assoc, mul_assoc] using
      slowOscillatingForcing_modulated_signed_gap hμ k
  have hlim : Tendsto (fun z : ℝ ↦ H z - A z * cos (p * z + q)) atTop (𝓝 0) := by
    simpa only [mul_comm p] using hloc
  obtain ⟨N, x, hmono, hxTop, hcell, hcenter, hspacing⟩ :=
    exists_strictMono_phase_grid_zeros hH hp ha (Eventually.of_forall hA) hlim
  obtain ⟨D, hD⟩ := eventually_atTop.mp (hxTop.eventually (eventually_gt_atTop 0))
  let z (n : ℕ) := x (n + D)
  have hshift : Tendsto (fun n : ℕ ↦ n + D) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n D) tendsto_id
  have hpos (n : ℕ) : 0 < z n := hD _ (by omega)
  have hbound (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
    (slowOscillatingForcing_bound t).trans (by norm_num)
  have hspacing' : Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 (π / p)) := by
    refine (hspacing.comp hshift).congr (fun n ↦ ?_)
    dsimp only [Function.comp_apply, z]
    rw [show n + D + 1 = n + 1 + D by omega]
  refine ⟨D + N, z, (fun i j hij ↦ hmono (by omega)), hxTop.comp hshift, ?_, ?_, hspacing', ?_⟩
  · intro n
    obtain ⟨hzero, hl, hr⟩ := hcell (n + D)
    have heq : V 0 (z n) = V π (z n) :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sqrt_pos.2 (hpos n)).ne')).symm
    refine ⟨hpos n, heq, ?_, ?_, ?_⟩
    · simpa only [z, Nat.add_assoc] using hl
    · simpa only [z, show n + 1 + (D + N) = n + D + 1 + N by omega] using hr
    · exact forced_coincident_bias_translation slowOscillatingForcing_lipschitz.continuous hbound
        slowOscillatingForcing_periodic slowOscillatingForcing_even slowOscillatingForcing_mean_zero
        hμ k heq
  · simpa only [Function.comp_def, z, Nat.add_assoc] using hcenter.comp hshift
  · simpa only [mul_sub] using hspacing'.const_mul μ

end Josephson

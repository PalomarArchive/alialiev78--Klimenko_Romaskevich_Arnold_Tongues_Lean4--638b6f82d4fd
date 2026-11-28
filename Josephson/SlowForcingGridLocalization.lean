module

public import Josephson.SlowForcingModulatedBoundaries
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Localization of late adjacencies for the slowly oscillating forcing. -/

@[expose] public section

open Filter Real
open scoped Topology

namespace Josephson

/-- On the nonnegative half-line, a cosine zero is within π/2 times the
absolute cosine of the given point. -/
theorem exists_nat_cosine_zero_near {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ n : ℕ, |θ - ((n : ℝ) * π + π / 2)| ≤ (π / 2) * |cos θ| := by
  let n : ℕ := ⌊θ / π⌋₊
  have hlo : (n : ℝ) * π ≤ θ := (le_div_iff₀ pi_pos).mp
    (Nat.floor_le (div_nonneg hθ pi_pos.le))
  have hhi : θ < ((n : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one _)
  have hd : |θ - ((n : ℝ) * π + π / 2)| ≤ π / 2 :=
    abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hs : |sin (θ - ((n : ℝ) * π + π / 2))| = |cos θ| := by
    rw [show θ - ((n : ℝ) * π + π / 2) = θ - π / 2 - (n : ℝ) * π by ring,
      sin_sub_nat_mul_pi, sin_sub_pi_div_two, abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h := mul_le_mul_of_nonneg_left (mul_abs_le_abs_sin hd) pi_div_two_pos.le
  rw [hs, show π / 2 * (2 / π * |θ - ((n : ℝ) * π + π / 2)|) =
      |θ - ((n : ℝ) * π + π / 2)| by field_simp [pi_ne_zero]] at h
  exact ⟨n, h⟩

/-- Every sufficiently late adjacency of the slowly oscillating forcing has
phase arbitrarily close to a nonnegative-index zero of the leading cosine. -/
theorem slowOscillatingForcing_adjacency_near_phase_grid {μ : ℝ} (hμ : 0 < μ) (k : ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Z > 0, ∀ z ≥ Z,
      forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0 =
        forcedPhaseBias slowOscillatingForcing (μ * z) μ k π →
      ∃ n : ℕ, |z * responsePrimitive slowOscillatingForcing (π / 2) +
        (k : ℝ) * (π / 2) - π / 4 - ((n : ℝ) * π + π / 2)| < ε := by
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  let θ (z : ℝ) := z * p + (k : ℝ) * (π / 2) - π / 4
  let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
  let P (z : ℝ) := slowOscillatingEnvelope z * cos (θ z)
  let d := ε / (π / 2)
  have hd : 0 < d := div_pos hε pi_div_two_pos
  let c := (2 / μ) * √(1 / π)
  have hc₀ : 0 < √(1 / π) := sqrt_pos.mpr (one_div_pos.mpr pi_pos)
  have hc : 0 < c := mul_pos (div_pos two_pos hμ) hc₀
  have hwidth : Tendsto (fun z : ℝ ↦
      √z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) - (2 / μ) * |P z|)
      atTop (𝓝 0) := (slowOscillatingForcing_modulated_width_midpoint hμ k).1
  have herr : ∀ᶠ z : ℝ in atTop,
      abs (√z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) - (2 / μ) * |P z|) <
        c * d := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hwidth (c * d) (mul_pos hc hd)
  obtain ⟨B, hB⟩ := eventually_atTop.mp herr
  let Z := max (max 1 B) ((π / 4 - (k : ℝ) * (π / 2)) / p)
  have hZ : 0 < Z := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Z, hZ, fun z hz hadj ↦ ?_⟩
  have hθ : 0 ≤ θ z := by
    have hlarge := (div_le_iff₀ hp).mp ((le_max_right _ _).trans hz)
    unfold θ
    linarith only [hlarge]
  have hV : V 0 z = V π z := hadj
  have he := hB z ((le_max_right _ _).trans ((le_max_left _ _).trans hz))
  have hE := slowOscillatingEnvelope_lower z
  have hEpos : 0 < slowOscillatingEnvelope z := hc₀.trans_le hE
  have he' : (2 / μ) * (slowOscillatingEnvelope z * |cos (θ z)|) < c * d := by
    simpa only [hV, max_self, min_self, sub_self, zero_div, mul_zero, zero_sub, abs_neg, P,
      abs_mul, abs_abs, abs_of_pos (div_pos two_pos hμ), abs_of_pos hEpos] using he
  have hprod : c * |cos (θ z)| ≤ (2 / μ) * (slowOscillatingEnvelope z * |cos (θ z)|) := by
    rw [show c * |cos (θ z)| = (2 / μ) * (√(1 / π) * |cos (θ z)|) by unfold c; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (abs_nonneg _)) (by positivity)
  have hcos : |cos (θ z)| < d := (mul_lt_mul_iff_right₀ hc).mp (hprod.trans_lt he')
  obtain ⟨n, hn⟩ := exists_nat_cosine_zero_near hθ
  refine ⟨n, hn.trans_lt ((mul_lt_mul_of_pos_left hcos pi_div_two_pos).trans_eq ?_)⟩
  exact mul_div_cancel₀ ε pi_div_two_pos.ne'

end Josephson

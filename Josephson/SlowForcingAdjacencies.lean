module

public import Josephson.SlowForcingModulatedBoundaries
public import Josephson.ForcedTongues
import Josephson.ForcedBiasAmplitudeContinuity
import Mathlib.Tactic

/-! The modulated forcing has arbitrarily late coincidences of the two tongue boundaries. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

private theorem exists_slowOscillatingForcing_phase (k : ℤ) (θ R : ℝ) :
    ∃ z > R, cos (z * responsePrimitive slowOscillatingForcing (π / 2) +
      (k : ℝ) * (π / 2) - π / 4) = cos θ := by
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  let w := θ - (k : ℝ) * (π / 2) + π / 4
  let z (n : ℕ) := ((n : ℝ) * (2 * π) + w) / p
  have hz : Tendsto z atTop atTop := by
    apply Tendsto.atTop_div_const hp
    apply tendsto_atTop_add_const_right _ w
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity)
  obtain ⟨n, hn⟩ := (hz.eventually (eventually_gt_atTop R)).exists
  refine ⟨z n, hn, ?_⟩
  change cos (z n * p + (k : ℝ) * (π / 2) - π / 4) = cos θ
  dsimp only [z]
  rw [div_mul_cancel₀ _ hp.ne', show (n : ℝ) * (2 * π) + w + (k : ℝ) * (π / 2) - π / 4 =
      θ + (n : ℝ) * (2 * π) by dsimp only [w]; ring, cos_add_nat_mul_two_pi]

/-- A fixed phase branch is continuous in the rescaled frequency. -/
theorem slowOscillatingForcing_continuous_phaseBias_scaled {μ : ℝ} (hμ : 0 < μ)
    (k : ℤ) (x : ℝ) :
    Continuous (fun z : ℝ ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k x) :=
  (forcedPhaseBias_lipschitz_amplitude (N := 2) hμ slowOscillatingForcing_lipschitz.continuous
    (fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num : (5 / 4 : ℝ) ≤ 2))
    slowOscillatingForcing_mean_zero k x).continuous.comp (continuous_const.mul continuous_id)

/-- Each ordering of the two boundary branches occurs at arbitrarily late frequencies. -/
theorem slowOscillatingForcing_modulated_boundary_signs {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let V := fun (x z : ℝ) ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
    ∀ R : ℝ, (∃ z > max R 0, V 0 z < V π z) ∧ (∃ z > max R 0, V π z < V 0 z) := by
  let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
  let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
    cos (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4)
  let D := fun z : ℝ ↦ V π z - V 0 z
  have hlim : Tendsto (fun z ↦ √z * D z - 2 * P z) atTop (𝓝 0) :=
    slowOscillatingForcing_modulated_signed_gap hμ k
  let c := √(1 / π)
  have hc : 0 < c := by dsimp only [c]; positivity
  have herr : ∀ᶠ z : ℝ in atTop, |√z * D z - 2 * P z| < c := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 hlim c hc
  obtain ⟨T, hT⟩ := eventually_atTop.1 herr
  change ∀ R : ℝ, (∃ z > max R 0, V 0 z < V π z) ∧ (∃ z > max R 0, V π z < V 0 z)
  intro R
  let W := max (max R 0) T
  obtain ⟨z₁, hz₁, hp₁⟩ := exists_slowOscillatingForcing_phase k 0 W
  obtain ⟨z₂, hz₂, hp₂⟩ := exists_slowOscillatingForcing_phase k π W
  have hlarge₁ : max R 0 < z₁ := (le_max_left _ _).trans_lt hz₁
  have hlarge₂ : max R 0 < z₂ := (le_max_left _ _).trans_lt hz₂
  have hP₁ : P z₁ = slowOscillatingEnvelope z₁ := by
    unfold P
    rw [hp₁, cos_zero, mul_one]
  have hP₂ : P z₂ = -slowOscillatingEnvelope z₂ := by
    unfold P
    rw [hp₂, cos_pi, mul_neg_one]
  refine ⟨⟨z₁, hlarge₁, ?_⟩, ⟨z₂, hlarge₂, ?_⟩⟩
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ (sqrt_nonneg z₁)
    have he₁ := (abs_lt.mp (hT _ ((le_max_right _ _).trans hz₁.le))).1
    rw [hP₁] at he₁
    linarith only [he₁, hc, slowOscillatingEnvelope_lower z₁]
  · apply sub_neg.mp
    apply neg_of_mul_neg_right _ (sqrt_nonneg z₂)
    have he₂ := (abs_lt.mp (hT _ ((le_max_right _ _).trans hz₂.le))).2
    rw [hP₂] at he₂
    linarith only [he₂, hc, slowOscillatingEnvelope_lower z₂]

/-- There are unbounded frequencies at which the two tongue boundaries meet. -/
theorem slowOscillatingForcing_modulated_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∀ R : ℝ, ∃ z > max R 0,
      forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0 =
        forcedPhaseBias slowOscillatingForcing (μ * z) μ k π ∧
      ∀ x, ForcedReturns slowOscillatingForcing (μ * z) μ k x
        (forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0) := by
  let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
  let D := fun z : ℝ ↦ V π z - V 0 z
  have hbound (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
    (slowOscillatingForcing_bound t).trans (by norm_num)
  have hcont (x : ℝ) : Continuous (V x) :=
    slowOscillatingForcing_continuous_phaseBias_scaled hμ k x
  have hD : Continuous D := (hcont π).sub (hcont 0)
  have hs := slowOscillatingForcing_modulated_boundary_signs hμ k
  intro R
  obtain ⟨z₁, hz₁, h₁⟩ := (hs R).1
  obtain ⟨z₂, hz₂, h₂⟩ := (hs z₁).2
  have h₁' : 0 ≤ D z₁ := (sub_pos.mpr h₁).le
  have h₂' : D z₂ ≤ 0 := (sub_neg.mpr h₂).le
  obtain ⟨z, hz, hDz⟩ := intermediate_value_Icc'
    ((le_max_left z₁ 0).trans hz₂.le) hD.continuousOn ⟨h₂', h₁'⟩
  have heq : V 0 z = V π z := (sub_eq_zero.mp hDz).symm
  exact ⟨z, hz₁.trans_le hz.1, heq,
    forced_coincident_bias_translation slowOscillatingForcing_lipschitz.continuous hbound
      slowOscillatingForcing_periodic slowOscillatingForcing_even slowOscillatingForcing_mean_zero
      hμ k heq⟩

end Josephson

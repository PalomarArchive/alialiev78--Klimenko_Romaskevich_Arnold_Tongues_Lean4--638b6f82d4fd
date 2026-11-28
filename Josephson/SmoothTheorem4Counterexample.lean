module

public import Josephson.ForcingStability
public import Josephson.SmoothAsymmetricForcing
public import Josephson.Theorem4Counterexample
import Mathlib.Tactic

/-! Smoothing preserves the obstruction to uniformity in Theorem 4. -/

@[expose] public section

open Filter Function MeasureTheory Real Set
open scoped Interval NNReal Topology

namespace Josephson

/-- The logarithmic coefficient printed in Theorem 4 still cannot be chosen
uniformly when the four forcing bounds are fixed and the forcings are real
analytic. A violation occurs already on the zero-phase, zero-turn branch. -/
theorem analyticForcing_violates_uniform_section5_bound :
    ¬ ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (g : ℝ → ℝ), (∀ t, AnalyticAt ℝ g t) → Periodic g period →
        (∀ t, g (-t) = g t) → (∫ t in (0 : ℝ)..period, g t) = 0 →
        (∀ t, |g t| ≤ 2) → LipschitzWith 2 g → ForcingSublevelBound g 4 12 →
        ∀ b μ : ℝ, 0 < μ → 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
          |forcedZeroReturnBias g b μ / μ + (1 / μ) * forcedBesselJ g 0 (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  rintro ⟨C₁, C₂, K₁, K₂, K₃, hC₁, hC₂, hK₁, hK₂, hK₃, hB⟩
  apply asymmetricForcing_violates_section5_bound
  refine ⟨C₁, C₂, K₁, K₂, K₃, hC₁, hC₂, hK₁, hK₂, hK₃, ?_⟩
  intro b μ hμ hb₁ hb₂
  let R : ℝ := (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ))
  let E (g : ℝ → ℝ) : ℝ :=
    forcedZeroReturnBias g b μ / μ + (1 / μ) * forcedBesselJ g 0 (-(b / μ))
  have hmatch : forcedZeroReturnBias asymmetricForcing b μ / μ + (1 / μ) / period *
      (∫ t in (0 : ℝ)..period, cos ((b / μ) * responsePrimitive asymmetricForcing t)) =
        E asymmetricForcing := by
    unfold E forcedBesselJ
    simp only [Int.cast_zero, zero_mul, neg_mul, zero_sub, neg_neg]
    ring
  rw [hmatch]
  change |E asymmetricForcing| ≤ R
  let K := (|b| + |b / μ| * period) / μ
  have hK : 0 ≤ K := div_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) period_pos.le)) hμ.le
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (K + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨hsmooth, hper, heven, hzero, hnorm, hLip, hsub⟩ := smoothAsymmetricForcing_hypotheses hε
  have hbound : |E (smoothAsymmetricForcing ε)| ≤ R :=
    hB _ (smoothAsymmetricForcing_analyticAt hε) hper heven hzero hnorm hLip hsub b μ hμ hb₁ hb₂
  have hclose : |E (smoothAsymmetricForcing ε) - E asymmetricForcing| ≤ K * ε :=
    forcedZeroReturnBias_bessel_abs_sub_le_of_forcing hμ hsmooth.continuous
      asymmetricForcing_lipschitz.continuous hnorm asymmetricForcing_bound hzero
      asymmetricForcing_mean_zero (fun t _ ↦ smoothAsymmetricForcing_abs_sub_le hε t) b
  have hδε : K * ε ≤ δ := by
    have heq : ε * (K + 1) = δ := (div_mul_cancel₀ δ (by positivity : K + 1 ≠ 0))
    nlinarith [hε.le]
  have hdiff := abs_sub_abs_le_abs_sub (E asymmetricForcing) (E (smoothAsymmetricForcing ε))
  rw [abs_sub_comm (E asymmetricForcing) (E (smoothAsymmetricForcing ε))] at hdiff
  linarith

/-- The same obstruction for the larger class of smooth forcings. -/
theorem smoothForcing_violates_uniform_section5_bound :
    ¬ ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → Periodic g period →
        (∀ t, g (-t) = g t) → (∫ t in (0 : ℝ)..period, g t) = 0 →
        (∀ t, |g t| ≤ 2) → LipschitzWith 2 g → ForcingSublevelBound g 4 12 →
        ∀ b μ : ℝ, 0 < μ → 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
          |forcedZeroReturnBias g b μ / μ + (1 / μ) * forcedBesselJ g 0 (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  rintro ⟨C₁, C₂, K₁, K₂, K₃, hC₁, hC₂, hK₁, hK₂, hK₃, hB⟩
  apply analyticForcing_violates_uniform_section5_bound
  refine ⟨C₁, C₂, K₁, K₂, K₃, hC₁, hC₂, hK₁, hK₂, hK₃, ?_⟩
  intro g hg
  exact hB g (show AnalyticOnNhd ℝ g univ from fun t _ ↦ hg t).contDiff

end Josephson

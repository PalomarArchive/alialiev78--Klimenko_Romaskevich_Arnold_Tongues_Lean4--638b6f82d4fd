module

public import Josephson.ForcedBesselGapRate
import Josephson.CenteredDifferenceDecay
import Josephson.ForcedBesselParameterDerivative
import Josephson.ForcedBiasAnalytic
import Josephson.ForcedGapCenteredDifference
import Mathlib.Tactic

/-! A fixed-damping derivative form of the corrected Section 5 gap estimate. -/

@[expose] public section

open Filter Function Real
open scoped Interval NNReal Topology

namespace Josephson

/-- The derivative of the signed bias gap approaches twice the Bessel
derivative on the inverse-square-root scale. The scaled error has an
explicit logarithmic-over-sixth-root bound. -/
theorem forcedBessel_gap_derivative_fixed_damping {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) :
    let D (z : ℝ) := forcedPhaseBias g (μ * z) μ k π - forcedPhaseBias g (μ * z) μ k 0
    let J (z : ℝ) := forcedBesselJ g k (-z)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : ℝ in atTop,
      |√z * (deriv D z - 2 * deriv J z)| ≤ C * ((1 + log z) / z ^ (1 / 6 : ℝ))) ∧
      Tendsto (fun z : ℝ ↦ √z * (deriv D z - 2 * deriv J z)) atTop (𝓝 0) := by
  intro D J
  let R (z : ℝ) := D z - 2 * J z
  let N : ℝ≥0 := ⟨L₁, h₁.le⟩
  have hN : ∀ t, |g t| ≤ (N : ℝ) := hgN
  obtain ⟨K, Z, hK, _, hbound⟩ :=
    forcedBessel_gap_rate_fixed_damping h₀ h₁ h₂ h₃ hg hgper hgeven hgN hgzero hsub hμ k
  have hRbound (z : ℝ) (hz : Z ≤ z) : |R z| ≤ K * ((1 + log z) / z) := (hbound z hz).1
  obtain ⟨C, hC, hcenter⟩ :=
    forcedBessel_gap_residual_centered_difference_cubic hμ hg.continuous hN hgzero k
  have hV (x z : ℝ) : DifferentiableAt ℝ (fun v : ℝ ↦ forcedPhaseBias g (μ * v) μ k x) z :=
    (analyticAt_forcedPhaseBias hμ hg.continuous hN hgzero k x (μ * z)).differentiableAt.comp z
      ((hasDerivAt_id z).const_mul μ).differentiableAt
  have hD (z : ℝ) : DifferentiableAt ℝ D z := (hV π z).sub (hV 0 z)
  have hJ (z : ℝ) : DifferentiableAt ℝ J z :=
    (hasDerivAt_forcedBesselJ_neg hg.continuous k z).differentiableAt
  have hderiv (z : ℝ) : deriv R z = deriv D z - 2 * deriv J z :=
    (((hD z).hasDerivAt).sub ((hJ z).hasDerivAt.const_mul 2)).deriv.trans (by ring)
  refine ⟨⟨4 * K + C / 2, by positivity, ?_⟩, ?_⟩
  · exact (eventually_abs_sqrt_mul_deriv_le_of_centered_difference (F := R) hK.le hC hRbound
      hcenter).mono (fun z hz ↦ by simpa only [hderiv] using hz)
  · exact (tendsto_sqrt_mul_deriv_of_centered_difference (F := R) hK.le hC hRbound hcenter).congr
      (fun z ↦ by rw [hderiv])

end Josephson

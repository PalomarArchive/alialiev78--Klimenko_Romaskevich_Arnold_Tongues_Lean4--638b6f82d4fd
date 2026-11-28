module

public import Josephson.OneSidedBesselProfile
public import Josephson.OneSidedForcingZeros
public import Josephson.ForcingSharpness
import Josephson.LipschitzStationaryPhase
import Josephson.StationaryZeros
import Mathlib.Tactic

/-! Stationary phase and return-bias profiles for Lipschitz forcing with one-sided slopes. -/

@[expose] public section

open Filter Function Real Set
open scoped BigOperators Interval NNReal Topology

namespace Josephson

/-- A Lipschitz forcing with one-sided derivatives at its zeros has a
stationary-phase expansion with one contribution from each side of each
zero. The linear sublevel bound both gives finitely many zeros and excludes
vanishing one-sided slopes. -/
theorem forcedBesselJ_oneSided_stationary_phase {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (hgper : Periodic g period)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hslopes : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t ∧
      DifferentiableWithinAt ℝ g (Ici t) t) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - oneSidedBesselProfile g k s z)
        atTop (𝓝 0) := by
  obtain ⟨a, ha, hga, _⟩ := exists_nonzero_period_start_of_sublevel hg h₀ hsub hgper
  obtain ⟨s', hs', hinner⟩ :=
    exists_forcingZeros_shifted_finset hg h₀ hsub hgper (Ioo_subset_Icc_self ha) hga
  obtain ⟨s, hs⟩ := exists_forcingZeros_canonical_finset hg h₀ hsub
  have hab : a ≤ a + period := le_add_of_nonneg_right period_pos.le
  have hL (t : ℝ) (ht : t ∈ s') :
      HasDerivWithinAt g (derivWithin g (Iic t) t) (Iic t) t ∧ derivWithin g (Iic t) t ≠ 0 := by
    have hz := ((hs' t).1 ht).2
    have hd := (hslopes t hz).1.hasDerivWithinAt
    exact ⟨hd, forcing_left_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper hz hd⟩
  have hR (t : ℝ) (ht : t ∈ s') :
      HasDerivWithinAt g (derivWithin g (Ici t) t) (Ici t) t ∧ derivWithin g (Ici t) t ≠ 0 := by
    have hz := ((hs' t).1 ht).2
    have hd := (hslopes t hz).2.hasDerivWithinAt
    exact ⟨hd, forcing_right_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper hz hd⟩
  have hc := lipschitz_stationary_phase_interval (responsePrimitive_deriv hg.continuous)
    hg (stationaryBesselAmplitude_lipschitz k) (fun t ↦ derivWithin g (Iic t) t)
    (fun t ↦ derivWithin g (Ici t) t) s' hab hs' (fun t ht ↦ ((hinner t).1 ht).1) hL hR
  have hj := oneSidedBesselProfile_of_complex hg.continuous hab k s' hc
  refine ⟨s, hs, hj.congr' (Eventually.of_forall fun z ↦ ?_)⟩
  change _ = √z * forcedBesselJ g k (-z) - oneSidedBesselProfile g k s z
  rw [forcedBesselJ_eq_shifted_integral hg.continuous hgper hgzero k z a]
  have hz : oneSidedBesselProfile g k s z = oneSidedBesselProfile g k s' z :=
    sum_periodic_forcingZeros_eq_shifted hgper
      (periodic_oneSidedBessel_summand hg.continuous hgper hgzero k z) ha hga hs hinner
  rw [hz]

/-- Equation (28) holds for a Lipschitz forcing differentiable at its zeros.
No differentiability away from the zeros is required. -/
theorem forcedBesselJ_stationary_phase_at_differentiable_zeros {g : ℝ → ℝ} {L : ℝ≥0}
    {L₀ L₃ : ℝ} (hg : LipschitzWith L g) (hgper : Periodic g period)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hdiff : ∀ t, g t = 0 → DifferentiableAt ℝ g t) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - stationaryBesselProfile g k s z)
        atTop (𝓝 0) := by
  obtain ⟨s, hs, hj⟩ := forcedBesselJ_oneSided_stationary_phase hg hgper hgzero h₀ h₃ hsub
    (fun t ht ↦ ⟨(hdiff t ht).differentiableWithinAt, (hdiff t ht).differentiableWithinAt⟩) k
  exact ⟨s, hs, hj.congr' (Eventually.of_forall fun z ↦ by
    rw [oneSidedBesselProfile_eq_of_differentiable (fun t ht ↦ hdiff t ((hs t).1 ht).2) k z])⟩

/-- Boundary profiles at fixed positive damping, including the contributions
from unequal one-sided slopes at zeros of an even forcing. -/
theorem forcedPhaseBias_oneSided_stationary_phase {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hslopes : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t ∧
      DifferentiableWithinAt ℝ g (Ici t) t) (hμ : 0 < μ) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k 0 / μ - (k : ℝ)) +
        (1 / μ) * oneSidedBesselProfile g k s (b / μ)) atTop (𝓝 0) ∧
      Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k π / μ - (k : ℝ)) -
        (1 / μ) * oneSidedBesselProfile g k s (b / μ)) atTop (𝓝 0) := by
  obtain ⟨s, hs, hj⟩ :=
    forcedBesselJ_oneSided_stationary_phase hg hgper hgzero h₀ h₃ hsub hslopes k
  exact ⟨s, hs, forcedPhaseBias_profiles_of_forcedBesselJ
    h₀ h₁ h₂ h₃ hg hgper hgeven hgN hgzero hsub hμ k _ hj⟩

end Josephson

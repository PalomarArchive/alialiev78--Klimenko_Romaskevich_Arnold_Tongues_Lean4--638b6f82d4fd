module

public import Josephson.OneSidedBesselProfile
import Josephson.LipschitzPhaseIntegration
import Josephson.LipschitzStationaryLocal
import Mathlib.Tactic

/-! Interior stationary points with Lipschitz phase derivative and two slopes. -/

@[expose] public section

open Filter Real Set
open scoped BigOperators Interval NNReal Topology

namespace Josephson

/-- Stationary phase with a Lipschitz phase derivative and amplitude.
At a critical point the two one-sided derivatives may differ. -/
theorem lipschitz_stationary_phase_interval {P F : ℝ → ℝ} {A : ℝ → ℂ} {LF LA : ℝ≥0}
    (hP : ∀ t, HasDerivAt P (F t) t) (hF : LipschitzWith LF F) (hA : LipschitzWith LA A)
    (mL mR : ℝ → ℝ) (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcrit : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ F t = 0)
    (hint : ∀ t ∈ s, t ∈ Ioo a b)
    (hL : ∀ t ∈ s, HasDerivWithinAt F (mL t) (Iic t) t ∧ mL t ≠ 0)
    (hR : ∀ t ∈ s, HasDerivWithinAt F (mR t) (Ici t) t ∧ mR t ≠ 0) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      ∑ t ∈ s, Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) *
        (stationarySideCoefficient A t (mL t) + stationarySideCoefficient A t (mR t)))
      atTop (𝓝 0) := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t ↦ (hP t).continuousAt
  have hderiv : deriv P = F := funext fun t ↦ (hP t).deriv
  have haway (a₀ b₀ : ℝ) (hab₀ : a₀ ≤ b₀) (hnez : ∀ t ∈ Icc a₀ b₀, deriv P t ≠ 0) :
      Tendsto (scaledPhaseIntegral P A a₀ b₀) atTop (𝓝 0) :=
    complex_nonstationary_phase_tendsto_of_lipschitzOn hab₀ hP hF.lipschitzOnWith
      hA.lipschitzOnWith (hderiv ▸ hnez)
  refine assemble_stationary_phase_of_coefficients hPc hA.continuous haway
    (fun t ↦ stationarySideCoefficient A t (mL t)) (fun t ↦ stationarySideCoefficient A t (mR t))
    s hab (by simpa only [hderiv] using hcrit) hint ?_
  intro t ht
  have hzero := ((hcrit t).1 ht).2
  have hl := hL t ht
  have hr := hR t ht
  obtain ⟨δL, hδL, hl⟩ := lipschitz_stationary_phase_left (r := 1) one_pos hP
    hF.lipschitzOnWith hA.lipschitzOnWith hzero hl.1 hl.2
  obtain ⟨δR, hδR, hr⟩ := lipschitz_stationary_phase_right (r := 1) one_pos hP
    hF.lipschitzOnWith hA.lipschitzOnWith hzero hr.1 hr.2
  refine ⟨min δL δR, lt_min hδL hδR, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · simpa only [scaledPhaseIntegral, stationarySideCoefficient, mul_assoc, mul_left_comm] using
      hl ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  · simpa only [scaledPhaseIntegral, stationarySideCoefficient, mul_assoc, mul_left_comm] using
      hr ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩

end Josephson

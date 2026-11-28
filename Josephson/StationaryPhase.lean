module

public import Josephson.StationaryPhaseGlobal
import Josephson.NonstationaryPhase
import Josephson.StationaryLocal
import Mathlib.Tactic

/-! The leading term of one-dimensional stationary phase on a compact interval. -/

@[expose] public section

open Filter Set Real
open scoped BigOperators Interval Topology

namespace Josephson

/-- An interval with finitely many interior nondegenerate critical points has
the sum of their leading stationary-phase contributions, with an error that
tends to zero after square-root scaling. -/
theorem stationary_phase_interval {P : ℝ → ℝ} {A : ℝ → ℂ} (hP : ContDiff ℝ 4 P)
    (hA : ContDiff ℝ 1 A) (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcrit : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ deriv P t = 0)
    (hint : ∀ t ∈ s, t ∈ Ioo a b)
    (hnondeg : ∀ t ∈ s, deriv (deriv P) t ≠ 0) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      ∑ t ∈ s, stationaryContribution P A z t) atTop (𝓝 0) := by
  refine assemble_stationary_phase hP.continuous hA.continuous ?_ ?_ s hab hcrit hint hnondeg
  · intro a₀ b₀ hab₀ haway
    change Tendsto (fun z : ℝ ↦ (√z : ℂ) *
      (∫ t in a₀..b₀, A t * Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)))) atTop (𝓝 0)
    simpa only [Complex.real_smul] using
      complex_nonstationary_phase_tendsto hab₀ (hP.of_le (by norm_num)) hA haway
  · intro t hzero hnon
    obtain ⟨δL, hδL, hL⟩ := stationary_phase_left hP hA hzero hnon
    obtain ⟨δR, hδR, hR⟩ := stationary_phase_right hP hA hzero hnon
    refine ⟨min δL δR, lt_min hδL hδR, fun ε hε ↦ ⟨?_, ?_⟩⟩
    · simpa only [scaledPhaseIntegral, stationaryHalfCoefficient, mul_assoc, mul_left_comm] using
        hL ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    · simpa only [scaledPhaseIntegral, stationaryHalfCoefficient, mul_assoc, mul_left_comm] using
        hR ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩

end Josephson

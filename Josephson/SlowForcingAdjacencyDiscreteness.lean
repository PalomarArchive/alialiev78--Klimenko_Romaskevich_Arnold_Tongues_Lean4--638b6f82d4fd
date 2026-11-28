module

public import Josephson.ForcedBiasAnalytic
public import Josephson.SlowForcingAdjacencies
import Mathlib.Tactic

/-! Analyticity and local finiteness of the slow forcing's boundary coincidences. -/

@[expose] public section

open Real Set

namespace Josephson

private theorem slowOscillatingForcing_bound_two (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
  (slowOscillatingForcing_bound t).trans (by norm_num)

/-- The prescribed-return bias for the slow forcing is real analytic in amplitude. -/
theorem analyticAt_slowOscillatingForcing_phaseBias {μ : ℝ} (hμ : 0 < μ)
    (k : ℤ) (x₀ b : ℝ) :
    AnalyticAt ℝ (fun b' ↦ forcedPhaseBias slowOscillatingForcing b' μ k x₀) b :=
  analyticAt_forcedPhaseBias (N := 2) hμ slowOscillatingForcing_lipschitz.continuous
    slowOscillatingForcing_bound_two slowOscillatingForcing_mean_zero k x₀ b

/-- At fixed positive μ and integer winding, the slow forcing's two boundary
branches meet in a closed discrete subset of the amplitude line. -/
theorem slowOscillatingForcing_closed_discrete_boundary_coincidences {μ : ℝ}
    (hμ : 0 < μ) (k : ℤ) :
    IsClosed {b : ℝ | forcedPhaseBias slowOscillatingForcing b μ k 0 =
      forcedPhaseBias slowOscillatingForcing b μ k π} ∧
    IsDiscrete {b : ℝ | forcedPhaseBias slowOscillatingForcing b μ k 0 =
      forcedPhaseBias slowOscillatingForcing b μ k π} := by
  apply closed_discrete_forced_boundary_coincidences (N := 2) hμ
    slowOscillatingForcing_lipschitz.continuous slowOscillatingForcing_bound_two
    slowOscillatingForcing_mean_zero k
  obtain ⟨z, _, hz⟩ := ((slowOscillatingForcing_modulated_boundary_signs hμ k) 0).1
  exact ⟨μ * z, hz.ne⟩

/-- Every compact amplitude interval contains finitely many boundary coincidences. -/
theorem slowOscillatingForcing_finite_boundary_coincidences_on_compact {μ : ℝ}
    (hμ : 0 < μ) (k : ℤ) {K : Set ℝ} (hK : IsCompact K) :
    {b : ℝ | b ∈ K ∧ forcedPhaseBias slowOscillatingForcing b μ k 0 =
      forcedPhaseBias slowOscillatingForcing b μ k π}.Finite := by
  obtain ⟨hc, hd⟩ := slowOscillatingForcing_closed_discrete_boundary_coincidences hμ k
  exact (hK.inter_right hc).finite (hd.mono inter_subset_right)

end Josephson

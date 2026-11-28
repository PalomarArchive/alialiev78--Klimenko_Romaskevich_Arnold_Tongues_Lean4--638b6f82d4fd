module

public import Josephson.SlowForcingAlignedCluster
import Josephson.BoundarySubsequenceLimit
import Mathlib.Tactic

/-! Exact aligned subsequential amplitudes of the two zero-winding boundaries. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

/-- At fixed positive damping, each aligned boundary branch attains the entire
Bessel amplitude interval scaled by `1 / μ`, with opposite signs on the two branches. -/
theorem slowOscillatingForcing_aligned_boundary_cluster_iff {μ x₀ : ℝ}
    (hμ : 0 < μ) (hx₀ : x₀ = 0 ∨ x₀ = π) (l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      (∀ n, Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1) ∧
      Tendsto (fun n ↦ √(z n) * (forcedPhaseBias slowOscillatingForcing (μ * z n) μ 0 x₀ / μ))
        atTop (𝓝 l)) ↔
      (if x₀ = 0 then -l else l) ∈
        Icc ((1 / √(π * (5 / 4))) / μ) ((1 / √(π * (3 / 4))) / μ) := by
  let c := (if x₀ = 0 then -l else l) * μ
  have hI : (if x₀ = 0 then -l else l) ∈
      Icc ((1 / √(π * (5 / 4))) / μ) ((1 / √(π * (3 / 4))) / μ) ↔
        c ∈ Icc (1 / √(π * (5 / 4))) (1 / √(π * (3 / 4))) := by
    rw [mem_Icc, mem_Icc, div_le_iff₀ hμ, le_div_iff₀ hμ]
  have hzero (h : x₀ = 0) : -c / μ = l := by
    rw [neg_div, show c = -l * μ by simp [c, h], mul_div_cancel_right₀ _ hμ.ne', neg_neg]
  have hpi (h : x₀ = π) : c / μ = l := by
    rw [show c = l * μ by simp [c, h, pi_ne_zero], mul_div_cancel_right₀ _ hμ.ne']
  have hbound (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
    (slowOscillatingForcing_bound t).trans (by norm_num)
  rw [hI, ← slowOscillatingForcing_aligned_bessel_cluster_iff]
  constructor
  · rintro ⟨z, hz, hzTop, hphase, hlim⟩
    refine ⟨z, hz, hzTop, hphase, ?_⟩
    apply section5_bessel_subsequence_limit_of_boundary (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic
      slowOscillatingForcing_even hbound slowOscillatingForcing_mean_zero
      slowOscillatingForcing_sublevel hμ 0 hz hzTop
    rcases hx₀ with rfl | rfl
    · exact Or.inl (by simpa only [hzero rfl, Int.cast_zero, sub_zero] using hlim)
    · exact Or.inr (by simpa only [hpi rfl, Int.cast_zero, sub_zero] using hlim)
  · rintro ⟨z, hz, hzTop, hphase, hlim⟩
    obtain ⟨hleft, hright⟩ := section5_boundary_subsequence_limit
      (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic
      slowOscillatingForcing_even hbound slowOscillatingForcing_mean_zero
      slowOscillatingForcing_sublevel hμ 0 hz hzTop hlim
    refine ⟨z, hz, hzTop, hphase, ?_⟩
    rcases hx₀ with rfl | rfl
    · simpa only [hzero rfl, Int.cast_zero, sub_zero] using hleft
    · simpa only [hpi rfl, Int.cast_zero, sub_zero] using hright

end Josephson

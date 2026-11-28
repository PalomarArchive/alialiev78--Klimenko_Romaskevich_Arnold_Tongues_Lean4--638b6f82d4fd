module

public import Josephson.SlowForcingBesselLimits
import Josephson.AlignedProfileObstruction
import Josephson.BoundarySubsequenceLimit
import Mathlib.Tactic

/-! The oscillating leading amplitude survives in the zero-winding boundaries. -/

@[expose] public section

open Filter Function Real
open scoped Interval Topology

namespace Josephson

/-- At any fixed positive damping, neither branch of the zero-winding
boundary admits a fixed sine and cosine profile at the central frequency. -/
theorem slowOscillatingForcing_no_fixed_boundary_profile {μ x₀ : ℝ} (hμ : 0 < μ)
    (hx₀ : x₀ = 0 ∨ x₀ = π) :
    ¬ ∃ A B : ℝ, Tendsto (fun b : ℝ ↦
      √(b / μ) * (forcedPhaseBias slowOscillatingForcing b μ 0 x₀ / μ) -
        (A * cos (b * (responsePrimitive slowOscillatingForcing (π / 2) / μ)) +
          B * sin (b * (responsePrimitive slowOscillatingForcing (π / 2) / μ)))) atTop (𝓝 0) := by
  let f (x b : ℝ) := √(b / μ) * (forcedPhaseBias slowOscillatingForcing b μ 0 x / μ)
  let p := responsePrimitive slowOscillatingForcing (π / 2) / μ
  let a₁ := (1 / √(π * (5 / 4)) : ℝ)
  let a₂ := (1 / √(π * (3 / 4)) : ℝ)
  obtain ⟨z₁, z₂, hz₁, hz₂, ht₁, ht₂, hp₁, hp₂, h₁, h₂⟩ :=
    slowOscillatingForcing_bessel_two_aligned_limits
  have hlim (z : ℕ → ℝ) (c : ℝ) (hz : ∀ n, 0 < z n) (ht : Tendsto z atTop atTop)
      (hJ : Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing 0 (-(z n)))
        atTop (𝓝 c)) :
      Tendsto (fun n ↦ f 0 (μ * z n)) atTop (𝓝 (-c / μ)) ∧
        Tendsto (fun n ↦ f π (μ * z n)) atTop (𝓝 (c / μ)) := by
    have hb (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
      (slowOscillatingForcing_bound t).trans (by norm_num)
    simpa only [f, mul_div_cancel_left₀ _ hμ.ne', Int.cast_zero, sub_zero] using
      section5_boundary_subsequence_limit (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic
        slowOscillatingForcing_even hb slowOscillatingForcing_mean_zero
        slowOscillatingForcing_sublevel hμ 0 hz ht hJ
  have hphase (z : ℕ → ℝ)
      (hp : ∀ n, Complex.exp
        (Complex.I * ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1) :
      ∀ n, Complex.exp (Complex.I * ((μ * z n * p : ℝ) : ℂ)) = 1 := by
    intro n
    have hcancel : μ * z n * p = z n * responsePrimitive slowOscillatingForcing (π / 2) := by
      dsimp [p]
      field_simp [hμ.ne']
    rw [hcancel, hp]
  have hne : a₁ / μ ≠ a₂ / μ := fun h ↦
    slowOscillatingForcing_bessel_limits_ne ((div_left_inj' hμ.ne').1 h)
  have hneg : -a₁ / μ ≠ -a₂ / μ := by
    rw [neg_div, neg_div]
    exact fun h ↦ hne (neg_injective h)
  obtain ⟨hL₁, hR₁⟩ := hlim z₁ a₁ hz₁ ht₁ h₁
  obtain ⟨hL₂, hR₂⟩ := hlim z₂ a₂ hz₂ ht₂ h₂
  rcases hx₀ with rfl | rfl
  · exact not_exists_aligned_harmonic_asymptotic (ht₁.const_mul_atTop hμ) (ht₂.const_mul_atTop hμ)
      hL₁ hL₂ (hphase z₁ hp₁) (hphase z₂ hp₂) hneg
  · exact not_exists_aligned_harmonic_asymptotic (ht₁.const_mul_atTop hμ) (ht₂.const_mul_atTop hμ)
      hR₁ hR₂ (hphase z₁ hp₁) (hphase z₂ hp₂) hne

/-- One admissible forcing refutes a fixed harmonic boundary expansion
in both phases and at every fixed positive damping. -/
theorem exists_admissible_forcing_without_fixed_boundary_profiles :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      ∀ μ > 0, ∀ x₀, x₀ = 0 ∨ x₀ = π →
        ¬ ∃ A B : ℝ, Tendsto (fun b : ℝ ↦
          √(b / μ) * (forcedPhaseBias g b μ 0 x₀ / μ) -
            (A * cos (b * (responsePrimitive g (π / 2) / μ)) +
              B * sin (b * (responsePrimitive g (π / 2) / μ)))) atTop (𝓝 0) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel, ?_,
    fun μ hμ x₀ hx₀ ↦ slowOscillatingForcing_no_fixed_boundary_profile hμ hx₀⟩
  exact (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower

end Josephson

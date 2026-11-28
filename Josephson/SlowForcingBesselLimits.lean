module

public import Josephson.SlowOscillatingForcing
public import Josephson.CorrectedBesselEstimate
import Josephson.AlignedProfileObstruction
import Josephson.BesselBlowupLimit
import Josephson.SlowForcingBlowup
import Josephson.StationaryFrequencySequences
import Mathlib.Tactic

/-! Distinct leading amplitudes at the same phase for an admissible forcing. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval NNReal Topology

namespace Josephson

/-- The slow oscillating forcing has exactly two zeros in the canonical
period. -/
theorem slowOscillatingForcing_canonical_zeros {t : ℝ} (ht : t ∈ Ico (0 : ℝ) period) :
    slowOscillatingForcing t = 0 ↔ t = π / 2 ∨ t = 3 * π / 2 := by
  have hhalf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) π) (hzero : slowOscillatingForcing x = 0) :
      x = π / 2 := by
    by_cases h : x ≤ π / 2
    · have hl := (slowOscillatingForcing_center_size (u := π / 2 - x)
        (by linarith) (by linarith [hx.1])).1
      rw [sub_sub_cancel, hzero, abs_zero] at hl
      linarith
    · have hr := (slowOscillatingForcing_center_size (u := x - π / 2)
        (by linarith) (by linarith [hx.2])).2
      rw [add_sub_cancel, hzero, abs_zero] at hr
      linarith
  have hsecond : slowOscillatingForcing (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, slowOscillatingForcing_antiperiodic,
      slowOscillatingForcing_zero, neg_zero]
  constructor
  · intro hz
    by_cases hu : t ≤ π
    · exact Or.inl (hhalf t ⟨ht.1, hu⟩ hz)
    · have htπ : t - π ∈ Icc (0 : ℝ) π := by
        refine ⟨by linarith, ?_⟩
        have htop := ht.2
        unfold period at htop
        linarith
      have h := slowOscillatingForcing_antiperiodic (t - π)
      rw [sub_add_cancel, hz, eq_comm, neg_eq_zero] at h
      exact Or.inr (by linarith [hhalf (t - π) htπ h])
  · rintro (rfl | rfl)
    · exact slowOscillatingForcing_zero
    · exact hsecond

theorem slowOscillatingForcing_second_critical_value :
    responsePrimitive slowOscillatingForcing (3 * π / 2) =
      -responsePrimitive slowOscillatingForcing (π / 2) := by
  rw [show 3 * π / 2 = -(π / 2) + period by unfold period; ring,
    responsePrimitive_periodic slowOscillatingForcing_lipschitz.continuous
      slowOscillatingForcing_periodic slowOscillatingForcing_mean_zero,
    responsePrimitive_odd_of_even slowOscillatingForcing_even]

/-- The limiting modulation along an aligned sequence determines the Bessel amplitude. -/
theorem slowOscillatingForcing_aligned_bessel_limit_of_modulation {z : ℕ → ℝ} {c : ℝ}
    (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hphase : ∀ n, Complex.exp (Complex.I *
      ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1)
    (hslow : Tendsto (fun n ↦ sin (log (1 + |log ((√(z n))⁻¹)|))) atTop (𝓝 c)) :
    Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing 0 (-(z n))) atTop
      (𝓝 (1 / √(π * (1 + c / 4)))) := by
  have hscale : Tendsto (fun n ↦ (√(z n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hzTop)
  have hlower (u : ℝ) (hu : |u| ≤ π / 2) :
      (1 / 4 : ℝ) * |u| ≤ |slowOscillatingForcing (π / 2 + u)| := by
    rcases le_total 0 u with hu₀ | hu₀
    · rw [abs_of_nonneg hu₀] at hu ⊢
      exact (slowOscillatingForcing_center_size hu₀ hu).2
    · rw [abs_of_nonpos hu₀] at hu ⊢
      simpa only [sub_neg_eq_add] using
        (slowOscillatingForcing_center_size (neg_nonneg.mpr hu₀) hu).1
  have hc : -1 ≤ c := ge_of_tendsto' hslow fun _ ↦ neg_one_le_sin _
  have hd : 0 < 1 + c / 4 := by linarith
  have hblowup (y : ℝ) :
      Tendsto (fun n ↦ √(z n) * slowOscillatingForcing (π / 2 + y / √(z n)))
        atTop (𝓝 (-(1 + c / 4) * y)) := by
    have hpos (n : ℕ) : 0 < (√(z n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (hz n))
    refine (slowForcing_tendsto_scaled hpos hscale hslow y).congr' (Eventually.of_forall fun n ↦ ?_)
    rw [show (√(z n))⁻¹ * y = y / √(z n) by ring, div_inv_eq_mul, mul_comm]
  exact tendsto_aligned_bessel_of_linear_blowup slowOscillatingForcing_lipschitz
    slowOscillatingForcing_periodic slowOscillatingForcing_mean_zero slowOscillatingForcing_even
    slowOscillatingForcing_zero (by norm_num) hlower hd hz hzTop hphase hblowup

/-- Select an aligned sequence with a prescribed limit of the slowly
varying multiplier. -/
theorem slowOscillatingForcing_aligned_bessel_limit (q : ℝ) (hq : 0 ≤ q) :
    ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      (∀ n, Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1) ∧
      Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing 0 (-(z n))) atTop
        (𝓝 (1 / √(π * (1 + sin q / 4)))) := by
  have hp : 0 < responsePrimitive slowOscillatingForcing (π / 2) :=
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower
  obtain ⟨z, hz, hzTop, _, hphase, hslow⟩ := exists_stationary_frequency_sequence_exp hp hq
  exact ⟨z, hz, hzTop, hphase, slowOscillatingForcing_aligned_bessel_limit_of_modulation
    hz hzTop hphase hslow⟩

/-- The same central phase yields two different nonzero leading amplitudes. -/
theorem slowOscillatingForcing_bessel_two_aligned_limits :
    ∃ z₁ z₂ : ℕ → ℝ, (∀ n, 0 < z₁ n) ∧ (∀ n, 0 < z₂ n) ∧
      Tendsto z₁ atTop atTop ∧ Tendsto z₂ atTop atTop ∧
      (∀ n, Complex.exp (Complex.I *
        ((z₁ n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1) ∧
      (∀ n, Complex.exp (Complex.I *
        ((z₂ n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1) ∧
      Tendsto (fun n ↦ √(z₁ n) * forcedBesselJ slowOscillatingForcing 0 (-(z₁ n))) atTop
        (𝓝 (1 / √(π * (5 / 4)))) ∧
      Tendsto (fun n ↦ √(z₂ n) * forcedBesselJ slowOscillatingForcing 0 (-(z₂ n))) atTop
        (𝓝 (1 / √(π * (3 / 4)))) := by
  obtain ⟨z₁, hz₁, hz₁T, ha₁, h₁⟩ :=
    slowOscillatingForcing_aligned_bessel_limit (π / 2) (by positivity)
  obtain ⟨z₂, hz₂, hz₂T, ha₂, h₂⟩ :=
    slowOscillatingForcing_aligned_bessel_limit (3 * π / 2) (by positivity)
  refine ⟨z₁, z₂, hz₁, hz₂, hz₁T, hz₂T, ha₁, ha₂, ?_, ?_⟩
  · have hcoeff : (1 + sin (π / 2) / 4 : ℝ) = 5 / 4 := by rw [sin_pi_div_two]; norm_num
    simpa only [hcoeff] using h₁
  · have hsin : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    have hcoeff : (1 + sin (3 * π / 2) / 4 : ℝ) = 3 / 4 := by rw [hsin]; norm_num
    simpa only [hcoeff] using h₂

theorem slowOscillatingForcing_bessel_limits_ne :
    (1 / √(π * (5 / 4)) : ℝ) ≠ 1 / √(π * (3 / 4)) := by
  have hlt : (π * (3 / 4) : ℝ) < π * (5 / 4) := by
    linarith [pi_pos]
  exact ne_of_lt (one_div_lt_one_div_of_lt (sqrt_pos.mpr (by positivity))
    (sqrt_lt_sqrt (by positivity) hlt))

/-- There is no pair of fixed sine and cosine coefficients at the central
frequency, even though the forcing obeys the quantitative sublevel bound. -/
theorem slowOscillatingForcing_no_fixed_bessel_profile :
    ¬ ∃ A B : ℝ, Tendsto (fun z : ℝ ↦ √z * forcedBesselJ slowOscillatingForcing 0 (-z) -
      (A * cos (z * responsePrimitive slowOscillatingForcing (π / 2)) +
        B * sin (z * responsePrimitive slowOscillatingForcing (π / 2)))) atTop (𝓝 0) := by
  obtain ⟨z₁, z₂, _, _, hz₁, hz₂, ha₁, ha₂, h₁, h₂⟩ := slowOscillatingForcing_bessel_two_aligned_limits
  exact not_exists_aligned_harmonic_asymptotic hz₁ hz₂ h₁ h₂ ha₁ ha₂
    slowOscillatingForcing_bessel_limits_ne

/-- A counterexample to a fixed harmonic leading term in the Lipschitz
sublevel class, for the explicit slow oscillating example. -/
theorem exists_admissible_forcing_without_fixed_bessel_profile :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      ¬ ∃ A B : ℝ, Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g 0 (-z) -
        (A * cos (z * responsePrimitive g (π / 2)) +
          B * sin (z * responsePrimitive g (π / 2)))) atTop (𝓝 0) := by
  refine ⟨slowOscillatingForcing, slowOscillatingForcing_periodic, slowOscillatingForcing_even,
    slowOscillatingForcing_mean_zero, fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num),
    slowOscillatingForcing_lipschitz, slowOscillatingForcing_sublevel, ?_,
    slowOscillatingForcing_no_fixed_bessel_profile⟩
  exact (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower

end Josephson

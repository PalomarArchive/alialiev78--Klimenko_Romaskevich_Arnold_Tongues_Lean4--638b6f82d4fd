module

public import Josephson.ForcingSharpness
import Mathlib.Tactic

/-! Subsequence limits of the fixed-phase boundary biases. -/

@[expose] public section

open Filter Function Real
open scoped Interval Topology

namespace Josephson

/-- The errors in the two normalized boundary biases vanish at the
inverse-square-root scale along any sequence of frequencies tending to infinity. -/
theorem section5_boundary_subsequence_residual {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop) :
    Tendsto (fun n ↦ √(z n) * (forcedPhaseBias g (μ * z n) μ k 0 / μ - (k : ℝ) +
      (1 / μ) * forcedBesselJ g k (-(z n)))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ √(z n) * (forcedPhaseBias g (μ * z n) μ k π / μ - (k : ℝ) -
        (1 / μ) * forcedBesselJ g k (-(z n)))) atTop (𝓝 0) := by
  obtain ⟨hzero, hpi⟩ := section5_bessel_fixed_damping h₀ h₁ h₂ h₃ hg hgper hgeven hgN hgzero hsub hμ k
  have hbTop : Tendsto (fun n ↦ μ * z n) atTop atTop := hzTop.const_mul_atTop hμ
  have hfreq (n : ℕ) : μ * z n / μ = z n := mul_div_cancel_left₀ _ hμ.ne'
  have hμsqrt : 0 < √μ := sqrt_pos.mpr hμ
  have hnormalize {err : ℕ → ℝ}
      (h : Tendsto (fun n ↦ √(μ * z n) * err n) atTop (𝓝 0)) :
      Tendsto (fun n ↦ √(z n) * err n) atTop (𝓝 0) := by
    have hscaled := h.const_mul (√μ)⁻¹
    rw [mul_zero] at hscaled
    refine hscaled.congr (fun n ↦ ?_)
    rw [sqrt_mul' μ (hz n).le, mul_assoc (√μ) (√(z n)), ← mul_assoc,
      inv_mul_cancel₀ hμsqrt.ne', one_mul]
  exact ⟨hnormalize (by simpa only [Function.comp_def, hfreq] using hzero.comp hbTop),
    hnormalize (by simpa only [Function.comp_def, hfreq] using hpi.comp hbTop)⟩

/-- At fixed damping, a subsequential limit of the scaled generalized Bessel
integral gives opposite limits for the two scaled boundary biases. -/
theorem section5_boundary_subsequence_limit {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ c : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hJ : Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop (𝓝 c)) :
    Tendsto (fun n ↦ √(z n) * (forcedPhaseBias g (μ * z n) μ k 0 / μ - (k : ℝ)))
        atTop (𝓝 (-c / μ)) ∧
      Tendsto (fun n ↦ √(z n) * (forcedPhaseBias g (μ * z n) μ k π / μ - (k : ℝ)))
        atTop (𝓝 (c / μ)) := by
  obtain ⟨hzero, hpi⟩ := section5_boundary_subsequence_residual h₀ h₁ h₂ h₃ hg hgper hgeven
    hgN hgzero hsub hμ k hz hzTop
  let J : ℕ → ℝ := fun n ↦ forcedBesselJ g k (-(z n))
  let A (x₀ : ℝ) (n : ℕ) : ℝ := forcedPhaseBias g (μ * z n) μ k x₀ / μ - (k : ℝ)
  have hmain : Tendsto (fun n ↦ (1 / μ) * (√(z n) * J n)) atTop (𝓝 ((1 / μ) * c)) :=
    hJ.const_mul (1 / μ)
  constructor
  · have h := hzero.sub hmain
    rw [show (0 : ℝ) - (1 / μ) * c = -c / μ by ring] at h
    refine h.congr (fun n ↦ ?_)
    change √(z n) * (A 0 n + (1 / μ) * J n) - (1 / μ) * (√(z n) * J n) = √(z n) * A 0 n
    ring
  · have h := hpi.add hmain
    rw [show (0 : ℝ) + (1 / μ) * c = c / μ by ring] at h
    refine h.congr (fun n ↦ ?_)
    change √(z n) * (A π n - (1 / μ) * J n) + (1 / μ) * (√(z n) * J n) = √(z n) * A π n
    ring

/-- Conversely, either scaled boundary limit determines the scaled generalized
Bessel limit along the same sequence of frequencies. -/
theorem section5_bessel_subsequence_limit_of_boundary {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ c : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (h : Tendsto (fun n ↦ √(z n) * (forcedPhaseBias g (μ * z n) μ k 0 / μ - (k : ℝ)))
        atTop (𝓝 (-c / μ)) ∨
      Tendsto (fun n ↦ √(z n) * (forcedPhaseBias g (μ * z n) μ k π / μ - (k : ℝ)))
        atTop (𝓝 (c / μ))) :
    Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop (𝓝 c) := by
  obtain ⟨hzero, hpi⟩ := section5_boundary_subsequence_residual h₀ h₁ h₂ h₃ hg hgper hgeven
    hgN hgzero hsub hμ k hz hzTop
  let J : ℕ → ℝ := fun n ↦ forcedBesselJ g k (-(z n))
  let A (x₀ : ℝ) (n : ℕ) : ℝ := forcedPhaseBias g (μ * z n) μ k x₀ / μ - (k : ℝ)
  rcases h with h | h
  · have hh := (hzero.sub h).const_mul μ
    rw [show μ * (0 - -c / μ) = c by field_simp [hμ.ne']; ring] at hh
    refine hh.congr (fun n ↦ ?_)
    change μ * (√(z n) * (A 0 n + (1 / μ) * J n) - √(z n) * A 0 n) = √(z n) * J n
    field_simp [hμ.ne']
    ring
  · have hh := (h.sub hpi).const_mul μ
    rw [show μ * (c / μ - 0) = c by field_simp [hμ.ne']; ring] at hh
    refine hh.congr (fun n ↦ ?_)
    change μ * (√(z n) * A π n - √(z n) * (A π n - (1 / μ) * J n)) = √(z n) * J n
    field_simp [hμ.ne']
    ring

end Josephson

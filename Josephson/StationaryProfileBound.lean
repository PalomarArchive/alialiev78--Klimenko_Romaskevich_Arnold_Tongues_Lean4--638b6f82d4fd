module

public import Josephson.OneSidedBesselProfile
import Josephson.ForcingSlopeMass
import Mathlib.Tactic

/-! A uniform bound for the leading term with one-sided forcing slopes. -/

@[expose] public section

open Function Real Set
open scoped BigOperators NNReal

namespace Josephson

private theorem stationarySideBesselTerm_sq_le (g : ℝ → ℝ) (k : ℤ) (z t d : ℝ) :
    stationarySideBesselTerm g k z t d ^ 2 ≤ |d|⁻¹ / (4 * period) := by
  unfold stationarySideBesselTerm
  rw [div_pow, mul_pow, sq_sqrt (mul_nonneg period_pos.le (abs_nonneg d))]
  have hcos (x : ℝ) : cos x ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_cos_le_one x)
  calc
    _ ≤ 1 / (((2 : ℕ) : ℝ) ^ 2 * (period * |d|)) :=
      div_le_div_of_nonneg_right (hcos _)
        (mul_nonneg (sq_nonneg _) (mul_nonneg period_pos.le (abs_nonneg d)))
    _ = |d|⁻¹ / (4 * period) := by
      rw [div_eq_mul_inv, mul_inv, mul_inv, one_mul, div_eq_mul_inv, mul_inv]
      norm_num
      ring

/-- Inverse one-sided slope mass bounds the absolute value of the stationary profile
uniformly in its frequency and order. -/
theorem abs_oneSidedBesselProfile_le {g : ℝ → ℝ} {M : ℝ}
    (k : ℤ) (s : Finset ℝ) (z : ℝ) (hM : 0 ≤ M)
    (hmass : ∑ t ∈ s, (|derivWithin g (Iic t) t|⁻¹ + |derivWithin g (Ici t) t|⁻¹) ≤ M) :
    |oneSidedBesselProfile g k s z| ≤ √((s.card : ℝ) * M / (period + period)) := by
  let f (t : ℝ) := stationarySideBesselTerm g k z t (derivWithin g (Iic t) t) +
    stationarySideBesselTerm g k z t (derivWithin g (Ici t) t)
  have hpair (t : ℝ) : f t ^ 2 ≤
      (|derivWithin g (Iic t) t|⁻¹ + |derivWithin g (Ici t) t|⁻¹) / (period + period) := by
    let d₁ := derivWithin g (Iic t) t
    let d₂ := derivWithin g (Ici t) t
    let l := stationarySideBesselTerm g k z t d₁
    let r := stationarySideBesselTerm g k z t d₂
    change (l + r) ^ 2 ≤ (|d₁|⁻¹ + |d₂|⁻¹) / (period + period)
    calc
      _ ≤ 2 * (l ^ 2 + r ^ 2) := by nlinarith only [sq_nonneg (l - r)]
      _ ≤ 2 * (|d₁|⁻¹ / (4 * period) + |d₂|⁻¹ / (4 * period)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (stationarySideBesselTerm_sq_le g k z t d₁)
          (stationarySideBesselTerm_sq_le g k z t d₂)) (by norm_num)
      _ = _ := by ring
  have hperiod : 0 ≤ period + period := add_nonneg period_pos.le period_pos.le
  apply (Real.le_sqrt (abs_nonneg _) (div_nonneg (mul_nonneg (by positivity) hM) hperiod)).mpr
  rw [sq_abs]
  change (∑ t ∈ s, f t) ^ 2 ≤ (s.card : ℝ) * M / (period + period)
  calc
    _ ≤ (s.card : ℝ) * ∑ t ∈ s, f t ^ 2 := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ ↦ (1 : ℝ))
    _ ≤ (s.card : ℝ) * ∑ t ∈ s,
        (|derivWithin g (Iic t) t|⁻¹ + |derivWithin g (Ici t) t|⁻¹) / (period + period) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hpair t) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass hperiod)
        (by positivity)

/-- For the zeros in one period, the linear sublevel constant controls the
stationary profile uniformly in its frequency and order. -/
theorem abs_oneSidedBesselProfile_le_of_sublevel {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (hgper : Periodic g period)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hslopes : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t ∧
      DifferentiableWithinAt ℝ g (Ici t) t)
    (k : ℤ) (s : Finset ℝ) (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Ico 0 period ∧ g t = 0)
    (z : ℝ) :
    |oneSidedBesselProfile g k s z| ≤ √((s.card : ℝ) * L₃ / (period + period)) :=
  abs_oneSidedBesselProfile_le k s z h₃.le
    (oneSided_forcingSlopeMass_le_of_sublevel h₀ h₃ hg hsub hgper s hs
      (fun t ht ↦ (hslopes t ht).1) (fun t ht ↦ (hslopes t ht).2))

end Josephson

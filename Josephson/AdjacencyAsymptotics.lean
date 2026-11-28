module

public import Josephson.BesselBoundaryAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Quantitative localization of large-amplitude coincidences of the boundaries. -/

@[expose] public section

open Real

namespace Josephson

private theorem exists_int_mul_pi_near (x : ℝ) :
    ∃ m : ℤ, |x - (m : ℝ) * π| ≤ (π / 2) * |sin x| := by
  let m : ℤ := ⌊(x + π / 2) / π⌋
  have hlow := Int.sub_floor_div_mul_nonneg (x + π / 2) pi_pos
  have hhigh := Int.sub_floor_div_mul_lt (x + π / 2) pi_pos
  change 0 ≤ x + π / 2 - (m : ℝ) * π at hlow
  change x + π / 2 - (m : ℝ) * π < π at hhigh
  have hsmall : |x - (m : ℝ) * π| ≤ π / 2 :=
    abs_le.mpr ⟨by linarith only [hlow], by linarith only [hhigh]⟩
  have hJ := mul_abs_le_abs_sin hsmall
  have hs : |sin (x - (m : ℝ) * π)| = |sin x| := by
    rw [sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hs] at hJ
  refine ⟨m, ?_⟩
  have h := mul_le_mul_of_nonneg_left hJ (show 0 ≤ π / 2 by positivity)
  have hcancel : π / 2 * (2 / π * |x - (m : ℝ) * π|) = |x - (m : ℝ) * π| := by
    field_simp [pi_ne_zero]
  rwa [hcancel] at h

/-- At fixed order and damping, every sufficiently large adjacency lies
within a shrinking neighbourhood of a zero of the leading cosine. -/
theorem adjacency_near_phase_grid_of_zero
    (h : BesselHarmonicExpansion 0) {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ b ≥ B,
      phaseBias b μ k 0 = phaseBias b μ k π →
      ∃ m : ℤ, |b / μ + (k : ℝ) * (π / 2) - 3 * π / 4 - (m : ℝ) * π| ≤ C / √b := by
  obtain ⟨B, K, hB, hK, hbound⟩ := boundary_bias_trigonometric_asymptotic_of_zero h hμ k
  let A := √(2 / (π * μ))
  have hA : 0 < A := by unfold A; positivity
  let C := (π / 2) * (K / A)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨B, C, hB, hC, fun b hb hadj ↦ ?_⟩
  have hb₀ : 0 < b := hB.trans_le hb
  have hs : 0 < √b := sqrt_pos.2 hb₀
  let θ := b / μ + (k : ℝ) * (π / 2) - 3 * π / 4
  let Q := √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)
  let X := phaseBias b μ k 0 / μ - (k : ℝ)
  obtain ⟨hp, hm⟩ := hbound b hb
  change |X + Q| ≤ K / b at hp
  rw [← hadj] at hm
  change |X - Q| ≤ K / b at hm
  have hQ : |Q| ≤ K / b := by
    have htri := abs_add_le (X + Q) (-(X - Q))
    rw [show X + Q + -(X - Q) = 2 * Q by ring, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith only [htri, hp, hm]
  have hphase : cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4) = -sin θ := by
    rw [show -(b / μ) - (k : ℝ) * (π / 2) + π / 4 = -(θ + π / 2) by unfold θ; ring,
      cos_neg, cos_add_pi_div_two]
  have hamp : √(2 / (π * b * μ)) = A / √b := by
    rw [show 2 / (π * b * μ) = (2 / (π * μ)) / b by ring,
      sqrt_div (x := 2 / (π * μ)) (by positivity)]
  unfold Q at hQ
  rw [hphase, hamp, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hA.le hs.le)] at hQ
  have hsin : |sin θ| ≤ (K / A) / √b := by
    have h := mul_le_mul_of_nonneg_right hQ hs.le
    have hp : (A / √b * |sin θ|) * √b = |sin θ| * A := by field_simp [hs.ne']
    have hm : K / b * √b = K / √b := by
      field_simp [hb₀.ne', hs.ne']
      linear_combination K * sq_sqrt hb₀.le
    rw [hp, hm] at h
    exact ((le_div_iff₀ hA).mpr h).trans_eq (by ring)
  obtain ⟨m, hm⟩ := exists_int_mul_pi_near θ
  refine ⟨m, hm.trans ((mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq ?_)⟩
  unfold C
  ring

end Josephson

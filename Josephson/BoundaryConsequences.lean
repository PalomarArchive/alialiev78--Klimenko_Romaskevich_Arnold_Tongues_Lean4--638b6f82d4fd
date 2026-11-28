module

public import Josephson.Estimates
public import Josephson.Tongues
import Mathlib.Tactic

/-! Quantitative consequences of the Bessel approximation for pairs of boundary biases. -/

@[expose] public section

open Real Set
open scoped Topology

namespace Josephson

/-- The signed gap between the two return biases approximates twice the Bessel
term. Its sign specifies which bias is the right endpoint of the section. -/
theorem boundary_gap_estimate {b μ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (hk : |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ)) (hb : 4 * μ ≤ b) :
    |(phaseBias b μ k π - phaseBias b μ k 0) / μ -
      (2 / μ) * besselJ k (-(b / μ))| ≤ (2 / b) * (200000 + 200000 / μ ^ 3) := by
  obtain ⟨h₀, hπ⟩ := bessel_estimate_no_log hμ hk hb
  rw [show (phaseBias b μ k π - phaseBias b μ k 0) / μ -
      (2 / μ) * besselJ k (-(b / μ)) =
    (phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ))) -
      (phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ))) by ring]
  exact (abs_sub_le_abs_add ..).trans ((add_le_add hπ h₀).trans_eq (by ring))

/-- The width and the midpoint of the integer rotation section have separate
error bounds, with cancellation of the leading Bessel terms in the midpoint. -/
theorem tongue_width_midpoint_estimate {b μ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (hk : |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ)) (hb : 4 * μ ≤ b) :
    abs ((max (phaseBias b μ k 0) (phaseBias b μ k π) -
        min (phaseBias b μ k 0) (phaseBias b μ k π)) / μ -
      (2 / μ) * |besselJ k (-(b / μ))|) ≤ (2 / b) * (200000 + 200000 / μ ^ 3) ∧
    |(phaseBias b μ k 0 + phaseBias b μ k π) / (2 * μ) - (k : ℝ)| ≤
      (1 / b) * (200000 + 200000 / μ ^ 3) := by
  constructor
  · have hgap := boundary_gap_estimate hμ hk hb
    have h := abs_abs_sub_abs_le_abs_sub
      ((phaseBias b μ k π - phaseBias b μ k 0) / μ)
      ((2 / μ) * besselJ k (-(b / μ)))
    rw [abs_div, abs_of_pos hμ, abs_mul, abs_of_pos (div_pos (by norm_num) hμ)] at h
    rw [max_sub_min_eq_abs]
    exact h.trans hgap
  · obtain ⟨h₀, hπ⟩ := bessel_estimate_no_log hμ hk hb
    rw [show (phaseBias b μ k 0 + phaseBias b μ k π) / (2 * μ) - (k : ℝ) =
        (1 / 2) * ((phaseBias b μ k 0 / μ - (k : ℝ) +
          (1 / μ) * besselJ k (-(b / μ))) +
        (phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ)))) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add h₀ hπ))
      (by norm_num)).trans_eq (by ring)

private theorem boundary_gap_estimate_scaled {z μ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (hz : 4 ≤ z) (hk : 2 * (|(k : ℝ) * μ| + 1) ≤ μ * √z) :
    |√z * (phaseBias (μ * z) μ k π - phaseBias (μ * z) μ k 0) -
      2 * (√z * besselJ k (-z))| ≤ 400000 * (1 + 1 / μ ^ 3) / √z := by
  have hz₀ : 0 < z := by linarith
  have hs : 0 < √z := sqrt_pos.2 hz₀
  have hroot : √(μ * z * μ) = μ * √z := by
    rw [show μ * z * μ = μ ^ 2 * z by ring, sqrt_mul (sq_nonneg μ), sqrt_sq hμ.le]
  have hsmall : |(k : ℝ) * μ| + 1 ≤ 1 / 2 * √((μ * z) * μ) := by
    rw [hroot]
    linarith only [hk]
  have hlarge : 4 * μ ≤ μ * z := by linarith only [mul_le_mul_of_nonneg_left hz hμ.le]
  have hmain := boundary_gap_estimate hμ hsmall hlarge
  rw [mul_div_cancel_left₀ _ hμ.ne'] at hmain
  let D := phaseBias (μ * z) μ k π - phaseBias (μ * z) μ k 0
  let J := besselJ k (-z)
  have hscale : √z * D - 2 * (√z * J) = (√z * μ) * (D / μ - (2 / μ) * J) := by
    field_simp [hμ.ne']
  change |√z * D - 2 * (√z * J)| ≤ _
  rw [hscale, abs_mul, abs_of_pos (mul_pos hs hμ)]
  refine (mul_le_mul_of_nonneg_left hmain (mul_nonneg hs.le hμ.le)).trans_eq ?_
  let s := √z
  have hsq : s ^ 2 = z := sq_sqrt hz₀.le
  have hs₀ : 0 < s := hs
  change s * μ * (2 / (μ * z) * (200000 + 200000 / μ ^ 3)) =
    400000 * (1 + 1 / μ ^ 3) / s
  rw [← hsq]
  field_simp [hs₀.ne', hμ.ne']
  ring

/-- A signed oscillation bound of order `z⁻¹ᐟ²` for the Bessel integral gives
arbitrarily late strict inequalities in both directions for the boundary biases. -/
theorem boundary_bias_signed_peaks {μ : ℝ} (hμ : 0 < μ) (k : ℤ)
    (hbessel : ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ,
      (∃ z > R, c < √z * besselJ k (-z)) ∧
      (∃ z > R, √z * besselJ k (-z) < -c)) :
    ∀ R : ℝ,
      (∃ b > max R 0, phaseBias b μ k 0 < phaseBias b μ k π) ∧
      (∃ b > max R 0, phaseBias b μ k π < phaseBias b μ k 0) := by
  obtain ⟨c, hc, hosc⟩ := hbessel
  intro R
  let A := 2 * (|(k : ℝ) * μ| + 1) / μ
  let C := 400000 * (1 + 1 / μ ^ 3)
  let M := 2 + |R / μ| + A + C / c
  have ha : 0 ≤ A := by positivity
  have hC : 0 ≤ C := by positivity
  have hb : 0 ≤ C / c := div_nonneg hC hc.le
  have hm₂ : 2 ≤ M := by unfold M; linarith [abs_nonneg (R / μ)]
  have hmA : A ≤ M := by unfold M; linarith [abs_nonneg (R / μ)]
  have hmC : C / c ≤ M := by unfold M; linarith [abs_nonneg (R / μ)]
  have hmR : R / μ ≤ M := (le_abs_self _).trans (by unfold M; linarith)
  have aux (z : ℝ) (hz : M ^ 2 < z) :
      max R 0 < μ * z ∧
      |√z * (phaseBias (μ * z) μ k π - phaseBias (μ * z) μ k 0) -
         2 * (√z * besselJ k (-z))| ≤ c := by
    have hM : 0 ≤ M := by linarith
    have hz₄ : 4 ≤ z := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm₂ 2
      norm_num at h
      exact h.trans hz.le
    have hz₀ : 0 < z := by linarith
    have hs : 0 < √z := sqrt_pos.2 hz₀
    have hsm : M < √z := by
      rw [← sqrt_sq hM]
      exact sqrt_lt_sqrt (sq_nonneg M) hz
    have hzm : M < z := by
      have h := le_mul_of_one_le_right hM (show 1 ≤ M by linarith)
      rw [← pow_two] at h
      exact h.trans_lt hz
    have hcheck : 2 * (|(k : ℝ) * μ| + 1) ≤ μ * √z := by
      have hh := (div_le_iff₀ hμ).mp (hmA.trans hsm.le : A ≤ √z)
      simpa only [mul_comm] using hh
    refine ⟨max_lt_iff.mpr ⟨?_, mul_pos hμ hz₀⟩,
      (boundary_gap_estimate_scaled hμ hz₄ hcheck).trans ?_⟩
    · simpa only [mul_comm] using (div_lt_iff₀ hμ).mp (hmR.trans_lt hzm)
    · have hh : C / c ≤ √z := hmC.trans hsm.le
      exact (div_le_iff₀ hs).mpr (by simpa only [C, mul_comm] using (div_le_iff₀ hc).mp hh)
  obtain ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, h₂⟩⟩ := hosc (M ^ 2)
  have hpos₁ : 0 < z₁ := (sq_nonneg M).trans_lt hz₁
  have hpos₂ : 0 < z₂ := (sq_nonneg M).trans_lt hz₂
  refine ⟨⟨μ * z₁, (aux _ hz₁).1, ?_⟩, ⟨μ * z₂, (aux _ hz₂).1, ?_⟩⟩
  · apply sub_pos.mp
    apply pos_of_mul_pos_right _ (sqrt_pos.2 hpos₁).le
    linarith only [h₁, (abs_le.mp (aux _ hz₁).2).1, hc]
  · apply sub_neg.mp
    apply neg_of_mul_neg_right _ (sqrt_pos.2 hpos₂).le
    linarith only [h₂, (abs_le.mp (aux _ hz₂).2).2, hc]

/-- If the boundary biases are continuous, unbounded sign changes of their
difference yield an unbounded set of adjacencies. The lift at each such
parameter is translation by `k` turns. -/
theorem adjacencies_of_boundary_signs {μ : ℝ} (hμ : 0 < μ) (k : ℤ)
    (hc₀ : Continuous (fun b ↦ phaseBias b μ k 0))
    (hcπ : Continuous (fun b ↦ phaseBias b μ k π))
    (h : ∀ R : ℝ,
      (∃ b > max R 0, phaseBias b μ k 0 < phaseBias b μ k π) ∧
      (∃ b > max R 0, phaseBias b μ k π < phaseBias b μ k 0)) :
    ∀ R : ℝ, ∃ b > max R 0,
      phaseBias b μ k 0 = phaseBias b μ k π ∧
      ∀ x : ℝ, Returns b μ k x (phaseBias b μ k 0) := by
  intro R
  obtain ⟨b₀, hb₀, h₀⟩ := (h R).1
  obtain ⟨b₁, hb₁, h₁⟩ := (h b₀).2
  have hb : b₀ < b₁ := (le_max_left _ _).trans_lt hb₁
  let d : ℝ → ℝ := fun b ↦ phaseBias b μ k π - phaseBias b μ k 0
  have hd : Continuous d := hcπ.sub hc₀
  have hcod : (0 : ℝ) ∈ Icc (d b₁) (d b₀) :=
    ⟨(sub_neg.mpr h₁).le, (sub_pos.mpr h₀).le⟩
  obtain ⟨b, hdom, heq⟩ := intermediate_value_Icc' hb.le hd.continuousOn hcod
  have he : phaseBias b μ k 0 = phaseBias b μ k π := (sub_eq_zero.mp heq).symm
  exact ⟨b, hb₀.trans_le hdom.1, he, coincident_bias_translation hμ k he⟩

end Josephson

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# A logarithmic-residue obstruction to the uniform Section 5 estimate

For fixed positive inverse damping, the coefficient obtained by dividing
a remainder by `log z / z` eliminates the two constant terms of the proposed
bound. The resulting condition cannot hold uniformly in inverse damping
when the logarithmic coefficient is quadratic.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace Josephson

/-- The normalized shape of Theorem 4 at rotation zero, in `q = 1/μ`,
`z = b/μ`. -/
def Section5LogRemainderBound (error : ℝ → ℝ → ℝ) : Prop :=
  ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
    ∀ q z : ℝ, 0 < q → 1 ≤ C₁ * √z / q → C₂ ≤ z →
      |error q z| ≤ q / z * (K₁ + K₂ * q ^ 3 + K₃ * log z)

/-- A nonzero quadratic coefficient of `log z / z` excludes the uniform
Section 5 remainder bound. The limit in the hypothesis holds separately
for each fixed inverse damping. -/
theorem no_section5_bound_of_logarithmic_bias_residue {error : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hresidue : ∀ q, 0 < q →
      Tendsto (fun z ↦ error q z * (z / log z)) atTop (𝓝 (-c * q ^ 2))) :
    ¬ Section5LogRemainderBound error := by
  rintro ⟨C₁, C₂, K₁, K₂, K₃, hC₁, _, _, _, hK₃, hBound⟩
  let q := (K₃ + 1) / c
  have hq : 0 < q := by dsimp [q]; positivity
  have hcq : c * q = K₃ + 1 := by dsimp [q]; field_simp [hc.ne']
  have hK : q * K₃ < c * q ^ 2 := by
    calc
      _ < q * (K₃ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hq
      _ = _ := by rw [← hcq]; ring
  have hlarge : ∀ᶠ z : ℝ in atTop,
      1 < z ∧ 1 ≤ C₁ * √z / q ∧ C₂ ≤ z := by
    filter_upwards [eventually_ge_atTop (max (max (2 : ℝ) C₂) ((q / C₁) ^ 2))] with z hz
    have hz₂ : 2 ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hz)
    have hs : q / C₁ ≤ √z := by
      rw [← sqrt_sq (div_nonneg hq.le hC₁.le)]
      exact sqrt_le_sqrt ((le_max_right _ _).trans hz)
    refine ⟨lt_of_lt_of_le one_lt_two hz₂, ?_, (le_max_right _ _).trans ((le_max_left _ _).trans hz)⟩
    apply (le_div_iff₀ hq).mpr
    rw [one_mul, mul_comm C₁]
    exact (div_le_iff₀ hC₁).mp hs
  have hL : Tendsto (fun z ↦ |error q z| * (z / log z)) atTop (𝓝 (c * q ^ 2)) := by
    have hs : Tendsto (fun z ↦ |error q z * (z / log z)|) atTop (𝓝 (c * q ^ 2)) := by
      have hh := continuous_abs.continuousAt.tendsto.comp (hresidue q hq)
      rw [show |-c * q ^ 2| = c * q ^ 2 by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]] at hh
      exact hh
    apply hs.congr'
    filter_upwards [hlarge] with z hz
    rw [abs_mul, abs_of_nonneg (div_nonneg (zero_lt_one.trans hz.1).le (log_pos hz.1).le)]
  have hU : Tendsto (fun z ↦ q * (K₁ + K₂ * q ^ 3) / log z + q * K₃) atTop
      (𝓝 (q * K₃)) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul
      (q * (K₁ + K₂ * q ^ 3))
    simpa only [Function.comp_apply, mul_zero, zero_add, ← div_eq_mul_inv] using
      h.add_const (q * K₃)
  apply (not_le_of_gt hK)
  apply le_of_tendsto_of_tendsto hL hU
  filter_upwards [hlarge] with z hz
  have hlog : 0 < log z := log_pos hz.1
  have hz₀ : 0 < z := zero_lt_one.trans hz.1
  calc
    _ ≤ (q / z * (K₁ + K₂ * q ^ 3 + K₃ * log z)) * (z / log z) :=
      mul_le_mul_of_nonneg_right (hBound q z hq hz.2.1 hz.2.2) (by positivity)
    _ = _ := by
      field_simp [hz₀.ne', hlog.ne']

/-- Combine a second-order estimate with the signed mean of the regularizer. -/
theorem no_section5_bound_of_signed_mean_residue {error : ℝ → ℝ → ℝ} {mean : ℝ → ℝ}
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hmean : Tendsto (fun z ↦ mean z * (z / log z)) atTop (𝓝 (-c)))
    (hsecond : ∀ q, 0 < q → ∃ C : ℝ, ∀ᶠ z in atTop,
      |error q z - q ^ 2 / (2 * T) * mean z| ≤ C / z) :
    ¬ Section5LogRemainderBound error := by
  apply no_section5_bound_of_logarithmic_bias_residue (div_pos hc (by positivity : 0 < 2 * T))
  intro q hq
  obtain ⟨C, hC⟩ := hsecond q hq
  let A := q ^ 2 / (2 * T)
  have hzero : Tendsto (fun z ↦ (error q z - A * mean z) * (z / log z)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun z : ℝ ↦ C / log z)
    · filter_upwards [hC, eventually_ge_atTop (2 : ℝ)] with z hz hz₂
      have h₁ : 0 < z := by linarith only [hz₂]
      have h₂ : 0 < log z := log_pos (by linarith only [hz₂])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg h₁.le h₂.le)]
      exact (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ z / log z)).trans_eq
        (by field_simp [h₁.ne', h₂.ne'])
    · simpa only [Function.comp_apply, mul_zero, ← div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  have hs := hzero.add (hmean.const_mul A)
  have ht : 0 + A * -c = -(c / (2 * T)) * q ^ 2 := by dsimp [A]; ring
  rw [ht] at hs
  apply hs.congr
  intro z
  ring

end Josephson

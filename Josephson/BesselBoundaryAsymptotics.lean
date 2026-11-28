module

public import Josephson.BesselOrderAsymptotics
public import Josephson.Estimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The leading trigonometric profile of both boundary biases at fixed damping. -/

@[expose] public section

open Real Filter
open scoped Topology

namespace Josephson

private theorem normalized_amplitude {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    (1 / μ) * (√(2 / π) / √(b / μ)) = √(2 / (π * b * μ)) := by
  have hm : 0 < √(b * μ) := by positivity
  have hz : √(b / μ) = √(b * μ) / μ := by
    rw [show b / μ = (b * μ) / μ ^ 2 by field_simp,
      sqrt_div (by positivity), sqrt_sq hμ.le]
  calc
    _ = √(2 / π) / √(b * μ) := by rw [hz]; field_simp [hm.ne']
    _ = _ := by
      rw [show 2 / (π * b * μ) = (2 / π) / (b * μ) by ring,
        sqrt_div (x := 2 / π) (by positivity)]

/-- At fixed positive damping, the two normalized boundary biases have
opposite leading oscillations. This combines the sign conventions of (8)
and (9) with the stronger inverse-amplitude error. -/
theorem boundary_bias_trigonometric_asymptotic_of_zero
    (h : BesselHarmonicExpansion 0) {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ b ≥ B,
      |phaseBias b μ k 0 / μ - (k : ℝ) +
        √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)| ≤ C / b ∧
      |phaseBias b μ k π / μ - (k : ℝ) -
        √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)| ≤ C / b := by
  obtain ⟨D, hD, hBessel⟩ := besselJ_negative_argument_exact_asymptotic_of_zero h k
  let s := 2 * (|(k : ℝ) * μ| + 1)
  let B := max (4 * μ) (s ^ 2 / μ)
  let C := (200000 + 200000 / μ ^ 3) + D
  have hs : 0 ≤ s := by unfold s; positivity
  have hB : 0 < B := (show 0 < 4 * μ by positivity).trans_le (le_max_left _ _)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨B, C, hB, hC, fun b hb ↦ ?_⟩
  have hb₀ := hB.trans_le hb
  have hbig : 4 * μ ≤ b := (le_max_left _ _).trans hb
  have hsmall : |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ) := by
    have hp : s ^ 2 ≤ b * μ := (div_le_iff₀ hμ).mp ((le_max_right _ _).trans hb)
    have hh := sqrt_le_sqrt hp
    rw [sqrt_sq hs] at hh
    unfold s at hh
    linarith
  have he := bessel_estimate_no_log hμ hsmall hbig
  have hz : 1 ≤ b / μ := (le_div_iff₀ hμ).mpr (by linarith)
  have hz₀ : 0 < b / μ := div_pos hb₀ hμ
  have hz₁ : 1 ≤ √(b / μ) := by simpa only [sqrt_one] using sqrt_le_sqrt hz
  let θ := -(b / μ) - (k : ℝ) * (π / 2) + π / 4
  let P := √(2 / π) / √(b / μ) * cos θ
  let Q := √(2 / (π * b * μ)) * cos θ
  have hPQ : (1 / μ) * P = Q := by
    unfold P Q
    rw [← mul_assoc, normalized_amplitude hb₀ hμ]
  have hneg : |Q - (1 / μ) * besselJ k (-(b / μ))| ≤ D / b := by
    rw [abs_sub_comm, ← hPQ, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / μ)]
    calc
      _ ≤ (1 / μ) * (D / ((b / μ) * √(b / μ))) :=
        mul_le_mul_of_nonneg_left (hBessel (b / μ) hz) (by positivity)
      _ ≤ (1 / μ) * (D / (b / μ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left hD hz₀
        exact le_mul_of_one_le_right hz₀.le hz₁
      _ = _ := by field_simp [hμ.ne', hb₀.ne']
  have hpos : |(1 / μ) * besselJ k (-(b / μ)) - Q| ≤ D / b := by
    rwa [abs_sub_comm]
  change |phaseBias b μ k 0 / μ - (k : ℝ) + Q| ≤ C / b ∧
    |phaseBias b μ k π / μ - (k : ℝ) - Q| ≤ C / b
  constructor
  · have hh := abs_add_le
      (phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ)))
      (Q - (1 / μ) * besselJ k (-(b / μ)))
    rw [show phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ)) +
        (Q - (1 / μ) * besselJ k (-(b / μ))) = phaseBias b μ k 0 / μ - (k : ℝ) + Q by ring] at hh
    exact hh.trans ((add_le_add he.1 hneg).trans_eq (by unfold C; ring))
  · have hh := abs_add_le
      (phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ)))
      ((1 / μ) * besselJ k (-(b / μ)) - Q)
    rw [show phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ)) +
        ((1 / μ) * besselJ k (-(b / μ)) - Q) = phaseBias b μ k π / μ - (k : ℝ) - Q by ring] at hh
    exact hh.trans ((add_le_add he.2 hpos).trans_eq (by unfold C; ring))


/-- For order zero at unit damping, the phase printed in arXiv v3's (10)
cannot approximate the zero-phase bias with a logarithmic error of order
`1 / b`, for either choice of the leading sign. -/
theorem boundary_bias_printed_phase_false_of_zero
    (h : BesselHarmonicExpansion 0) (σ : ℝ) :
    ¬ ∃ B C : ℝ, ∀ b ≥ B,
      |phaseBias b 1 0 0 - σ * √(2 / (π * b)) * cos (b + π / 4)| ≤
        C * (log b / b) := by
  rintro ⟨B', D, hw⟩
  obtain ⟨B, C, _, _, hc⟩ :=
    boundary_bias_trigonometric_asymptotic_of_zero h (μ := 1) one_pos 0
  let t : ℕ → ℝ := fun n ↦ period * (n : ℝ) + π / 4
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right atTop _ (tendsto_natCast_atTop_atTop.const_mul_atTop period_pos)
  have hzero (n : ℕ) : cos (t n + π / 4) = 0 := by
    rw [show t n + π / 4 = π / 2 + (n : ℝ) * (2 * π) by unfold t period; ring,
      cos_add_nat_mul_two_pi, cos_pi_div_two]
  have hone (n : ℕ) : cos (-t n + π / 4) = 1 := by
    rw [show -t n + π / 4 = 0 - (n : ℝ) * (2 * π) by unfold t period; ring,
      cos_sub_nat_mul_two_pi, cos_zero]
  have hlog : Tendsto (fun b : ℝ ↦ log b / √b) atTop (𝓝 0) := by
    simpa only [← sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hinv : Tendsto (fun b : ℝ ↦ C / √b) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul C
  have hlim : Tendsto (fun n : ℕ ↦ C / √(t n) + D * (log (t n) / √(t n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (hinv.add (hlog.const_mul D)).comp ht
  have hA : 0 < √(2 / π) := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, B ≤ t n ∧ B' ≤ t n ∧ 1 ≤ t n ∧
        C / √(t n) + D * (log (t n) / √(t n)) < √(2 / π) := by
    filter_upwards [ht.eventually_ge_atTop B, ht.eventually_ge_atTop B',
      ht.eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const hA] with n h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨n, hnB, hnB', hn₁, hnsmall⟩ := hev.exists
  let b := t n
  have hb : 0 < b := zero_lt_one.trans_le hn₁
  have hsb : 0 < √b := sqrt_pos.2 hb
  have hl := (hc b hnB).1
  simp only [div_one, Int.cast_zero, sub_zero, zero_mul, mul_one,
    show cos (-b + π / 4) = 1 from hone n] at hl
  have hj := hw b hnB'
  simp only [show cos (b + π / 4) = 0 from hzero n, mul_zero, sub_zero] at hj
  have hq : √(2 / (π * b)) ≤ C / b + D * (log b / b) := by
    have hp : 0 ≤ √(2 / (π * b)) := sqrt_nonneg _
    have ha := abs_add_le (phaseBias b 1 0 0 + √(2 / (π * b))) (-(phaseBias b 1 0 0))
    rw [show phaseBias b 1 0 0 + √(2 / (π * b)) + -(phaseBias b 1 0 0) =
      √(2 / (π * b)) by ring, abs_of_nonneg hp, abs_neg] at ha
    exact ha.trans (add_le_add (by exact hl) hj)
  have hm := mul_le_mul_of_nonneg_right hq hsb.le
  have hmain : √(2 / (π * b)) * √b = √(2 / π) := by
    rw [← div_div, sqrt_div (x := 2 / π) (by positivity)]
    exact div_mul_cancel₀ _ hsb.ne'
  rw [hmain] at hm
  have hdiv : (C / b + D * (log b / b)) * √b = C / √b + D * (log b / √b) := by
    have cancel (x : ℝ) : x / b * √b = x / √b := by
      field_simp [hb.ne', hsb.ne']
      linear_combination x * sq_sqrt hb.le
    rw [add_mul, mul_assoc D, cancel C, cancel (log b)]
  rw [hdiv] at hm
  exact (not_lt_of_ge hm) hnsmall

end Josephson

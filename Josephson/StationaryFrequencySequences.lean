module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Phase-aligned frequency sequences for the oscillating tangent example. -/

@[expose] public section

open Filter Real
open scoped Topology

namespace Josephson

private theorem tendsto_log_sub_of_ratio_one {x y : ℕ → ℝ}
    (hx : ∀ n, x n ≠ 0) (hy : ∀ n, y n ≠ 0)
    (h : Tendsto (fun n ↦ x n / y n) atTop (𝓝 1)) :
    Tendsto (fun n ↦ log (x n) - log (y n)) atTop (𝓝 0) := by
  have hlog := (continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h
  rw [log_one] at hlog
  exact hlog.congr (fun n ↦ log_div (hx n) (hy n))

private theorem exists_stationary_frequency_sequence_on_lattice {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (θ : ℝ) :
    ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      (∀ n, ∃ m : ℤ, z n * p = (m : ℝ) * (2 * π) + θ) ∧
      Tendsto (fun n ↦ sin (log (1 + |log ((√(z n))⁻¹)|))) atTop (𝓝 (sin q)) := by
  let step : ℝ := (2 * π) / p
  let offset : ℝ := θ / p
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) * (2 * π) + q
  let Y : ℕ → ℝ := fun n ↦ exp (T n)
  let X : ℕ → ℝ := fun n ↦ exp (2 * (Y n - 1))
  let m : ℕ → ℤ := fun n ↦ ⌈(X n - offset) / step⌉
  let z : ℕ → ℝ := fun n ↦ (m n : ℝ) * step + offset
  have hstep : 0 < step := by unfold step; positivity
  have hY₁ (n : ℕ) : 1 ≤ Y n := by
    unfold Y T
    exact one_le_exp (by positivity)
  have hX₁ (n : ℕ) : 1 ≤ X n := by
    unfold X
    exact one_le_exp (mul_nonneg (by norm_num) (sub_nonneg.mpr (hY₁ n)))
  have hX₀ (n : ℕ) : 0 < X n := zero_lt_one.trans_le (hX₁ n)
  have hXz (n : ℕ) : X n ≤ z n := by
    have hb := (div_le_iff₀ hstep).mp (Int.le_ceil ((X n - offset) / step))
    exact sub_le_iff_le_add.mp hb
  have hzX (n : ℕ) : z n ≤ X n + step := by
    have hb := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one ((X n - offset) / step)).le hstep.le
    rw [add_mul, div_mul_cancel₀ _ hstep.ne', one_mul] at hb
    change (m n : ℝ) * step + offset ≤ X n + step
    linarith only [hb]
  have hz₁ (n : ℕ) : 1 ≤ z n := (hX₁ n).trans (hXz n)
  have hz₀ (n : ℕ) : 0 < z n := zero_lt_one.trans_le (hz₁ n)
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ q <|
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity : 0 < 2 * π)
  have hY : Tendsto Y atTop atTop := tendsto_exp_atTop.comp hT
  have hX : Tendsto X atTop atTop := by
    apply tendsto_exp_atTop.comp
    apply Tendsto.const_mul_atTop (by norm_num : 0 < (2 : ℝ))
    exact tendsto_atTop_add_const_right _ (-1) hY
  have hzTop : Tendsto z atTop atTop := tendsto_atTop_mono hXz hX
  refine ⟨z, hz₀, hzTop, fun n ↦ ⟨m n, ?_⟩, ?_⟩
  · change ((m n : ℝ) * ((2 * π) / p) + θ / p) * p = _
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
  have hrel : Tendsto (fun n ↦ (z n - X n) / X n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n ↦ step / X n)
    · exact Eventually.of_forall fun n ↦ by
        rw [norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hXz n)) (hX₀ n).le)]
        exact div_le_div_of_nonneg_right (by linarith only [hzX n]) (hX₀ n).le
    · simpa only [Function.comp_apply, ← div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hX).const_mul step
  have hratio : Tendsto (fun n ↦ z n / X n) atTop (𝓝 1) := by
    have h := hrel.add_const 1
    rw [zero_add] at h
    refine h.congr (fun n ↦ ?_)
    rw [sub_div, div_self (hX₀ n).ne', sub_add_cancel]
  have hlog : Tendsto (fun n ↦ log (z n) - log (X n)) atTop (𝓝 0) :=
    tendsto_log_sub_of_ratio_one (fun n ↦ (hz₀ n).ne') (fun n ↦ (hX₀ n).ne') hratio
  let U : ℕ → ℝ := fun n ↦ 1 + log (z n) / 2
  have hU (n : ℕ) : 0 < U n := by
    have h := log_nonneg (hz₁ n)
    unfold U
    positivity
  have hlogX (n : ℕ) : log (X n) = 2 * (Y n - 1) := log_exp _
  have hratio' : Tendsto (fun n ↦ U n / Y n) atTop (𝓝 1) := by
    have hh := ((hlog.div_const 2).mul (tendsto_inv_atTop_zero.comp hY)).add_const 1
    have h : Tendsto (fun n ↦ ((log (z n) - log (X n)) / 2) * (Y n)⁻¹ + 1) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, zero_div, zero_mul, zero_add] using hh
    refine h.congr (fun n ↦ ?_)
    rw [hlogX]
    unfold U
    field_simp [show Y n ≠ 0 from (exp_pos (T n)).ne']
    ring
  have hphase : Tendsto (fun n ↦ log (U n) - T n) atTop (𝓝 0) := by
    have h := tendsto_log_sub_of_ratio_one (fun n ↦ (hU n).ne')
      (fun n ↦ (exp_pos (T n)).ne') hratio'
    simpa only [Y, log_exp] using h
  have hsin := continuous_sin.continuousAt.tendsto.comp (hphase.add_const q)
  rw [zero_add] at hsin
  refine hsin.congr (fun n ↦ ?_)
  change sin (log (U n) - T n + q) = sin (log (1 + |log ((√(z n))⁻¹)|))
  rw [show log (U n) - T n + q = log (U n) - (n : ℝ) * (2 * π) by unfold T; ring,
    sin_sub_nat_mul_two_pi, log_inv, abs_neg, log_sqrt (hz₀ n).le]
  rw [abs_of_nonneg (div_nonneg (log_nonneg (hz₁ n)) (by norm_num))]

/-- Frequencies can be chosen with the main phase fixed at zero modulo `2π`
while the sine of the iterated logarithm approaches any prescribed sine value. -/
theorem exists_stationary_frequency_sequence {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      (∀ n, ∃ m : ℤ, z n * p = (m : ℝ) * (2 * π)) ∧
      Tendsto (fun n ↦ sin (log (1 + |log ((√(z n))⁻¹)|))) atTop (𝓝 (sin q)) := by
  obtain ⟨z, hz, hzTop, hphase, hslow⟩ := exists_stationary_frequency_sequence_on_lattice hp hq 0
  exact ⟨z, hz, hzTop, by simpa only [add_zero] using hphase, hslow⟩

/-- The leading complex phase and the limiting sine of the iterated
logarithm can be prescribed independently. -/
theorem exists_stationary_frequency_sequence_with_phase {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (θ : ℝ) :
    ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ (√(z n))⁻¹) atTop (𝓝 0) ∧
      (∀ n, Complex.exp (Complex.I * ((z n * p : ℝ) : ℂ)) = Complex.exp (Complex.I * (θ : ℂ))) ∧
      Tendsto (fun n ↦ sin (log (1 + |log ((√(z n))⁻¹)|))) atTop (𝓝 (sin q)) := by
  obtain ⟨z, hz, hzTop, hphase, hslow⟩ := exists_stationary_frequency_sequence_on_lattice hp hq θ
  refine ⟨z, hz, hzTop, tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hzTop), ?_, hslow⟩
  intro n
  obtain ⟨m, hm⟩ := hphase n
  rw [hm]
  push_cast
  rw [mul_add, Complex.exp_add,
    show Complex.I * ((m : ℂ) * (2 * (π : ℂ))) = (m : ℂ) * (2 * (π : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- The phase-zero sequences in the form used by complex stationary phase. -/
theorem exists_stationary_frequency_sequence_exp {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ (√(z n))⁻¹) atTop (𝓝 0) ∧
      (∀ n, Complex.exp (Complex.I * ((z n * p : ℝ) : ℂ)) = 1) ∧
      Tendsto (fun n ↦ sin (log (1 + |log ((√(z n))⁻¹)|))) atTop (𝓝 (sin q)) := by
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
    exists_stationary_frequency_sequence_with_phase hp hq 0

end Josephson

module

public import Josephson.BesselNonzero
public import Josephson.HarmonicPerturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Uniformly visible signed oscillations of the rescaled integer-order Bessel integral. -/

@[expose] public section

open Real Set
open scoped Interval

namespace Josephson

private noncomputable def scaled_bessel (k : ℤ) (t : ℝ) : ℝ :=
  √t * besselJ k t

private noncomputable def scaled_bessel_deriv (k : ℤ) (t : ℝ) : ℝ :=
  (1 / (2 * √t)) * besselJ k t + √t * besselJ_deriv k t

private theorem hasDerivAt_scaled_bessel (k : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scaled_bessel k) (scaled_bessel_deriv k t) t := by
  exact (hasDerivAt_sqrt ht.ne').mul (hasDerivAt_besselJ k t)

private theorem hasDerivAt_inverse_twice_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ 1 / (2 * √x)) (-(1 / (4 * (√t) ^ 3))) t := by
  have hs := (hasDerivAt_sqrt ht.ne').const_mul (2 : ℝ)
  have hn : (2 : ℝ) * √t ≠ 0 := by positivity
  convert (hasDerivAt_const t (1 : ℝ)).div hs hn using 1
  field_simp [(sqrt_pos.2 ht).ne']
  ring

private theorem inverse_square_transform_algebra {q j j₁ j₂ k : ℝ} (hq : q ≠ 0)
    (h : (q ^ 2) ^ 2 * j₂ + q ^ 2 * j₁ + ((q ^ 2) ^ 2 - k ^ 2) * j = 0) :
    -(1 + (1 / 4 - k ^ 2) / (q ^ 2) ^ 2) * (q * j) =
      (-(1 / (4 * q ^ 3)) * j + (1 / (2 * q)) * j₁) +
        ((1 / (2 * q)) * j₁ + q * j₂) := by
  have hj₂ : j₂ = -(q ^ 2 * j₁ + ((q ^ 2) ^ 2 - k ^ 2) * j) / (q ^ 2) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hq))).2
    nlinarith only [h]
  rw [hj₂]
  field_simp [hq]
  ring

private theorem hasDerivAt_scaled_bessel_deriv (k : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scaled_bessel_deriv k)
      (-(1 + (1 / 4 - (k : ℝ) ^ 2) / t ^ 2) * scaled_bessel k t) t := by
  convert (((hasDerivAt_inverse_twice_sqrt ht).mul (hasDerivAt_besselJ k t)).add
    ((hasDerivAt_sqrt ht.ne').mul (hasDerivAt_besselJ_deriv k t))) using 1
  · rfl
  · have hs := sq_sqrt ht.le
    have hq : √t ≠ 0 := (sqrt_pos.2 ht).ne'
    have h := inverse_square_transform_algebra hq (by simpa only [hs] using besselJ_ode k t)
    simpa only [hs, scaled_bessel] using h

private theorem scaled_bessel_energy_pos (k : ℤ) {s : ℝ} (hs : 0 < s) :
    0 < scaled_bessel k s ^ 2 + scaled_bessel_deriv k s ^ 2 := by
  have hq : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  rcases eq_or_ne (besselJ k s) 0 with hJ | hJ
  · have hJ' : besselJ_deriv k s ≠ 0 := fun h ↦ besselJ_pair_ne_zero k hs (Prod.ext hJ h)
    have hn : scaled_bessel_deriv k s ≠ 0 := by
      unfold scaled_bessel_deriv
      rw [hJ, mul_zero, zero_add]
      exact mul_ne_zero hq hJ'
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  · have hn : scaled_bessel k s ≠ 0 := mul_ne_zero hq hJ
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)

/-- The solution `√t Jₖ(t)` of the rescaled Bessel equation has
arbitrarily late positive and negative peaks with a fixed positive size. -/
theorem besselJ_positive_argument_signed_peaks (k : ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ,
      (∃ z > R, ε < √z * besselJ k z) ∧ (∃ z > R, √z * besselJ k z < - ε) := by
  have h := scaled_bessel_energy_pos k one_pos
  exact harmonic_perturbation_signed_peaks (c := 1 / 4 - (k : ℝ) ^ 2) one_pos
    (fun _ ht ↦ hasDerivAt_scaled_bessel k ht) (fun _ ht ↦ hasDerivAt_scaled_bessel_deriv k ht) h

private theorem besselJ_neg_arg_eq_neg_order (k : ℤ) (z : ℝ) :
    besselJ k (-z) = besselJ (-k) z := by
  unfold besselJ
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change cos ((k : ℝ) * t - (-z) * sin t) = cos (((-k : ℤ) : ℝ) * t - z * sin t)
  rw [Int.cast_neg, ← cos_neg (-(k : ℝ) * t - z * sin t)]
  congr 1
  ring

/-- Signed peaks for the Bessel term in the Arnold tongue boundary formula. -/
theorem besselJ_negative_argument_signed_peaks (k : ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ,
      (∃ z > R, ε < √z * besselJ k (-z)) ∧
      (∃ z > R, √z * besselJ k (-z) < - ε) := by
  simpa only [besselJ_neg_arg_eq_neg_order] using besselJ_positive_argument_signed_peaks (-k)

/-- A leading harmonic with positive amplitude and an inverse-argument remainder
for the rescaled Bessel term. The constants describe the phase and amplitude. -/
theorem besselJ_negative_argument_asymptotic (k : ℤ) :
    ∃ a b C : ℝ, 0 < a ^ 2 + b ^ 2 ∧ 0 ≤ C ∧
      ∀ z ≥ 1, |√z * besselJ k (-z) - (a * cos z + b * sin z)| ≤ C / z := by
  have h := harmonic_perturbation_asymptotic (c := 1 / 4 - ((-k : ℤ) : ℝ) ^ 2) one_pos
    (fun _ ht ↦ hasDerivAt_scaled_bessel (-k) ht) (fun _ ht ↦ hasDerivAt_scaled_bessel_deriv (-k) ht)
    (scaled_bessel_energy_pos (-k) one_pos)
  simpa only [scaled_bessel, besselJ_neg_arg_eq_neg_order] using h

/-- Both scaled Bessel functions have a common leading harmonic and its derivative.
The coefficients are determined separately from the order-zero Laplace singularity. -/
theorem besselJ_positive_argument_harmonic_pair (k : ℤ) :
    ∃ a b C : ℝ, 0 < a ^ 2 + b ^ 2 ∧ 0 ≤ C ∧ ∀ t ≥ 1,
      |√t * besselJ k t - (a * cos t + b * sin t)| ≤ C / t ∧
      |√t * besselJ_deriv k t - (-a * sin t + b * cos t)| ≤ C / t := by
  obtain ⟨a, b, C, hab, hC, hp⟩ :=
    harmonic_perturbation_asymptotic_pair (c := 1 / 4 - (k : ℝ) ^ 2) one_pos
      (fun _ ht ↦ hasDerivAt_scaled_bessel k ht) (fun _ ht ↦ hasDerivAt_scaled_bessel_deriv k ht)
      (scaled_bessel_energy_pos k one_pos)
  let M := |a| + |b| + C
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨a, b, C + M / 2, hab, by positivity, ?_⟩
  intro t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨h₁, h₂⟩ := hp t ht
  have h₁' : |√t * besselJ k t - (a * cos t + b * sin t)| ≤ C / t := h₁
  have hmag : |√t * besselJ k t| ≤ M := by
    have htriangle := abs_add_le (√t * besselJ k t - (a * cos t + b * sin t))
      (a * cos t + b * sin t)
    rw [sub_add_cancel] at htriangle
    have htrig : |a * cos t + b * sin t| ≤ |a| + |b| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    exact htriangle.trans ((add_le_add (h₁'.trans (div_le_self hC ht)) htrig).trans_eq (by
      unfold M
      ring))
  constructor
  · exact h₁'.trans (div_le_div_of_nonneg_right (by linarith) ht₀.le)
  · have hscaled : scaled_bessel_deriv k t =
        √t * besselJ_deriv k t + (√t * besselJ k t) / (2 * t) := by
      unfold scaled_bessel_deriv
      have hs : √t ≠ 0 := (sqrt_pos.2 ht₀).ne'
      have he : (1 / (2 * √t)) * besselJ k t = (√t * besselJ k t) / (2 * t) := by
        field_simp [hs, ht₀.ne']
        rw [sq_sqrt ht₀.le, mul_comm]
      rw [he, add_comm]
    have he : √t * besselJ_deriv k t - (-a * sin t + b * cos t) =
        (scaled_bessel_deriv k t - (-a * sin t + b * cos t)) - (√t * besselJ k t) / (2 * t) := by
      rw [hscaled]
      ring
    rw [he, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_of_pos (show 0 < 2 * t by positivity)]
    exact (add_le_add h₂ (div_le_div_of_nonneg_right hmag (by positivity))).trans_eq (by ring)

end Josephson

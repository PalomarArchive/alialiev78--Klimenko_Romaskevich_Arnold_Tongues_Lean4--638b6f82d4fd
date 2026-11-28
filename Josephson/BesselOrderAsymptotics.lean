module

public import Josephson.BesselNonzero
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Propagating the Bessel leading term in the order

The adjacent-order recurrences rotate the leading value/derivative pair by
one quarter turn at each step. Terms with coefficient `k / z` contribute
only to the remainder. This gives the classical phase and amplitude at
every integer order from the quantitative pair at order zero.
-/

@[expose] public section

open Real

namespace Josephson

/-- The classical value and derivative profiles of the scaled Bessel integral. -/
def BesselHarmonicExpansion (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 1,
    |√z * besselJ k z -
      √(2 / π) * cos (z - (k : ℝ) * (π / 2) - π / 4)| ≤ C / z ∧
    |√z * besselJ_deriv k z +
      √(2 / π) * sin (z - (k : ℝ) * (π / 2) - π / 4)| ≤ C / z

private theorem transfer_pair {z a u u' v v' p p' κ κ' ε C : ℝ} (hz : 1 ≤ z)
    (hε : |ε| = 1) (hC : 0 ≤ C)
    (hp : |p| ≤ a) (hp' : |p'| ≤ a)
    (hu : |u - p| ≤ C / z) (hu' : |u' - p'| ≤ C / z)
    (hv : v = κ / z * u - ε * u') (hv' : v' = ε * u + κ' / z * v) :
    let D := C + |κ| * (a + C)
    let E := D + C + |κ'| * (a + D)
    |v - (-ε * p')| ≤ E / z ∧ |v' - ε * p| ≤ E / z := by
  have hz₀ : 0 < z := by linarith
  have ha : 0 ≤ a := (abs_nonneg _).trans hp
  let D := C + |κ| * (a + C)
  let E := D + C + |κ'| * (a + D)
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : D ≤ E := by unfold E; nlinarith only [hC, mul_nonneg (abs_nonneg κ') (add_nonneg ha hD)]
  have huAbs : |u| ≤ a + C := by
    have ht := abs_add_le (u - p) p
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith only [hu, hp, div_le_self hC hz])
  have hvR : |v - (-ε * p')| ≤ D / z := by
    rw [hv, show κ / z * u - ε * u' - (-ε * p') =
      κ / z * u + (-ε) * (u' - p') by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_neg, hε, one_mul, abs_div, abs_of_pos hz₀]
    have ht := mul_le_mul_of_nonneg_left huAbs (show 0 ≤ |κ| / z by positivity)
    calc
      _ ≤ |κ| / z * (a + C) + C / z := add_le_add ht hu'
      _ = _ := by unfold D; ring
  have hvAbs : |v| ≤ a + D := by
    have ht := abs_add_le (v - (-ε * p')) (-ε * p')
    rw [sub_add_cancel, abs_mul, abs_neg, hε, one_mul] at ht
    exact ht.trans (by linarith only [hvR, hp', div_le_self hD hz])
  change |v - (-ε * p')| ≤ E / z ∧ |v' - ε * p| ≤ E / z
  refine ⟨hvR.trans (div_le_div_of_nonneg_right hE hz₀.le), ?_⟩
  rw [hv', show ε * u + κ' / z * v - ε * p =
    ε * (u - p) + κ' / z * v by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, hε, one_mul, abs_div, abs_of_pos hz₀]
  calc
    _ ≤ C / z + |κ'| / z * (a + D) := add_le_add hu
      (mul_le_mul_of_nonneg_left hvAbs (show 0 ≤ |κ'| / z by positivity))
    _ = (C + |κ'| * (a + D)) / z := by ring
    _ ≤ E / z := div_le_div_of_nonneg_right (by unfold E; linarith only [hD]) hz₀.le

private theorem scaled_bessel_succ (k : ℤ) {z : ℝ} (hz : 0 < z) :
    √z * besselJ (k + 1) z =
      (k : ℝ) / z * (√z * besselJ k z) - √z * besselJ_deriv k z := by
  field_simp [hz.ne']
  linear_combination (besselJ_order_recurrences k z).2

private theorem scaled_bessel_deriv_succ (k : ℤ) {z : ℝ} (hz : 0 < z) :
    √z * besselJ_deriv (k + 1) z =
      √z * besselJ k z - (↑(k + 1) : ℝ) / z * (√z * besselJ (k + 1) z) := by
  have h := (besselJ_order_recurrences (k + 1) z).1
  rw [add_sub_cancel_right] at h
  field_simp [hz.ne']
  linear_combination -h

private theorem scaled_bessel_pred (k : ℤ) {z : ℝ} (hz : 0 < z) :
    √z * besselJ (k - 1) z =
      (k : ℝ) / z * (√z * besselJ k z) + √z * besselJ_deriv k z := by
  field_simp [hz.ne']
  linear_combination (besselJ_order_recurrences k z).1

private theorem scaled_bessel_deriv_pred (k : ℤ) {z : ℝ} (hz : 0 < z) :
    √z * besselJ_deriv (k - 1) z =
      -(√z * besselJ k z) + (↑(k - 1) : ℝ) / z * (√z * besselJ (k - 1) z) := by
  have h := (besselJ_order_recurrences (k - 1) z).2
  rw [sub_add_cancel] at h
  field_simp [hz.ne']
  linear_combination h

private theorem abs_cos_amplitude (a t : ℝ) (ha : 0 ≤ a) :
    |a * cos t| ≤ a := by
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (abs_cos_le_one t)

private theorem abs_neg_sin_amplitude (a t : ℝ) (ha : 0 ≤ a) :
    |-(a * sin t)| ≤ a := by
  rw [abs_neg, abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (abs_sin_le_one t)

private theorem expansion_succ {k : ℤ} (h : BesselHarmonicExpansion k) :
    BesselHarmonicExpansion (k + 1) := by
  obtain ⟨C, hC, he⟩ := h
  let a := √(2 / π)
  let D := C + |(k : ℝ)| * (a + C)
  let E := D + C + |(↑(k + 1) : ℝ)| * (a + D)
  have ha : 0 ≤ a := sqrt_nonneg _
  refine ⟨E, by unfold E D; positivity, fun z hz ↦ ?_⟩
  have hz₀ : 0 < z := by linarith
  let t := z - (k : ℝ) * (π / 2) - π / 4
  have hp : |√z * besselJ k z - a * cos t| ≤ C / z := (he z hz).1
  have hp' : |√z * besselJ_deriv k z - -(a * sin t)| ≤ C / z := by
    rw [sub_neg_eq_add]
    exact (he z hz).2
  have hres := transfer_pair (ε := 1) (κ := (k : ℝ)) (κ' := -(↑(k + 1) : ℝ))
    (v := √z * besselJ (k + 1) z) (v' := √z * besselJ_deriv (k + 1) z)
    hz (by norm_num) hC (abs_cos_amplitude a t ha) (abs_neg_sin_amplitude a t ha) hp hp'
    (by rw [one_mul]; exact scaled_bessel_succ k hz₀)
    (by
      rw [one_mul, neg_div, neg_mul, ← sub_eq_add_neg]
      exact scaled_bessel_deriv_succ k hz₀)
  have ht : z - (↑(k + 1) : ℝ) * (π / 2) - π / 4 = t - π / 2 := by
    push_cast
    unfold t
    ring
  rw [ht, cos_sub_pi_div_two, sin_sub_pi_div_two, mul_neg, ← sub_eq_add_neg]
  simpa only [one_mul, neg_mul, neg_neg, abs_neg, E, D] using hres

private theorem expansion_pred {k : ℤ} (h : BesselHarmonicExpansion k) :
    BesselHarmonicExpansion (k - 1) := by
  obtain ⟨C, hC, he⟩ := h
  let a := √(2 / π)
  let D := C + |(k : ℝ)| * (a + C)
  let E := D + C + |(↑(k - 1) : ℝ)| * (a + D)
  have ha : 0 ≤ a := sqrt_nonneg _
  refine ⟨E, by unfold E D; positivity, fun z hz ↦ ?_⟩
  have hz₀ : 0 < z := by linarith
  let t := z - (k : ℝ) * (π / 2) - π / 4
  have hp : |√z * besselJ k z - a * cos t| ≤ C / z := (he z hz).1
  have hp' : |√z * besselJ_deriv k z - -(a * sin t)| ≤ C / z := by
    rw [sub_neg_eq_add]
    exact (he z hz).2
  have hres := transfer_pair (ε := -1) (κ := (k : ℝ)) (κ' := (↑(k - 1) : ℝ))
    (v := √z * besselJ (k - 1) z) (v' := √z * besselJ_deriv (k - 1) z)
    hz (by norm_num) hC (abs_cos_amplitude a t ha) (abs_neg_sin_amplitude a t ha) hp hp'
    (by rw [neg_mul, one_mul, sub_neg_eq_add]; exact scaled_bessel_pred k hz₀)
    (by rw [neg_mul, one_mul]; exact scaled_bessel_deriv_pred k hz₀)
  have ht : z - (↑(k - 1) : ℝ) * (π / 2) - π / 4 = t + π / 2 := by
    push_cast
    unfold t
    ring
  rw [ht, cos_add_pi_div_two, sin_add_pi_div_two, mul_neg, ← sub_neg_eq_add]
  simpa only [neg_mul, one_mul, neg_neg, E, D] using hres

/-- The order-zero asymptotic pair fixes the asymptotics at every integer order. -/
theorem besselJ_integer_exact_asymptotic_of_zero (h : BesselHarmonicExpansion 0) (k : ℤ) :
    BesselHarmonicExpansion k := by
  have hp (n : ℕ) : BesselHarmonicExpansion (n : ℤ) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      simpa only [Int.natCast_succ] using expansion_succ ih
  have hm (n : ℕ) : BesselHarmonicExpansion (-(n : ℤ)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, neg_zero] using h
    | succ n ih =>
      simpa only [Int.natCast_succ, neg_add_rev, sub_eq_add_neg, add_comm (-(n : ℤ))] using
        expansion_pred ih
  cases k with
  | ofNat n => exact hp n
  | negSucc n => simpa [Int.negSucc_eq] using hm (n + 1)

private theorem zero_amplitude_identity :
    √(2 / π) * (√2 / 2) = 1 / √π := by
  rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hp : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  field_simp [hp]
  nlinarith only [hs]

/-- Cartesian order-zero formulas convert to the classical phase conventions. -/
theorem besselJ_zero_expansion_of_cartesian
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 1,
      |√z * besselJ 0 z - ((cos z + sin z) / √π)| ≤ C / z ∧
      |√z * besselJ_deriv 0 z - ((-sin z + cos z) / √π)| ≤ C / z) :
    BesselHarmonicExpansion 0 := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  simp only [Int.cast_zero, zero_mul, sub_zero]
  have hc : √(2 / π) * cos (z - π / 4) = (cos z + sin z) / √π := by
    rw [cos_sub, cos_pi_div_four, sin_pi_div_four,
      show √(2 / π) * (cos z * (√2 / 2) + sin z * (√2 / 2)) =
        (√(2 / π) * (√2 / 2)) * (cos z + sin z) by ring, zero_amplitude_identity]
    ring
  have hs : √(2 / π) * sin (z - π / 4) = -((-sin z + cos z) / √π) := by
    rw [sin_sub, cos_pi_div_four, sin_pi_div_four,
      show √(2 / π) * (sin z * (√2 / 2) - cos z * (√2 / 2)) =
        (√(2 / π) * (√2 / 2)) * (sin z - cos z) by ring, zero_amplitude_identity]
    ring
  rw [hc, hs, ← sub_eq_add_neg]
  exact h z hz

/-- The negative-argument expansion immediately following (9) of Klimenko and Romaskevich. -/
theorem besselJ_negative_argument_exact_asymptotic_of_zero
    (h : BesselHarmonicExpansion 0) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 1,
      |besselJ k (-z) - √(2 / π) / √z * cos (-z - (k : ℝ) * (π / 2) + π / 4)| ≤
        C / (z * √z) := by
  obtain ⟨C, hC, hpair⟩ := besselJ_integer_exact_asymptotic_of_zero h (-k)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hz₀ : 0 < z := by linarith
  have hs : 0 < √z := sqrt_pos.2 hz₀
  have hsign : besselJ k (-z) = besselJ (-k) z := by
    simpa only [neg_neg] using (besselJ_neg_order_neg (-k) z)
  have hp : cos (-z - (k : ℝ) * (π / 2) + π / 4) =
      cos (z - (↑(-k) : ℝ) * (π / 2) - π / 4) := by
    rw [← cos_neg (-z - (k : ℝ) * (π / 2) + π / 4), Int.cast_neg]
    congr 1
    ring
  rw [hsign, hp]
  have hscaled := (hpair z hz).1
  have he :
      √z * (besselJ (-k) z - √(2 / π) / √z * cos (z - (↑(-k) : ℝ) * (π / 2) - π / 4)) =
        √z * besselJ (-k) z - √(2 / π) * cos (z - (↑(-k) : ℝ) * (π / 2) - π / 4) := by
    field_simp [hs.ne']
  rw [← he, abs_mul, abs_of_pos hs, mul_comm] at hscaled
  exact ((le_div_iff₀ hs).mpr hscaled).trans_eq (div_div ..)

end Josephson

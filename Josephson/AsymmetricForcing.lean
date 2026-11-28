module

public import Josephson.ForcingKernels
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# An admissible forcing with unequal one-sided slopes

The quantitative sublevel assumption in Section 5 permits different slopes
on the two sides of a zero. This module verifies the elementary properties
of an explicit example.
-/

@[expose] public section

open Real Set Function MeasureTheory intervalIntegral
open scoped Interval Topology NNReal ENNReal

namespace Josephson

/-- Even mean-zero forcing with a corner at each zero of the cosine. -/
noncomputable def asymmetricForcing (t : ℝ) : ℝ :=
  cos t + (1 / 4) * (|cos t| - (4 / π) * (cos t) ^ 2)

theorem asymmetricForcing_even (t : ℝ) : asymmetricForcing (-t) = asymmetricForcing t := by
  simp [asymmetricForcing, cos_neg]

theorem asymmetricForcing_periodic : Periodic asymmetricForcing period := by
  intro t
  simp [asymmetricForcing, period]

private theorem abs_sub_bound (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem forcingCoefficient_nonneg : 0 ≤ (4 : ℝ) / π := by positivity

private theorem forcingCoefficient_le : (4 : ℝ) / π ≤ 3 / 2 :=
  (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])

theorem asymmetricForcing_bound (t : ℝ) : |asymmetricForcing t| ≤ 2 := by
  let u := cos t
  have hu : |u| ≤ 1 := abs_cos_le_one t
  have husq : u ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa only [sq_abs, one_pow] using h
  have hprod := mul_le_mul forcingCoefficient_le husq (sq_nonneg u) (by norm_num)
  change |u + (1 / 4) * (|u| - (4 / π) * u ^ 2)| ≤ _
  calc
    _ ≤ |u| + |(1 / 4 : ℝ) * (|u| - (4 / π) * u ^ 2)| := abs_add_le _ _
    _ ≤ |u| + (1 / 4) * (|u| + (4 / π) * u ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h := abs_sub_bound |u| ((4 / π) * u ^ 2)
      rw [abs_of_nonneg (abs_nonneg u), abs_of_nonneg (by positivity : 0 ≤ (4 / π) * u ^ 2)] at h
      exact add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _
    _ ≤ 2 := by linarith only [hu, hprod]

theorem asymmetricForcing_lipschitz : LipschitzWith 2 asymmetricForcing := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := cos x
  let v := cos y
  have hcos : |u - v| ≤ |x - y| := abs_cos_sub_cos_le x y
  have habs : abs (|u| - |v|) ≤ |u - v| := abs_abs_sub_abs_le_abs_sub _ _
  have hsum : |u + v| ≤ 2 := (abs_add_le _ _).trans (by
    have hu : |u| ≤ 1 := abs_cos_le_one x
    have hv : |v| ≤ 1 := abs_cos_le_one y
    linarith only [hu, hv])
  have hsq : |u ^ 2 - v ^ 2| ≤ 2 * |u - v| := by
    rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
    calc
      _ ≤ |u - v| * 2 := mul_le_mul_of_nonneg_left hsum (abs_nonneg (u - v))
      _ = _ := mul_comm _ _
  have hterm : |(|u| - (4 / π) * u ^ 2) - (|v| - (4 / π) * v ^ 2)| ≤
      |u - v| + (4 / π) * (2 * |u - v|) := by
    rw [show (|u| - (4 / π) * u ^ 2) - (|v| - (4 / π) * v ^ 2) =
      (|u| - |v|) - (4 / π) * (u ^ 2 - v ^ 2) by ring]
    apply (abs_sub_bound _ _).trans
    rw [abs_mul, abs_of_nonneg forcingCoefficient_nonneg]
    exact add_le_add habs (mul_le_mul_of_nonneg_left hsq forcingCoefficient_nonneg)
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  change |asymmetricForcing x - asymmetricForcing y| ≤ 2 * |x - y|
  rw [show asymmetricForcing x - asymmetricForcing y =
    (u - v) + (1 / 4 : ℝ) * ((|u| - (4 / π) * u ^ 2) - (|v| - (4 / π) * v ^ 2)) from
      by unfold asymmetricForcing u v; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hp := mul_le_mul_of_nonneg_right forcingCoefficient_le (by positivity : 0 ≤ 2 * |u - v|)
  linarith only [hterm, hp, hcos]

theorem asymmetricForcing_abs_ge (t : ℝ) :
    (3 / 4 : ℝ) * |cos t| ≤ |asymmetricForcing t| := by
  let u := cos t
  have hu : |u| ≤ 1 := abs_cos_le_one t
  change (3 / 4 : ℝ) * |u| ≤ |u + (1 / 4) * (|u| - (4 / π) * u ^ 2)|
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hu ⊢
    have hs : u ^ 2 ≤ u := by nlinarith only [mul_nonneg h (sub_nonneg.mpr hu)]
    have hterm : (4 / π) * u ^ 2 ≤ 2 * u := by
      apply mul_le_mul _ hs (sq_nonneg u) (by positivity)
      exact forcingCoefficient_le.trans (by norm_num)
    exact (by linarith only [hterm] : (3 / 4 : ℝ) * u ≤
      u + (1 / 4) * (u - (4 / π) * u ^ 2)).trans (le_abs_self _)
  · rw [abs_of_nonpos h]
    have hterm : 0 ≤ (4 / π) * u ^ 2 := by positivity
    exact (by linarith only [hterm] : (3 / 4 : ℝ) * (-u) ≤
      -(u + (1 / 4) * (-u - (4 / π) * u ^ 2))).trans (neg_le_abs _)

theorem integral_absolute_cos :
    (∫ t in (0 : ℝ)..period, |cos t|) = 4 := by
  let f : ℝ → ℝ := fun t ↦ |cos t|
  have hc : Continuous f := continuous_cos.abs
  have hq : (∫ t in (0 : ℝ)..(π / 2), f t) = 1 := by
    have hs : (∫ t in (0 : ℝ)..(π / 2), cos t) = 1 := by rw [integral_cos]; simp
    rw [← hs]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le pi_div_two_pos.le] at ht
    exact abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1) ht.2)
  have hhalf : (∫ t in (π / 2)..π, f t) = ∫ t in (0 : ℝ)..(π / 2), f t := by
    have heq : (fun t ↦ f (π - t)) = f := by funext t; simp [f, cos_pi_sub]
    have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f π
    rw [heq, sub_zero, show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  have hfull : (∫ t in π..period, f t) = ∫ t in (0 : ℝ)..π, f t := by
    have heq : (fun t ↦ f (t + π)) = f := by funext t; simp [f]
    have h := integral_comp_add_right (a := (0 : ℝ)) (b := π) f π
    rw [heq, zero_add, show π + π = period by unfold period; ring] at h
    exact h.symm
  change (∫ t in (0 : ℝ)..period, f t) = _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π period), hfull,
    ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / 2))
      (hc.intervalIntegrable (π / 2) π), hhalf, hq]
  norm_num

theorem asymmetricForcing_mean_zero :
    (∫ t in (0 : ℝ)..period, asymmetricForcing t) = 0 := by
  have hC : IntervalIntegrable cos volume 0 period := continuous_cos.intervalIntegrable _ _
  have hA : IntervalIntegrable (fun t ↦ |cos t|) volume 0 period :=
    continuous_cos.abs.intervalIntegrable _ _
  have hS : IntervalIntegrable (fun t ↦ (4 / π) * cos t ^ 2) volume 0 period :=
    ((continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  have hsq : (∫ t in (0 : ℝ)..period, cos t ^ 2) = π := by
    rw [integral_cos_sq]
    unfold period
    simp only [cos_two_pi, sin_two_pi, mul_zero, sin_zero, sub_zero, zero_add]
    ring
  unfold asymmetricForcing
  rw [intervalIntegral.integral_add hC ((hA.sub hS).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hA hS, intervalIntegral.integral_const_mul,
    integral_absolute_cos, hsq, integral_cos]
  simp only [period, sin_two_pi, sin_zero, sub_zero, zero_add]
  field_simp [pi_ne_zero]
  ring

private theorem cosine_lower_half {t : ℝ} (ht : t ∈ Icc 0 π) :
    (1 / 2 : ℝ) * |t - π / 2| ≤ |cos t| := by
  have hdist : |π / 2 - t| ≤ π / 2 := abs_le.mpr
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have h := mul_abs_le_abs_sin hdist
  rw [sin_pi_div_two_sub, abs_sub_comm] at h
  have hp : (1 / 2 : ℝ) ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg (t - π / 2))).trans h

theorem forcingSublevelBound_of_cosine_lower (g : ℝ → ℝ)
    (hg : ∀ t, (2 / 3 : ℝ) * |cos t| ≤ |g t|) : ForcingSublevelBound g 4 12 := by
  intro ε hε _
  rw [measureReal_restrict_apply' measurableSet_Ioc]
  let A : Set ℝ := Ioo (π / 2 - 3 * ε) (π / 2 + 3 * ε)
  let B : Set ℝ := Ioo (3 * π / 2 - 3 * ε) (3 * π / 2 + 3 * ε)
  have hsub : {t : ℝ | |g t| < ε} ∩ Ioc 0 period ⊆ A ∪ B := by
    rintro t ⟨ht, h⟩
    have hge := hg t
    have hd (x : ℝ) (hx : (1 / 2 : ℝ) * |t - x| ≤ |cos t|) : |t - x| < 3 * ε := by
      change |g t| < ε at ht
      linarith only [hx, hge, ht, hε]
    rcases le_or_gt t π with htπ | htπ
    · have habs := abs_lt.mp (hd (π / 2) (cosine_lower_half ⟨h.1.le, htπ⟩))
      exact Or.inl ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
    · have hshift : t - π ∈ Icc 0 π := by
        have htT := h.2
        unfold period at htT
        exact ⟨by linarith only [htπ], by linarith only [htT]⟩
      have hp := cosine_lower_half hshift
      rw [cos_sub_pi, abs_neg,
        show t - π - π / 2 = t - (3 * π / 2) by ring] at hp
      have habs := abs_lt.mp (hd (3 * π / 2) hp)
      exact Or.inr ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
  have hA : volume A ≠ ∞ := by dsimp [A]; simp [Real.volume_Ioo]
  have hB : volume B ≠ ∞ := by dsimp [B]; simp [Real.volume_Ioo]
  refine (measureReal_mono hsub (measure_union_lt_top hA.lt_top hB.lt_top).ne).trans ?_
  refine (measureReal_union_le A B).trans_eq ?_
  dsimp [A, B]
  rw [Real.volume_real_Ioo_of_le (by linarith : π / 2 - 3 * ε ≤ π / 2 + 3 * ε),
    Real.volume_real_Ioo_of_le (by linarith : 3 * π / 2 - 3 * ε ≤ 3 * π / 2 + 3 * ε)]
  ring

theorem asymmetricForcing_sublevel : ForcingSublevelBound asymmetricForcing 4 12 :=
  forcingSublevelBound_of_cosine_lower asymmetricForcing fun t ↦
    (mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4)
      (abs_nonneg _)).trans (asymmetricForcing_abs_ge t)

theorem asymmetricForcing_left_derivative :
    HasDerivWithinAt asymmetricForcing (-5 / 4) (Iic (π / 2)) (π / 2) := by
  have hC : HasDerivAt cos (-1) (π / 2) := by simpa using hasDerivAt_cos (π / 2)
  have hS : HasDerivAt (fun t ↦ cos t ^ 2) 0 (π / 2) := by
    convert hC.pow 2 using 1
    norm_num [cos_pi_div_two]
  have h := hC.add ((hC.sub (hS.const_mul (4 / π))).const_mul (1 / 4))
  have hL : HasDerivWithinAt (fun t ↦ cos t + (1 / 4) * (cos t - (4 / π) * cos t ^ 2))
      (-5 / 4) (Icc 0 (π / 2)) (π / 2) := by
    convert h.hasDerivWithinAt using 1
    ring
  have he : HasDerivWithinAt asymmetricForcing (-5 / 4) (Icc 0 (π / 2)) (π / 2) := by
    refine hL.congr_of_mem (fun t ht ↦ ?_) (right_mem_Icc.mpr pi_div_two_pos.le)
    unfold asymmetricForcing
    rw [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr pi_div_two_pos.le).trans ht.1) ht.2)]
  exact he.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE pi_div_two_pos)

theorem asymmetricForcing_right_derivative :
    HasDerivWithinAt asymmetricForcing (-3 / 4) (Ici (π / 2)) (π / 2) := by
  have hC : HasDerivAt cos (-1) (π / 2) := by simpa using hasDerivAt_cos (π / 2)
  have hS : HasDerivAt (fun t ↦ cos t ^ 2) 0 (π / 2) := by
    convert hC.pow 2 using 1
    norm_num [cos_pi_div_two]
  have h := hC.add ((hC.neg.sub (hS.const_mul (4 / π))).const_mul (1 / 4))
  have hR : HasDerivWithinAt (fun t ↦ cos t + (1 / 4) * (-cos t - (4 / π) * cos t ^ 2))
      (-3 / 4) (Icc (π / 2) π) (π / 2) := by
    convert h.hasDerivWithinAt using 1
    ring
  have hπ : π / 2 < π := by linarith only [pi_pos]
  have he : HasDerivWithinAt asymmetricForcing (-3 / 4) (Icc (π / 2) π) (π / 2) := by
    refine hR.congr_of_mem (fun t ht ↦ ?_) (left_mem_Icc.mpr hπ.le)
    unfold asymmetricForcing
    rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le ht.1
      (ht.2.trans (le_add_of_nonneg_right pi_div_two_pos.le)))]
  exact he.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hπ)

theorem asymmetricForcing_not_differentiable_at_zero :
    asymmetricForcing (π / 2) = 0 ∧ ¬ DifferentiableAt ℝ asymmetricForcing (π / 2) := by
  refine ⟨by simp [asymmetricForcing], fun h ↦ ?_⟩
  have hL := asymmetricForcing_left_derivative.derivWithin (uniqueDiffWithinAt_Iic _)
  have hR := asymmetricForcing_right_derivative.derivWithin (uniqueDiffWithinAt_Ici _)
  rw [h.derivWithin (uniqueDiffWithinAt_Iic _)] at hL
  rw [h.derivWithin (uniqueDiffWithinAt_Ici _)] at hR
  linarith only [hL, hR]

/-- The Section 5 hypotheses on the forcing and its two distinct one-sided slopes. -/
theorem asymmetricForcing_hypotheses :
    Periodic asymmetricForcing period ∧
    (∀ t, asymmetricForcing (-t) = asymmetricForcing t) ∧
    (∫ t in (0 : ℝ)..period, asymmetricForcing t) = 0 ∧
    (∀ t, |asymmetricForcing t| ≤ 2) ∧ LipschitzWith 2 asymmetricForcing ∧
    ForcingSublevelBound asymmetricForcing 4 12 ∧
    asymmetricForcing (π / 2) = 0 ∧
    HasDerivWithinAt asymmetricForcing (-5 / 4) (Iic (π / 2)) (π / 2) ∧
    HasDerivWithinAt asymmetricForcing (-3 / 4) (Ici (π / 2)) (π / 2) ∧
    ¬ DifferentiableAt ℝ asymmetricForcing (π / 2) :=
  ⟨asymmetricForcing_periodic, asymmetricForcing_even, asymmetricForcing_mean_zero,
    asymmetricForcing_bound, asymmetricForcing_lipschitz, asymmetricForcing_sublevel,
    asymmetricForcing_not_differentiable_at_zero.1, asymmetricForcing_left_derivative,
    asymmetricForcing_right_derivative, asymmetricForcing_not_differentiable_at_zero.2⟩

end Josephson

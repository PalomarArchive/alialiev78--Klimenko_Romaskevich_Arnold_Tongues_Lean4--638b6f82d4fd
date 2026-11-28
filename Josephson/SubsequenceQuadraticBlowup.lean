module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A linear subsequential limit for the derivative gives a quadratic limit for the phase. -/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Interval NNReal Topology

namespace Josephson

private theorem scaled_phase_eq_intervalIntegral {P F : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (F t) t) (hFc : Continuous F) (t₀ y : ℝ)
    {z : ℝ} (hz : 0 < z) :
    z * (P (t₀ + y / √z) - P t₀) = ∫ u in (0 : ℝ)..y, √z * F (t₀ + u / √z) := by
  have hs : 0 < √z := Real.sqrt_pos.2 hz
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x ↦ F (t₀ + x)) hs.ne', smul_eq_mul,
    intervalIntegral.integral_comp_add_left F t₀, zero_div, add_zero, ← mul_assoc,
    Real.mul_self_sqrt hz.le]
  congr 1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP t)
    (hFc.intervalIntegrable _ _)).symm

/-- To recover the phase limit at one rescaled displacement, pointwise convergence of
the rescaled derivatives on the interval between zero and that displacement suffices. -/
theorem tendsto_subsequence_quadratic_blowup_on {P F : ℝ → ℝ} {z : ℕ → ℝ}
    {t₀ m : ℝ} {L : ℝ≥0} (hz : ∀ n, 0 < z n)
    (hP : ∀ t, HasDerivAt P (F t) t) (hL : LipschitzWith L F) (hF₀ : F t₀ = 0)
    (y : ℝ) (hscale : ∀ u ∈ [[(0 : ℝ), y]],
      Tendsto (fun n ↦ √(z n) * F (t₀ + u / √(z n))) atTop (𝓝 (m * u))) :
    Tendsto (fun n ↦ z n * (P (t₀ + y / √(z n)) - P t₀)) atTop (𝓝 (m * y ^ 2 / 2)) := by
  let K (n : ℕ) (u : ℝ) := √(z n) * F (t₀ + u / √(z n))
  let bound (u : ℝ) := (L : ℝ) * |u|
  have hFc := hL.continuous
  have hK (n : ℕ) : Continuous (K n) :=
    (hFc.comp (continuous_const.add (continuous_id.div_const _))).const_mul _
  have hbound (n : ℕ) (u : ℝ) : ‖K n u‖ ≤ bound u := by
    have hs : 0 < √(z n) := Real.sqrt_pos.2 (hz n)
    have h := hL.dist_le_mul (t₀ + u / √(z n)) t₀
    simp only [Real.dist_eq, hF₀, sub_zero, add_sub_cancel_left, abs_div, abs_of_pos hs] at h
    rw [Real.norm_eq_abs]
    simp only [K, abs_mul, abs_of_pos hs]
    calc
      _ ≤ √(z n) * ((L : ℝ) * (|u| / √(z n))) := mul_le_mul_of_nonneg_left h hs.le
      _ = bound u := by
        dsimp only [bound]
        field_simp [hs.ne']
  have hDCT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := y) (F := K) (f := fun u ↦ m * u) bound
    (Eventually.of_forall fun n ↦ (hK n).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun u _ ↦ hbound n u)
    ((continuous_id.abs.const_mul (L : ℝ)).intervalIntegrable 0 y)
    (Eventually.of_forall fun u hu ↦ hscale u (uIoc_subset_uIcc hu))
  have hmodel : (∫ u in (0 : ℝ)..y, m * u) = m * y ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hmodel] at hDCT
  exact hDCT.congr' (Eventually.of_forall fun n ↦ (scaled_phase_eq_intervalIntegral
    hP hFc t₀ y (hz n)).symm)

/-- A linear limit on the whole rescaled line determines the quadratic phase on that line. -/
theorem tendsto_subsequence_quadratic_blowup {P F : ℝ → ℝ} {z : ℕ → ℝ} {t₀ m : ℝ}
    {L : ℝ≥0} (hz : ∀ n, 0 < z n) (hP : ∀ t, HasDerivAt P (F t) t)
    (hL : LipschitzWith L F) (hF₀ : F t₀ = 0)
    (hscale : ∀ u : ℝ, Tendsto (fun n ↦ √(z n) * F (t₀ + u / √(z n))) atTop (𝓝 (m * u)))
    (y : ℝ) :
    Tendsto (fun n ↦ z n * (P (t₀ + y / √(z n)) - P t₀)) atTop (𝓝 (m * y ^ 2 / 2)) :=
  tendsto_subsequence_quadratic_blowup_on hz hP hL hF₀ y (fun u _ ↦ hscale u)

/-- The phase on the right only depends on the rescaled derivative limits on the right. -/
theorem tendsto_subsequence_quadratic_blowup_right {P F : ℝ → ℝ} {z : ℕ → ℝ} {t₀ m : ℝ}
    {L : ℝ≥0} (hz : ∀ n, 0 < z n) (hP : ∀ t, HasDerivAt P (F t) t)
    (hL : LipschitzWith L F) (hF₀ : F t₀ = 0)
    (hscale : ∀ u ≥ 0, Tendsto (fun n ↦ √(z n) * F (t₀ + u / √(z n))) atTop (𝓝 (m * u)))
    (y : ℝ) (hy : 0 ≤ y) :
    Tendsto (fun n ↦ z n * (P (t₀ + y / √(z n)) - P t₀)) atTop (𝓝 (m * y ^ 2 / 2)) :=
  tendsto_subsequence_quadratic_blowup_on hz hP hL hF₀ y
    (fun u hu ↦ hscale u ((uIcc_of_le hy ▸ hu).1))

/-- The phase on the left only depends on the rescaled derivative limits on the left. -/
theorem tendsto_subsequence_quadratic_blowup_left {P F : ℝ → ℝ} {z : ℕ → ℝ} {t₀ m : ℝ}
    {L : ℝ≥0} (hz : ∀ n, 0 < z n) (hP : ∀ t, HasDerivAt P (F t) t)
    (hL : LipschitzWith L F) (hF₀ : F t₀ = 0)
    (hscale : ∀ u ≤ 0, Tendsto (fun n ↦ √(z n) * F (t₀ + u / √(z n))) atTop (𝓝 (m * u)))
    (y : ℝ) (hy : y ≤ 0) :
    Tendsto (fun n ↦ z n * (P (t₀ + y / √(z n)) - P t₀)) atTop (𝓝 (m * y ^ 2 / 2)) :=
  tendsto_subsequence_quadratic_blowup_on hz hP hL hF₀ y
    (fun u hu ↦ hscale u ((uIcc_of_ge hy ▸ hu).2))

end Josephson

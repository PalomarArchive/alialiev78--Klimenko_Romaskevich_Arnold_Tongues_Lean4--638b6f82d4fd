module

public import Josephson.BiasDerivative
public import Josephson.GeneralizedForcing
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Uniform trajectory comparison and the weighted identity for one-period
variations with fixed endpoints. -/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Interval

namespace Josephson

private theorem variation_abs_le_of_right_deriv {y d : ℝ → ℝ} {μ M : ℝ}
    (hμ : 0 < μ) (hM : 0 ≤ M) (hyc : ContinuousOn y (Icc 0 period))
    (hy : ∀ t ∈ Ico 0 period, HasDerivWithinAt y (d t) (Ici t) t)
    (hy₀ : y 0 = 0)
    (hd : ∀ t ∈ Ico 0 period, |d t| ≤ (1 / μ) * |y t| + (1 / μ) * M)
    {t : ℝ} (ht : t ∈ Icc 0 period) :
    |y t| ≤ (exp ((1 / μ) * period) - 1) * M := by
  let q : ℝ := 1 / μ
  have hq : 0 < q := by positivity
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := y) (f' := d) (δ := 0) (K := q) (ε := q * M)
    hyc hy (by simp [hy₀]) (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hd s hs) t ht
  have hcancel : q * M / q = M := mul_div_cancel_left₀ _ hq.ne'
  rw [Real.norm_eq_abs, sub_zero, gronwallBound_of_K_ne_0 hq.ne', hcancel] at h
  simp only [zero_mul, zero_add] at h
  exact h.trans (by
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hq.le)) 1) hM)

/-- Two trajectories through the same phase differ by at most an explicit
constant times the difference of their forcing parameters. -/
theorem forcedTrajectory_distance_bound {g x y : ℝ → ℝ} {a a' b b' μ N : ℝ}
    (hμ : 0 < μ) (hgn : ∀ t, |g t| ≤ N)
    (hx : IsForcedTrajectory cos g a b μ x) (hy : IsForcedTrajectory cos g a' b' μ y)
    (h₀ : x 0 = y 0) {t : ℝ} (ht : t ∈ Icc 0 period) :
    |y t - x t| ≤ (exp ((1 / μ) * period) - 1) * (|a' - a| + N * |b' - b|) := by
  have hN : 0 ≤ N := (abs_nonneg _).trans (hgn 0)
  have hq : 0 < (1 : ℝ) / μ := by positivity
  refine variation_abs_le_of_right_deriv hμ (by positivity)
    (hy.continuousOn.sub hx.continuousOn)
    (fun s hs ↦ (hy.rightDeriv hs).sub (hx.rightDeriv hs))
    (by simp [h₀]) (fun s _ ↦ ?_) ht
  have hdiff : |a' - a + (b' - b) * g s| ≤ |a' - a| + N * |b' - b| := by
    calc
      _ ≤ |a' - a| + |(b' - b) * g s| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, mul_comm N]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hgn s) (abs_nonneg _))
  rw [show forcedRhs cos g a' b' μ s (y s) - forcedRhs cos g a b μ s (x s) =
    (1 / μ) * (a' - a + (b' - b) * g s) + (1 / μ) * (cos (y s) - cos (x s)) by
      unfold forcedRhs
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hq]
  have hd := mul_le_mul_of_nonneg_left hdiff hq.le
  have hc := mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le (y s) (x s)) hq.le
  exact (add_le_add hd hc).trans_eq (add_comm _ _)

/-- A bound on the inhomogeneous term bounds a variation that starts at zero. -/
theorem centeredVariation_abs_le {x y f : ℝ → ℝ} {c μ M : ℝ}
    (hμ : 0 < μ) (hM : 0 ≤ M)
    (hy : ∀ t ∈ Icc 0 period, HasDerivWithinAt y
      ((1 / μ) * (c + f t - sin (x t) * y t)) (Icc 0 period) t)
    (h₀ : y 0 = 0) (hb : ∀ t ∈ Icc 0 period, |c + f t| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 period) :
    |y t| ≤ (exp ((1 / μ) * period) - 1) * M := by
  have hq : 0 < (1 : ℝ) / μ := by positivity
  have hyc : ContinuousOn y (Icc 0 period) := fun s hs ↦ (hy s hs).continuousWithinAt
  refine variation_abs_le_of_right_deriv hμ hM hyc
    (fun s hs ↦ (hy s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    h₀ (fun s hs ↦ ?_) ht
  rw [abs_mul, abs_of_pos hq, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hq.le
  calc
    _ ≤ |c + f s| + |sin (x s) * y s| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (c + f s) (-(sin (x s) * y s))
    _ ≤ M + |y s| := by
      rw [abs_mul]
      exact add_le_add (hb s ⟨hs.1, hs.2.le⟩)
        (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
    _ = _ := add_comm _ _

/-- The positive integrating factor is continuous on the forcing period. -/
theorem centeredVariation_weight_continuousOn {x : ℝ → ℝ} {μ : ℝ}
    (hx : ContinuousOn x (Icc 0 period)) :
    ContinuousOn (fun t ↦ exp (sensitivityExponent x μ t)) (Icc 0 period) := by
  apply continuous_exp.comp_continuousOn
  unfold sensitivityExponent
  rw [← uIcc_of_le period_pos.le]
  exact continuousOn_primitive_interval'
    ((continuousOn_const.mul (continuous_sin.comp_continuousOn hx)).intervalIntegrable_of_Icc
      period_pos.le) left_mem_uIcc

/-- The integral of the integrating factor over the forcing period is positive. -/
theorem centeredVariation_weight_integral_pos {x : ℝ → ℝ} {μ : ℝ}
    (hx : ContinuousOn x (Icc 0 period)) :
    0 < (∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t)) :=
  integral_pos period_pos (centeredVariation_weight_continuousOn hx)
    (fun _ _ ↦ (exp_pos _).le) ⟨0, ⟨le_rfl, period_pos.le⟩, exp_pos _⟩

/-- The weighted integral of a uniformly bounded perturbation is bounded by
the same constant times the weight's integral. -/
theorem centeredVariation_abs_weighted_integral_le {x f : ℝ → ℝ} {μ M : ℝ}
    (hx : ContinuousOn x (Icc 0 period)) (hf : ContinuousOn f (Icc 0 period))
    (hb : ∀ t ∈ Icc 0 period, |f t| ≤ M) :
    |(∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t) * f t)| ≤
      M * (∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t)) := by
  rw [← integral_const_mul]
  apply (abs_integral_le_integral_abs period_pos.le).trans
  have hWc := centeredVariation_weight_continuousOn (μ := μ) hx
  refine integral_mono_on period_pos.le
    ((hWc.mul hf).abs.intervalIntegrable_of_Icc period_pos.le)
    ((hWc.const_mul M).intervalIntegrable_of_Icc period_pos.le) (fun t ht ↦ ?_)
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hb t ht) (exp_pos _).le

/-- A linear variation with equal zero endpoints balances the constant
correction against the weighted average of the perturbation. -/
theorem centeredVariation_endpoint_identity {x y f : ℝ → ℝ} {c μ : ℝ}
    (hμ : 0 < μ) (hx : ContinuousOn x (Icc 0 period)) (hf : ContinuousOn f (Icc 0 period))
    (hy : ∀ t ∈ Icc 0 period, HasDerivWithinAt y
      ((1 / μ) * (c + f t - sin (x t) * y t)) (Icc 0 period) t)
    (h₀ : y 0 = 0) (hT : y period = 0) :
    c * (∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t)) =
      -(∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t) * f t) := by
  let q : ℝ := 1 / μ
  let A : ℝ → ℝ := fun t ↦ q * sin (x t)
  let W : ℝ → ℝ := fun t ↦ exp (sensitivityExponent x μ t)
  have hq : q ≠ 0 := (one_div_pos.mpr hμ).ne'
  have hAc : ContinuousOn A (Icc 0 period) :=
    (continuous_sin.comp_continuousOn hx).const_mul q
  have hWc : ContinuousOn W (Icc 0 period) := centeredVariation_weight_continuousOn hx
  have hyc : ContinuousOn y (Icc 0 period) := fun t ht ↦ (hy t ht).continuousWithinAt
  have hAi : IntervalIntegrable A MeasureTheory.volume 0 period :=
    hAc.intervalIntegrable_of_Icc period_pos.le
  have hW (t : ℝ) (ht : t ∈ Ioo 0 period) : HasDerivAt W (W t * A t) t := by
    have hAt : ContinuousAt A t :=
      (hAc t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hE : HasDerivAt (sensitivityExponent x μ) (A t) t :=
      integral_hasDerivAt_right
        (hAi.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le period_pos.le]
          exact Ioo_subset_Icc_self ht)))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hAc.mono Ioo_subset_Icc_self) t ht)
        hAt
    exact hE.exp
  have hD : ContinuousOn (fun t ↦ q * (W t * (c + f t))) (Icc 0 period) :=
    (hWc.mul (continuousOn_const.add hf)).const_mul q
  have hFTC : (∫ t in (0 : ℝ)..period, q * (W t * (c + f t))) =
      W period * y period - W 0 * y 0 := by
    apply integral_eq_sub_of_hasDerivAt_of_le period_pos.le (hWc.mul hyc)
      (hint := hD.intervalIntegrable_of_Icc period_pos.le)
    intro t ht
    have hyt := (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert (hW t ht).mul hyt using 1
    change q * (W t * (c + f t)) =
      W t * A t * y t + W t * (q * (c + f t - sin (x t) * y t))
    unfold A
    ring
  simp only [hT, h₀, mul_zero, sub_zero, integral_const_mul] at hFTC
  have hzero := (mul_eq_zero.mp hFTC).resolve_left hq
  have hsplit : (fun t ↦ W t * (c + f t)) = fun t ↦ c * W t + W t * f t := by
    funext t
    ring
  have hconst : IntervalIntegrable (fun t ↦ c * W t) MeasureTheory.volume 0 period :=
    (hWc.const_mul c).intervalIntegrable_of_Icc period_pos.le
  have hprod : IntervalIntegrable (fun t ↦ W t * f t) MeasureTheory.volume 0 period :=
    (hWc.mul hf).intervalIntegrable_of_Icc period_pos.le
  rw [hsplit, integral_add hconst hprod, integral_const_mul] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- A fixed-endpoint variation bounds its constant correction by the
supremum bound on the remaining perturbation. -/
theorem centeredVariation_abs_const_le {x y f : ℝ → ℝ} {c μ M : ℝ}
    (hμ : 0 < μ) (hx : ContinuousOn x (Icc 0 period)) (hf : ContinuousOn f (Icc 0 period))
    (hy : ∀ t ∈ Icc 0 period, HasDerivWithinAt y
      ((1 / μ) * (c + f t - sin (x t) * y t)) (Icc 0 period) t)
    (h₀ : y 0 = 0) (hT : y period = 0) (hb : ∀ t ∈ Icc 0 period, |f t| ≤ M) :
    |c| ≤ M := by
  let W : ℝ → ℝ := fun t ↦ exp (sensitivityExponent x μ t)
  have hpos : 0 < (∫ t in (0 : ℝ)..period, W t) :=
    centeredVariation_weight_integral_pos hx
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    |c| * (∫ t in (0 : ℝ)..period, W t) = |c * (∫ t in (0 : ℝ)..period, W t)| := by
      rw [abs_mul, abs_of_pos hpos]
    _ = |(∫ t in (0 : ℝ)..period, W t * f t)| := by
      change |c * (∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t))| = _
      rw [centeredVariation_endpoint_identity hμ hx hf hy h₀ hT, abs_neg]
    _ ≤ _ := centeredVariation_abs_weighted_integral_le hx hf hb

end Josephson

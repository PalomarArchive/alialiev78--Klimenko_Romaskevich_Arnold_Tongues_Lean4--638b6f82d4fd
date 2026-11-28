module

public import Josephson.CorrectedBesselEstimate
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Stability under uniform changes of the forcing

Scalar comparison controls the fixed-phase return bias. The same change of
forcing controls the normalized Fourier integral through its phase primitive.
-/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval NNReal

namespace Josephson

private theorem forcedPoincare_le_of_drive_lt {f g h : ℝ → ℝ} {L : ℝ≥0}
    {N M F a a' b μ x₀ : ℝ} (hμ : 0 < μ) (hf : LipschitzWith L f) (hfF : ∀ x, |f x| ≤ F)
    (hg : Continuous g) (hh : Continuous h) (hgN : ∀ t, |g t| ≤ N) (hhM : ∀ t, |h t| ≤ M)
    (hdrive : ∀ t ∈ Ico 0 period, a + b * g t < a' + b * h t) :
    forcedPoincare f g a b μ x₀ ≤ forcedPoincare f h a' b μ x₀ := by
  obtain ⟨x, hx, hx₀⟩ := exists_forcedTrajectory hf hg hfF hgN a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_forcedTrajectory hf hh hfF hhM a' b μ x₀
  rw [forcedPoincare_eq hf hx hx₀, forcedPoincare_eq hf hy hy₀]
  have hbound := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t ↦ x t - y t) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
    (hx.continuousOn.sub hy.continuousOn)
    (fun _ ht ↦ (hx.rightDeriv ht).sub (hy.rightDeriv ht))
    (by simp [hx₀, hy₀]) (fun t ↦ hasDerivAt_const t 0) (by
      intro t ht heq
      rw [sub_lt_zero, sub_eq_zero.mp heq]
      have h := div_lt_div_of_pos_right (hdrive t ht) hμ
      unfold forcedRhs
      convert add_lt_add_right h ((1 / μ) * f (y t)) using 1 <;> ring)
  exact sub_nonpos.mp (hbound (x := period) ⟨period_pos.le, le_rfl⟩)

private theorem forcedPhaseBias_le_add_of_forcing {g h : ℝ → ℝ} {N M μ ε : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hh : Continuous h)
    (hgN : ∀ t, |g t| ≤ N) (hhM : ∀ t, |h t| ≤ M)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (hhzero : (∫ t in (0 : ℝ)..period, h t) = 0)
    (hclose : ∀ t ∈ Icc 0 period, |g t - h t| ≤ ε) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    forcedPhaseBias g b μ k x₀ ≤ forcedPhaseBias h b μ k x₀ + |b| * ε := by
  let a := forcedPhaseBias g b μ k x₀
  let a' := forcedPhaseBias h b μ k x₀
  change a ≤ a' + |b| * ε
  by_contra! horder
  obtain ⟨c, hc₁, hc₂⟩ := exists_between horder
  have hdrive (t : ℝ) (ht : t ∈ Ico 0 period) : a' + b * h t < c + b * g t := by
    have hdiff : b * (h t - g t) ≤ |b| * ε := by
      calc
        _ ≤ |b * (h t - g t)| := le_abs_self _
        _ = |b| * |g t - h t| := by rw [abs_mul, abs_sub_comm (h t) (g t)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hclose t ⟨ht.1, ht.2.le⟩) (abs_nonneg b)
    linarith only [hdiff, hc₁]
  have hp := forcedPoincare_le_of_drive_lt (x₀ := x₀) hμ Real.lipschitzWith_cos abs_cos_le_one
    hh hg hhM hgN hdrive
  have hreturns : forcedPoincare cos g a b μ x₀ = x₀ + period * (k : ℝ) :=
    forcedPhaseBias_returns hμ hg hgN hgzero b k x₀
  have hreturns' : forcedPoincare cos h a' b μ x₀ = x₀ + period * (k : ℝ) :=
    forcedPhaseBias_returns hμ hh hhM hhzero b k x₀
  rw [hreturns', ← hreturns] at hp
  exact (not_le_of_gt hc₂) ((forcedPoincare_bias_strictMono hμ hg hgN b x₀).le_iff_le.mp hp)

/-- A uniform forcing perturbation of size `ε` changes the bias by at most `|b| * ε`. -/
theorem forcedPhaseBias_abs_sub_le_of_forcing {g h : ℝ → ℝ} {N M μ ε : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hh : Continuous h)
    (hgN : ∀ t, |g t| ≤ N) (hhM : ∀ t, |h t| ≤ M)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (hhzero : (∫ t in (0 : ℝ)..period, h t) = 0)
    (hclose : ∀ t ∈ Icc 0 period, |g t - h t| ≤ ε) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    |forcedPhaseBias g b μ k x₀ - forcedPhaseBias h b μ k x₀| ≤ |b| * ε := by
  have hforward := forcedPhaseBias_le_add_of_forcing hμ hg hh hgN hhM hgzero hhzero hclose b k x₀
  have hreverse := forcedPhaseBias_le_add_of_forcing hμ hh hg hhM hgN hhzero hgzero
    (fun t ht ↦ (abs_sub_comm (h t) (g t)).trans_le (hclose t ht)) b k x₀
  exact abs_le.mpr ⟨by linarith only [hreverse], by linarith only [hforward]⟩

/-- Uniform stability for the return with initial phase and winding number zero. -/
theorem forcedZeroReturnBias_abs_sub_le_of_forcing {g h : ℝ → ℝ} {N M μ ε : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hh : Continuous h)
    (hgN : ∀ t, |g t| ≤ N) (hhM : ∀ t, |h t| ≤ M)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (hhzero : (∫ t in (0 : ℝ)..period, h t) = 0)
    (hclose : ∀ t ∈ Icc 0 period, |g t - h t| ≤ ε) (b : ℝ) :
    |forcedZeroReturnBias g b μ - forcedZeroReturnBias h b μ| ≤ |b| * ε := by
  simpa only [forcedPhaseBias_zero_zero] using
    forcedPhaseBias_abs_sub_le_of_forcing hμ hg hh hgN hhM hgzero hhzero hclose b 0 0

private theorem responsePrimitive_abs_sub_le_of_forcing {g h : ℝ → ℝ} {ε t : ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (hclose : ∀ t ∈ Icc 0 period, |g t - h t| ≤ ε) (ht : t ∈ Icc 0 period) :
    |responsePrimitive g t - responsePrimitive h t| ≤ t * ε := by
  unfold responsePrimitive
  rw [← integral_sub (hg.intervalIntegrable 0 t) (hh.intervalIntegrable 0 t)]
  have hbound := norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s ↦ g s - h s) (C := ε) (fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      simpa only [Real.norm_eq_abs] using hclose s ⟨hs.1.le, hs.2.trans ht.2⟩)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1, mul_comm ε t] using hbound

/-- Stability of the normalized general Bessel integral under a uniform perturbation. -/
theorem forcedBesselJ_abs_sub_le_of_forcing {g h : ℝ → ℝ} {ε : ℝ}
    (hg : Continuous g) (hh : Continuous h)
    (hclose : ∀ t ∈ Icc 0 period, |g t - h t| ≤ ε) (k : ℤ) (z : ℝ) :
    |forcedBesselJ g k z - forcedBesselJ h k z| ≤ |z| * period * ε := by
  have hε := (abs_nonneg _).trans (hclose 0 ⟨le_rfl, period_pos.le⟩)
  have hgP : Continuous (responsePrimitive g) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (responsePrimitive_deriv hg t).continuousAt)
  have hhP : Continuous (responsePrimitive h) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (responsePrimitive_deriv hh t).continuousAt)
  let G : ℝ → ℝ := fun t ↦ (k : ℝ) * t - z * responsePrimitive g t
  let H : ℝ → ℝ := fun t ↦ (k : ℝ) * t - z * responsePrimitive h t
  have hG : Continuous (fun t ↦ cos (G t)) := by unfold G; fun_prop
  have hH : Continuous (fun t ↦ cos (H t)) := by unfold H; fun_prop
  change |(∫ t in (0 : ℝ)..period, cos (G t)) / period -
    (∫ t in (0 : ℝ)..period, cos (H t)) / period| ≤ _
  rw [← sub_div, abs_div, abs_of_pos period_pos,
    ← integral_sub (hG.intervalIntegrable 0 period) (hH.intervalIntegrable 0 period)]
  apply (div_le_iff₀ period_pos).mpr
  have hbound := norm_integral_le_of_norm_le_const (a := 0) (b := period)
    (f := fun t ↦ cos (G t) - cos (H t)) (C := |z| * period * ε) (fun t ht ↦ by
      rw [uIoc_of_le period_pos.le] at ht
      rw [Real.norm_eq_abs]
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [show G t - H t = -z * (responsePrimitive g t - responsePrimitive h t) by
        unfold G H
        ring, abs_mul, abs_neg, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg z)
      exact (responsePrimitive_abs_sub_le_of_forcing hg hh hclose ⟨ht.1.le, ht.2⟩).trans
        (mul_le_mul_of_nonneg_right ht.2 hε))
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos period_pos] using hbound

/-- The phase-zero Bessel error is uniformly continuous in the forcing at fixed parameters. -/
theorem forcedZeroReturnBias_bessel_abs_sub_le_of_forcing {g h : ℝ → ℝ} {N M μ ε : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hh : Continuous h)
    (hgN : ∀ t, |g t| ≤ N) (hhM : ∀ t, |h t| ≤ M)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (hhzero : (∫ t in (0 : ℝ)..period, h t) = 0)
    (hclose : ∀ t ∈ Icc 0 period, |g t - h t| ≤ ε) (b : ℝ) :
    |(forcedZeroReturnBias g b μ / μ + (1 / μ) * forcedBesselJ g 0 (-(b / μ))) -
      (forcedZeroReturnBias h b μ / μ + (1 / μ) * forcedBesselJ h 0 (-(b / μ)))| ≤
      ((|b| + |b / μ| * period) / μ) * ε := by
  let A := forcedZeroReturnBias g b μ
  let B := forcedZeroReturnBias h b μ
  let J := forcedBesselJ g 0 (-(b / μ))
  let K := forcedBesselJ h 0 (-(b / μ))
  have hb : |A - B| ≤ |b| * ε :=
    forcedZeroReturnBias_abs_sub_le_of_forcing hμ hg hh hgN hhM hgzero hhzero hclose b
  have hJ : |J - K| ≤ |b / μ| * period * ε := by
    simpa only [abs_neg] using forcedBesselJ_abs_sub_le_of_forcing hg hh hclose 0 (-(b / μ))
  have hq := one_div_pos.mpr hμ
  change |(A / μ + (1 / μ) * J) - (B / μ + (1 / μ) * K)| ≤ _
  rw [show (A / μ + (1 / μ) * J) - (B / μ + (1 / μ) * K) =
    (1 / μ) * ((A - B) + (J - K)) by ring, abs_mul, abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hb hJ)) hq.le).trans_eq
    (by ring)

end Josephson

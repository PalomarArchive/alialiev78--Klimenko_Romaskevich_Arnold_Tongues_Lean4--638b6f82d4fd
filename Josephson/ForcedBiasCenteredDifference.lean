module

public import Josephson.ForcedBiasAnalytic
import Josephson.CenteredDifferenceCalculus
import Josephson.ForcedTrajectoryCenteredVariation
import Mathlib.Tactic

/-! Uniform cubic error in the central difference of the forced return bias. -/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval NNReal

namespace Josephson

/-- At fixed damping and turn count, the central difference of the return
bias has a cubic remainder bounded independently of the forcing amplitude.
The bound uses only a uniform bound on the forcing and positive damping. -/
theorem forcedPhaseBias_centered_difference_cubic {g : ℝ → ℝ} {N : ℝ≥0} {μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (k : ℤ) (x₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b h : ℝ,
      let A := fun u ↦ forcedPhaseBias g u μ k x₀
      |A (b + h) - A (b - h) - 2 * h * deriv A b| ≤ C * |h| ^ 3 := by
  let A (b : ℝ) := forcedPhaseBias g b μ k x₀
  let pathFactor := exp ((1 / μ) * period) - 1
  let linearBound := pathFactor * (2 * (N : ℝ))
  let quadraticError := 2 * linearBound ^ 2
  let quadraticBound := pathFactor * (2 * quadraticError)
  let cubicError := quadraticBound * (2 * linearBound) + (2 * linearBound) ^ 3
  have hPath : 0 ≤ pathFactor :=
    sub_nonneg.mpr (one_le_exp (mul_nonneg (one_div_pos.mpr hμ).le period_pos.le))
  have hLinear : 0 ≤ linearBound := by unfold linearBound; positivity
  have hQuadraticError : 0 ≤ quadraticError := by unfold quadraticError; positivity
  have hQuadratic : 0 ≤ quadraticBound := by unfold quadraticBound; positivity
  have hCubic : 0 ≤ cubicError := by unfold cubicError; positivity
  have hBias : LipschitzWith N A := forcedPhaseBias_lipschitz_amplitude hμ hg hgN hgzero k x₀
  refine ⟨cubicError, hCubic, ?_⟩
  intro b
  obtain ⟨x, hx, hx₀, hxT⟩ := exists_forcedTrajectory_phaseReturn hμ hg hgN hgzero b k x₀
  let w (t : ℝ) := exp (sensitivityExponent x μ t)
  let mass := ∫ t in (0 : ℝ)..period, w t
  let mean := (∫ t in (0 : ℝ)..period, w t * g t) / mass
  have hw : ContinuousOn w (Icc 0 period) :=
    centeredVariation_weight_continuousOn hx.continuousOn
  have hmass : 0 < mass := centeredVariation_weight_integral_pos hx.continuousOn
  have hChange (b' : ℝ) (x' : ℝ → ℝ) (hx' : IsForcedTrajectory cos g (A b') b' μ x')
      (hx'₀ : x' 0 = x₀) (t : ℝ) (ht : t ∈ Icc 0 period) :
      |x' t - x t| ≤ linearBound * |b' - b| := by
    have h := forcedTrajectory_distance_bound hμ hgN hx hx' (hx₀.trans hx'₀.symm) ht
    have hA : |A b' - A b| ≤ (N : ℝ) * |b' - b| := by
      simpa only [Real.dist_eq] using hBias.dist_le_mul b' b
    calc
      _ ≤ pathFactor * (|A b' - A b| + (N : ℝ) * |b' - b|) := h
      _ ≤ pathFactor * ((N : ℝ) * |b' - b| + (N : ℝ) * |b' - b|) :=
        mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) hPath
      _ = linearBound * |b' - b| := by unfold linearBound; ring
  have hApprox (h : ℝ) :
      |A (b + h) - A (b - h) - 2 * h * (-mean)| ≤ cubicError * |h| ^ 3 := by
    obtain ⟨xPlus, hxPlus, hxPlus₀, hxPlusT⟩ :=
      exists_forcedTrajectory_phaseReturn hμ hg hgN hgzero (b + h) k x₀
    obtain ⟨xMinus, hxMinus, hxMinus₀, hxMinusT⟩ :=
      exists_forcedTrajectory_phaseReturn hμ hg hgN hgzero (b - h) k x₀
    let u (t : ℝ) := xPlus t - x t
    let v (t : ℝ) := xMinus t - x t
    let S (t : ℝ) := u t + v t
    let Q (t : ℝ) := xPlus t - xMinus t
    let cSum := A (b + h) + A (b - h) - 2 * A b
    let cDiff := A (b + h) - A (b - h)
    let R (y : ℝ → ℝ) (t : ℝ) := cos (y t) - cos (x t) + sin (x t) * (y t - x t)
    let fSum (t : ℝ) := R xPlus t + R xMinus t
    let fDiff (t : ℝ) := cos (xPlus t) - cos (xMinus t) + sin (x t) * Q t
    have hu (t : ℝ) (ht : t ∈ Icc 0 period) : |u t| ≤ linearBound * |h| := by
      simpa only [u, add_sub_cancel_left] using hChange (b + h) xPlus hxPlus hxPlus₀ t ht
    have hv (t : ℝ) (ht : t ∈ Icc 0 period) : |v t| ≤ linearBound * |h| := by
      simpa only [v, show b - h - b = -h by ring, abs_neg] using
        hChange (b - h) xMinus hxMinus hxMinus₀ t ht
    have hR_cont (y : ℝ → ℝ) (hy : ContinuousOn y (Icc 0 period)) :
        ContinuousOn (R y) (Icc 0 period) :=
      ((continuous_cos.comp_continuousOn hy).sub
        (continuous_cos.comp_continuousOn hx.continuousOn)).add
        ((continuous_sin.comp_continuousOn hx.continuousOn).mul (hy.sub hx.continuousOn))
    have hfSum : ContinuousOn fSum (Icc 0 period) :=
      (hR_cont xPlus hxPlus.continuousOn).add (hR_cont xMinus hxMinus.continuousOn)
    have hSumDeriv (t : ℝ) (ht : t ∈ Icc 0 period) :
        HasDerivWithinAt S
          ((1 / μ) * (cSum + fSum t - sin (x t) * S t)) (Icc 0 period) t := by
      convert ((hxPlus t ht).sub (hx t ht)).add ((hxMinus t ht).sub (hx t ht)) using 1
      dsimp only [S, cSum, fSum, R, u, v, Pi.add_apply, Pi.sub_apply]
      ring
    have hS₀ : S 0 = 0 := by simp [S, u, v, hx₀, hxPlus₀, hxMinus₀]
    have hST : S period = 0 := by simp [S, u, v, hxT, hxPlusT, hxMinusT]
    have hSumError (t : ℝ) (ht : t ∈ Icc 0 period) :
        |fSum t| ≤ quadraticError * |h| ^ 2 := by
      have hPlus : |R xPlus t| ≤ |u t| ^ 2 := by
        simpa only [R, u, show x t + (xPlus t - x t) = xPlus t by ring] using
          abs_cos_add_sub_cos_add_sin_mul_le (x t) (u t)
      have hMinus : |R xMinus t| ≤ |v t| ^ 2 := by
        simpa only [R, v, show x t + (xMinus t - x t) = xMinus t by ring] using
          abs_cos_add_sub_cos_add_sin_mul_le (x t) (v t)
      calc
        |fSum t| ≤ |R xPlus t| + |R xMinus t| := abs_add_le _ _
        _ ≤ (linearBound * |h|) ^ 2 + (linearBound * |h|) ^ 2 :=
          add_le_add (hPlus.trans (pow_le_pow_left₀ (abs_nonneg _) (hu t ht) 2))
            (hMinus.trans (pow_le_pow_left₀ (abs_nonneg _) (hv t ht) 2))
        _ = quadraticError * |h| ^ 2 := by unfold quadraticError; ring
    have hcSum : |cSum| ≤ quadraticError * |h| ^ 2 :=
      centeredVariation_abs_const_le hμ hx.continuousOn hfSum hSumDeriv hS₀ hST hSumError
    have hSumBound (t : ℝ) (ht : t ∈ Icc 0 period) :
        |S t| ≤ quadraticBound * |h| ^ 2 := by
      have hForcing (s : ℝ) (hs : s ∈ Icc 0 period) :
          |cSum + fSum s| ≤ (2 * quadraticError) * |h| ^ 2 := by
        calc
          _ ≤ |cSum| + |fSum s| := abs_add_le _ _
          _ ≤ quadraticError * |h| ^ 2 + quadraticError * |h| ^ 2 :=
            add_le_add hcSum (hSumError s hs)
          _ = _ := by ring
      have hEst := centeredVariation_abs_le hμ (by positivity) hSumDeriv hS₀ hForcing ht
      exact hEst.trans_eq (by unfold quadraticBound pathFactor; ring)
    have hQ_eq (t : ℝ) : u t - v t = Q t := by unfold u v Q; ring
    have hQBound (t : ℝ) (ht : t ∈ Icc 0 period) : |Q t| ≤ (2 * linearBound) * |h| := by
      rw [← hQ_eq]
      calc
        _ ≤ |u t| + |v t| := abs_sub _ _
        _ ≤ linearBound * |h| + linearBound * |h| := add_le_add (hu t ht) (hv t ht)
        _ = _ := by ring
    have hDiffError (t : ℝ) (ht : t ∈ Icc 0 period) :
        |fDiff t| ≤ cubicError * |h| ^ 3 := by
      have hPlus : x t + u t = xPlus t := by unfold u; ring
      have hMinus : x t + v t = xMinus t := by unfold v; ring
      calc
        _ ≤ |S t| * |Q t| + |Q t| ^ 3 := by
          simpa only [fDiff, S, hPlus, hMinus, hQ_eq] using
            abs_cos_add_sub_cos_add_add_sin_mul_le (x t) (u t) (v t)
        _ ≤ (quadraticBound * |h| ^ 2) * ((2 * linearBound) * |h|) +
            ((2 * linearBound) * |h|) ^ 3 :=
          add_le_add (mul_le_mul (hSumBound t ht) (hQBound t ht) (abs_nonneg _) (by positivity))
            (pow_le_pow_left₀ (abs_nonneg _) (hQBound t ht) 3)
        _ = _ := by unfold cubicError; ring
    have hDiff_cont : ContinuousOn fDiff (Icc 0 period) :=
      ((continuous_cos.comp_continuousOn hxPlus.continuousOn).sub
        (continuous_cos.comp_continuousOn hxMinus.continuousOn)).add
        ((continuous_sin.comp_continuousOn hx.continuousOn).mul
          (hxPlus.continuousOn.sub hxMinus.continuousOn))
    have hDiffDeriv (t : ℝ) (ht : t ∈ Icc 0 period) :
        HasDerivWithinAt Q
          ((1 / μ) * (cDiff + (2 * h * g t + fDiff t) - sin (x t) * Q t))
          (Icc 0 period) t := by
      convert (hxPlus t ht).sub (hxMinus t ht) using 1
      dsimp only [cDiff, fDiff, Q, Pi.sub_apply]
      ring
    have hQ₀ : Q 0 = 0 := by simp [Q, hxPlus₀, hxMinus₀]
    have hQT : Q period = 0 := by simp [Q, hxPlusT, hxMinusT]
    have hEndpoint := centeredVariation_endpoint_identity hμ hx.continuousOn
      ((continuousOn_const.mul hg.continuousOn).add hDiff_cont) hDiffDeriv hQ₀ hQT
    change cDiff * mass = -(∫ t in (0 : ℝ)..period, w t * (2 * h * g t + fDiff t))
      at hEndpoint
    have hWeight_g : IntervalIntegrable (fun t ↦ w t * g t) MeasureTheory.volume 0 period :=
      (hw.mul hg.continuousOn).intervalIntegrable_of_Icc period_pos.le
    have hWeight_diff : IntervalIntegrable (fun t ↦ w t * fDiff t) MeasureTheory.volume 0 period :=
      (hw.mul hDiff_cont).intervalIntegrable_of_Icc period_pos.le
    have hSplit :
        (∫ t in (0 : ℝ)..period, w t * (2 * h * g t + fDiff t)) =
          2 * h * (∫ t in (0 : ℝ)..period, w t * g t) +
            (∫ t in (0 : ℝ)..period, w t * fDiff t) := by
      rw [show (fun t ↦ w t * (2 * h * g t + fDiff t)) =
        (fun t ↦ (2 * h) * (w t * g t) + w t * fDiff t) by funext t; ring,
        integral_add (hWeight_g.const_mul _) hWeight_diff, integral_const_mul]
    rw [hSplit] at hEndpoint
    have hMean : mean * mass = (∫ t in (0 : ℝ)..period, w t * g t) :=
      div_mul_cancel₀ _ hmass.ne'
    have hIdentity : (cDiff + 2 * h * mean) * mass =
        -(∫ t in (0 : ℝ)..period, w t * fDiff t) := by
      rw [show (cDiff + 2 * h * mean) * mass = cDiff * mass + (2 * h) * (mean * mass) by ring,
        hEndpoint, hMean]
      ring
    have hError : |(∫ t in (0 : ℝ)..period, w t * fDiff t)| ≤
        (cubicError * |h| ^ 3) * mass :=
      centeredVariation_abs_weighted_integral_le hx.continuousOn hDiff_cont hDiffError
    have hBound : |cDiff + 2 * h * mean| ≤ cubicError * |h| ^ 3 := by
      apply (mul_le_mul_iff_left₀ hmass).mp
      calc
        _ = |(cDiff + 2 * h * mean) * mass| := by rw [abs_mul, abs_of_pos hmass]
        _ ≤ (cubicError * |h| ^ 3) * mass := by rw [hIdentity, abs_neg]; exact hError
    simpa only [cDiff, mul_neg, sub_neg_eq_add] using hBound
  have hDeriv : HasDerivAt A (deriv A b) b :=
    (analyticAt_forcedPhaseBias hμ hg hgN hgzero k x₀ b).differentiableAt.hasDerivAt
  have hDeriv_eq : deriv A b = -mean :=
    deriv_eq_of_centered_difference_cubic hDeriv hCubic hApprox
  intro h
  change |A (b + h) - A (b - h) - 2 * h * deriv A b| ≤ cubicError * |h| ^ 3
  rw [hDeriv_eq]
  exact hApprox h

end Josephson

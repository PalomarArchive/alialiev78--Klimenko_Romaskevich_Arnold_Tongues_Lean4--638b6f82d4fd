module

public import Josephson.CorrectedBesselEstimate
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! Frequency derivatives of the generalized Bessel integral. -/

@[expose] public section

open Filter MeasureTheory Real Set intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- Differentiation of the generalized Bessel integral at negative argument,
with respect to the positive frequency variable. -/
theorem hasDerivAt_forcedBesselJ_neg {g : ℝ → ℝ} (hg : Continuous g) (k : ℤ) (z : ℝ) :
    HasDerivAt (fun w ↦ forcedBesselJ g k (-w))
      (-((∫ t in (0 : ℝ)..period, responsePrimitive g t *
        sin ((k : ℝ) * t + z * responsePrimitive g t)) / period)) z := by
  let G := responsePrimitive g
  let θ (w t : ℝ) := (k : ℝ) * t + w * G t
  let F (w t : ℝ) := cos (θ w t)
  let D (w t : ℝ) := -(G t * sin (θ w t))
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun t ↦
    (responsePrimitive_deriv hg t).continuousAt
  have hθ (w : ℝ) : Continuous (θ w) :=
    (continuous_const.mul continuous_id).add (hG.const_mul w)
  have hF (w : ℝ) : Continuous (F w) := continuous_cos.comp (hθ w)
  have hD : Continuous (D z) := (hG.mul (continuous_sin.comp (hθ z))).neg
  have hFderiv (w t : ℝ) : HasDerivAt (fun v ↦ F v t) (D w t) w := by
    have hd : HasDerivAt (fun v ↦ θ v t) (G t) w := by
      simpa only [θ, id_eq, one_mul] using
        (((hasDerivAt_id w).mul_const (G t)).const_add ((k : ℝ) * t))
    convert hd.cos using 1
    dsimp only [D]
    ring
  have hb (w t : ℝ) : ‖D w t‖ ≤ |G t| := by
    rw [Real.norm_eq_abs, show D w t = -(G t * sin (θ w t)) from rfl, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := period)
    (bound := fun t ↦ |G t|) (s := univ)
    (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 z)
    (Eventually.of_forall fun w ↦ (hF w).aestronglyMeasurable)
    ((hF z).intervalIntegrable _ _) hD.aestronglyMeasurable
    (Eventually.of_forall fun t _ w _ ↦ hb w t) (hG.abs.intervalIntegrable _ _)
    (Eventually.of_forall fun t _ w _ ↦ hFderiv w t)).2.div_const period
  simpa only [F, D, θ, G, forcedBesselJ, neg_mul, sub_neg_eq_add,
    intervalIntegral.integral_neg, neg_div] using h

/-- The modulus of the normalized real Fourier integral is at most one. -/
theorem abs_forcedBesselJ_le_one (g : ℝ → ℝ) (k : ℤ) (z : ℝ) :
    |forcedBesselJ g k z| ≤ 1 := by
  unfold forcedBesselJ
  rw [abs_div, abs_of_pos period_pos, div_le_one period_pos, ← Real.norm_eq_abs]
  calc
    _ ≤ (1 : ℝ) * |period - 0| := norm_integral_le_of_norm_le_const (by
      intro t _
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _)
    _ = period := by rw [one_mul, sub_zero, abs_of_pos period_pos]

end Josephson

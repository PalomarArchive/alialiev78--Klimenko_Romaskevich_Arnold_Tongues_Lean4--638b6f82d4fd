module

public import Josephson.ForcedBesselParameterDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! A frequency-uniform cubic estimate for the centered difference. -/

@[expose] public section

open Filter Real intervalIntegral
open scoped Interval

namespace Josephson

/-- The centered finite difference of the generalized Bessel integral
approximates twice the step times its derivative with a uniform cubic error. -/
theorem forcedBesselJ_neg_centeredDifference_cubic {g : ℝ → ℝ}
    (hg : Continuous g) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z h : ℝ,
      |forcedBesselJ g k (-(z + h)) - forcedBesselJ g k (-(z - h)) -
        2 * h * deriv (fun u : ℝ ↦ forcedBesselJ g k (-u)) z| ≤ C * |h| ^ 3 := by
  let G := responsePrimitive g
  let C := (1 / (3 * period)) * (∫ t in (0 : ℝ)..period, |G t| ^ 3)
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun t ↦
    (responsePrimitive_deriv hg t).continuousAt
  have hC : 0 ≤ C := by
    refine mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) period_pos.le))
      (integral_nonneg period_pos.le ?_)
    intro t _
    positivity
  refine ⟨C, hC, fun z h ↦ ?_⟩
  let J (u : ℝ) := forcedBesselJ g k (-u)
  let θ (t : ℝ) := (k : ℝ) * t + z * G t
  let P (t : ℝ) := cos (θ t + h * G t)
  let M (t : ℝ) := cos (θ t - h * G t)
  let F (t : ℝ) := G t * sin (θ t)
  let D (t : ℝ) := P t - M t + (2 * h) * F t
  have hθ : Continuous θ := (continuous_const.mul continuous_id).add (hG.const_mul z)
  have hP : Continuous P := continuous_cos.comp (hθ.add (hG.const_mul h))
  have hM : Continuous M := continuous_cos.comp (hθ.sub (hG.const_mul h))
  have hF : Continuous F := hG.mul (continuous_sin.comp hθ)
  have hJshift (s : ℝ) :
      J (z + s) = (∫ t in (0 : ℝ)..period, cos (θ t + s * G t)) / period := by
    unfold J forcedBesselJ
    simp only [neg_mul, sub_neg_eq_add]
    congr 1
    apply integral_congr
    intro t _
    change cos ((k : ℝ) * t + (z + s) * G t) = cos (θ t + s * G t)
    congr 1
    unfold θ
    ring
  have hJminus : J (z - h) = (∫ t in (0 : ℝ)..period, M t) / period := by
    simpa only [M, sub_eq_add_neg, neg_mul] using hJshift (-h)
  have hderiv : deriv J z = -((∫ t in (0 : ℝ)..period, F t) / period) :=
    (hasDerivAt_forcedBesselJ_neg hg k z).deriv
  have hsplit : (∫ t in (0 : ℝ)..period, D t) =
      (∫ t in (0 : ℝ)..period, P t) - (∫ t in (0 : ℝ)..period, M t) +
        (2 * h) * (∫ t in (0 : ℝ)..period, F t) := by
    have hPM : IntervalIntegrable (fun t ↦ P t - M t) MeasureTheory.volume 0 period :=
      (hP.sub hM).intervalIntegrable _ _
    unfold D
    rw [integral_add hPM ((hF.const_mul (2 * h)).intervalIntegrable _ _),
      integral_sub (hP.intervalIntegrable _ _) (hM.intervalIntegrable _ _), integral_const_mul]
  have hformula : J (z + h) - J (z - h) - 2 * h * deriv J z =
      (∫ t in (0 : ℝ)..period, D t) / period := by
    rw [show J (z + h) = (∫ t in (0 : ℝ)..period, P t) / period from hJshift h,
      hJminus, hderiv, hsplit]
    ring
  have hpoint (t : ℝ) : |D t| ≤ (|h| ^ 3 / 3) * |G t| ^ 3 := by
    have hD : D t = (2 * sin (θ t)) * (h * G t - sin (h * G t)) := by
      unfold D P M F
      rw [cos_add, cos_sub]
      ring
    rw [hD, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ 2 * |h * G t - sin (h * G t)| :=
        mul_le_mul_of_nonneg_right (by linarith only [abs_sin_le_one (θ t)]) (abs_nonneg _)
      _ ≤ 2 * (|h * G t| ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (abs_sub_sin_le _) (by norm_num)
      _ = (|h| ^ 3 / 3) * |G t| ^ 3 := by rw [abs_mul]; ring
  have hInt : |∫ t in (0 : ℝ)..period, D t| ≤
      (|h| ^ 3 / 3) * (∫ t in (0 : ℝ)..period, |G t| ^ 3) := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le period_pos.le
      (Eventually.of_forall fun t _ ↦ by simpa only [Real.norm_eq_abs] using hpoint t)
      (((hG.abs.pow 3).const_mul (|h| ^ 3 / 3)).intervalIntegrable _ _)
  change |J (z + h) - J (z - h) - 2 * h * deriv J z| ≤ C * |h| ^ 3
  rw [hformula, abs_div, abs_of_pos period_pos]
  exact (div_le_div_of_nonneg_right hInt period_pos.le).trans_eq (by unfold C; ring)

end Josephson

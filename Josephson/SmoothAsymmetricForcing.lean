module

public import Josephson.AsymmetricForcing
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Smooth approximations with uniform Section 5 constants

A smooth approximation of absolute value preserves the cosine zeros. The
coefficient of the squared cosine is chosen to keep the forcing mean zero.
-/

@[expose] public section

open Real Set Function MeasureTheory intervalIntegral
open scoped Interval Topology NNReal

namespace Josephson

/-- The even smooth approximation to absolute value used in the forcing. -/
noncomputable def roundedAbs (ε u : ℝ) : ℝ := √(u ^ 2 + ε ^ 2) - ε

/-- Normalization coefficient which makes the smoothing mean zero. -/
noncomputable def smoothAsymmetricCoeff (ε : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, roundedAbs ε (cos t)) / π

/-- Smooth mean-zero approximation to the asymmetric Section 5 forcing. -/
noncomputable def smoothAsymmetricForcing (ε t : ℝ) : ℝ :=
  cos t + (1 / 4) * (roundedAbs ε (cos t) - smoothAsymmetricCoeff ε * (cos t) ^ 2)

private theorem abs_le_roundedAbs_add (ε u : ℝ) : |u| ≤ roundedAbs ε u + ε := by
  unfold roundedAbs
  rw [sub_add_cancel]
  exact le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg ε))

private theorem roundedAbs_nonneg (ε u : ℝ) : 0 ≤ roundedAbs ε u := by
  exact sub_nonneg.mpr (le_sqrt_of_sq_le (by nlinarith only [sq_nonneg u]))

private theorem roundedAbs_le_abs {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    roundedAbs ε u ≤ |u| := by
  unfold roundedAbs
  apply sub_le_iff_le_add.mpr
  apply sqrt_le_iff.mpr
  exact ⟨add_nonneg (abs_nonneg _) hε, by nlinarith only [sq_abs u, mul_nonneg (abs_nonneg u) hε]⟩

private theorem roundedAbs_zero {ε : ℝ} (hε : 0 ≤ ε) : roundedAbs ε 0 = 0 :=
  le_antisymm (by simpa only [abs_zero] using roundedAbs_le_abs hε 0) (roundedAbs_nonneg ε 0)

private theorem roundedAbs_differentiable {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (roundedAbs ε) (u / √(u ^ 2 + ε ^ 2)) u := by
  have hs : 0 < u ^ 2 + ε ^ 2 := by positivity
  convert ((((hasDerivAt_id u).pow 2).add_const (ε ^ 2)).sqrt hs.ne').sub_const ε using 1
  · rfl
  · norm_num [Pi.pow_apply, id_eq]
    field_simp [(sqrt_pos.2 hs).ne']

private theorem roundedAbs_lipschitz {ε : ℝ} (hε : 0 < ε) : LipschitzWith 1 (roundedAbs ε) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun u ↦ (roundedAbs_differentiable hε u).differentiableAt)
  intro u
  rw [(roundedAbs_differentiable hε u).deriv]
  change ‖u / √(u ^ 2 + ε ^ 2)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (by positivity), one_mul]
  exact le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg ε))

private theorem roundedAbs_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (roundedAbs ε) := by
  unfold roundedAbs
  exact (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun u ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hε)))).sub contDiff_const

private theorem roundedAbs_analyticAt {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    AnalyticAt ℝ (roundedAbs ε) u := by
  have hpos (v : ℝ) : 0 < v ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hε)
  have heq : roundedAbs ε =
      fun v ↦ exp (log (v ^ 2 + ε ^ 2) * (1 / 2)) - ε := by
    funext v
    rw [roundedAbs, sqrt_eq_rpow, rpow_def_of_pos (hpos v)]
  rw [heq]
  have hid : AnalyticAt ℝ (fun v : ℝ ↦ v) u := analyticAt_id
  have hbase : AnalyticAt ℝ (fun v ↦ v ^ 2 + ε ^ 2) u :=
    (hid.pow 2).add analyticAt_const
  exact (((hbase.log (hpos u)).mul analyticAt_const).rexp').sub analyticAt_const

/-- A positive smoothing parameter makes the forcing real analytic everywhere. -/
theorem smoothAsymmetricForcing_analyticAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    AnalyticAt ℝ (smoothAsymmetricForcing ε) t := by
  have hcos : AnalyticAt ℝ cos t := analyticAt_cos
  unfold smoothAsymmetricForcing
  exact hcos.add (analyticAt_const.mul
    (((roundedAbs_analyticAt hε (cos t)).comp hcos).sub
      (analyticAt_const.mul (hcos.pow 2))))

theorem smoothAsymmetricForcing_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (smoothAsymmetricForcing ε) := by
  unfold smoothAsymmetricForcing
  exact contDiff_cos.add (contDiff_const.mul
    (((roundedAbs_contDiff hε).comp contDiff_cos).sub (contDiff_const.mul (contDiff_cos.pow 2))))

theorem smoothAsymmetricForcing_periodic (ε : ℝ) : Periodic (smoothAsymmetricForcing ε) period := by
  intro t
  simp only [smoothAsymmetricForcing, period, cos_add_two_pi]

theorem smoothAsymmetricForcing_even (ε t : ℝ) :
    smoothAsymmetricForcing ε (-t) = smoothAsymmetricForcing ε t := by
  simp only [smoothAsymmetricForcing, cos_neg]

private theorem roundedAbs_integrable {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (fun t ↦ roundedAbs ε (cos t)) volume 0 period :=
  ((roundedAbs_contDiff hε).continuous.comp continuous_cos).intervalIntegrable _ _

private theorem smoothAsymmetricCoeff_nonneg (ε : ℝ) :
    0 ≤ smoothAsymmetricCoeff ε := by
  apply div_nonneg _ pi_pos.le
  exact integral_nonneg period_pos.le (fun u _ ↦ roundedAbs_nonneg ε (cos u))

private theorem smoothAsymmetricCoeff_le {ε : ℝ} (hε : 0 < ε) :
    smoothAsymmetricCoeff ε ≤ 4 / π := by
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rw [← integral_absolute_cos]
  exact intervalIntegral.integral_mono_on period_pos.le (roundedAbs_integrable hε)
    (continuous_cos.abs.intervalIntegrable _ _) (fun u _ ↦ roundedAbs_le_abs hε.le (cos u))

private theorem smoothAsymmetricCoeff_le_four_thirds {ε : ℝ} (hε : 0 < ε) :
    smoothAsymmetricCoeff ε ≤ 4 / 3 := (smoothAsymmetricCoeff_le hε).trans <|
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) pi_gt_three.le

theorem smoothAsymmetricForcing_mean_zero {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (0 : ℝ)..period, smoothAsymmetricForcing ε t) = 0 := by
  have hC : IntervalIntegrable cos volume 0 period := continuous_cos.intervalIntegrable _ _
  have hS : IntervalIntegrable (fun t ↦ smoothAsymmetricCoeff ε * cos t ^ 2) volume 0 period :=
    ((continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
  have hsq : (∫ t in (0 : ℝ)..period, cos t ^ 2) = π := by
    rw [integral_cos_sq]
    unfold period
    simp only [cos_two_pi, sin_two_pi, mul_zero, sin_zero, sub_zero, zero_add]
    ring
  unfold smoothAsymmetricForcing
  rw [intervalIntegral.integral_add hC (((roundedAbs_integrable hε).sub hS).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (roundedAbs_integrable hε) hS,
    intervalIntegral.integral_const_mul, hsq, integral_cos]
  have he : sin period = 0 := by simp [period]
  simp only [he, sin_zero, sub_zero, zero_add]
  rw [smoothAsymmetricCoeff, div_mul_cancel₀ _ pi_ne_zero, sub_self, mul_zero]

private theorem abs_sub_le_add_abs (u v : ℝ) : |u - v| ≤ |u| + |v| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)

theorem smoothAsymmetricForcing_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |smoothAsymmetricForcing ε t| ≤ 2 := by
  let u := cos t
  let A := smoothAsymmetricCoeff ε
  have hu : |u| ≤ 1 := abs_cos_le_one t
  have hsq : u ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have ha : 0 ≤ A := smoothAsymmetricCoeff_nonneg ε
  have ha' : A ≤ 4 / 3 := smoothAsymmetricCoeff_le_four_thirds hε
  have hp : A * u ^ 2 ≤ 4 / 3 := by
    simpa only [mul_one] using mul_le_mul ha' hsq (sq_nonneg u) (by norm_num : (0 : ℝ) ≤ 4 / 3)
  change (|u + (1 / 4) * (roundedAbs ε u - A * u ^ 2)| ≤ 2)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h := abs_sub_le_add_abs (roundedAbs ε u) (A * u ^ 2)
  rw [abs_of_nonneg (roundedAbs_nonneg ε u), abs_of_nonneg (mul_nonneg ha (sq_nonneg u))] at h
  linarith only [h, hu, hp, roundedAbs_le_abs hε.le u]

theorem smoothAsymmetricForcing_lipschitz {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 2 (smoothAsymmetricForcing ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := cos x
  let v := cos y
  let A := smoothAsymmetricCoeff ε
  have hu := abs_cos_le_one x
  have hv := abs_cos_le_one y
  have hcos : |u - v| ≤ |x - y| := abs_cos_sub_cos_le x y
  have hsum : |u + v| ≤ 2 := (abs_add_le _ _).trans (by linarith only [hu, hv])
  have hsq : |u ^ 2 - v ^ 2| ≤ 2 * |u - v| := by
    rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have hr : |roundedAbs ε u - roundedAbs ε v| ≤ |u - v| := by
    have h := (roundedAbs_lipschitz hε).dist_le_mul u v
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h
  have ha : 0 ≤ A := smoothAsymmetricCoeff_nonneg ε
  have ha' : A ≤ 3 / 2 := (smoothAsymmetricCoeff_le_four_thirds hε).trans (by norm_num)
  have hprod := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ 2 * |u - v|)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  change |smoothAsymmetricForcing ε x - smoothAsymmetricForcing ε y| ≤ 2 * |x - y|
  have he : smoothAsymmetricForcing ε x - smoothAsymmetricForcing ε y =
      (u - v) + (1 / 4 : ℝ) * ((roundedAbs ε u - roundedAbs ε v) - A * (u ^ 2 - v ^ 2)) := by
    unfold smoothAsymmetricForcing u v A
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h := abs_sub_le_add_abs (roundedAbs ε u - roundedAbs ε v) (A * (u ^ 2 - v ^ 2))
  rw [abs_mul, abs_of_nonneg ha] at h
  linarith only [h, hr, mul_le_mul_of_nonneg_left hsq ha, hprod, hcos]

theorem smoothAsymmetricForcing_abs_ge {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (2 / 3 : ℝ) * |cos t| ≤ |smoothAsymmetricForcing ε t| := by
  let u := cos t
  let A := smoothAsymmetricCoeff ε
  have hu : |u| ≤ 1 := abs_cos_le_one t
  change (2 / 3 : ℝ) * |u| ≤ |u + (1 / 4) * (roundedAbs ε u - A * u ^ 2)|
  rcases le_total 0 u with hp | hn
  · rw [abs_of_nonneg hp] at hu ⊢
    have hsq : u ^ 2 ≤ u := by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hu)]
    have hprod : A * u ^ 2 ≤ (4 / 3) * u :=
      mul_le_mul (smoothAsymmetricCoeff_le_four_thirds hε) hsq (sq_nonneg _) (by norm_num)
    exact (show (2 / 3 : ℝ) * u ≤ u + (1 / 4) * (roundedAbs ε u - A * u ^ 2) by
      linarith only [hprod, roundedAbs_nonneg ε u]).trans (le_abs_self _)
  · rw [abs_of_nonpos hn]
    have hprod : 0 ≤ A * u ^ 2 := mul_nonneg (smoothAsymmetricCoeff_nonneg ε) (sq_nonneg u)
    have h := roundedAbs_le_abs hε.le u
    rw [abs_of_nonpos hn] at h
    exact (show (2 / 3 : ℝ) * (-u) ≤ -(u + (1 / 4) * (roundedAbs ε u - A * u ^ 2)) by
      linarith only [hprod, h, hn]).trans (neg_le_abs _)

theorem smoothAsymmetricForcing_sublevel {ε : ℝ} (hε : 0 < ε) :
    ForcingSublevelBound (smoothAsymmetricForcing ε) 4 12 :=
  forcingSublevelBound_of_cosine_lower _ (smoothAsymmetricForcing_abs_ge hε)

/-- The same Section 5 constants hold uniformly throughout the smooth family. -/
theorem smoothAsymmetricForcing_hypotheses {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (smoothAsymmetricForcing ε) ∧
    Periodic (smoothAsymmetricForcing ε) period ∧
    (∀ t, smoothAsymmetricForcing ε (-t) = smoothAsymmetricForcing ε t) ∧
    (∫ t in (0 : ℝ)..period, smoothAsymmetricForcing ε t) = 0 ∧
    (∀ t, |smoothAsymmetricForcing ε t| ≤ 2) ∧
    LipschitzWith 2 (smoothAsymmetricForcing ε) ∧
    ForcingSublevelBound (smoothAsymmetricForcing ε) 4 12 :=
  ⟨smoothAsymmetricForcing_contDiff hε, smoothAsymmetricForcing_periodic ε,
    smoothAsymmetricForcing_even ε, smoothAsymmetricForcing_mean_zero hε,
    smoothAsymmetricForcing_bound hε, smoothAsymmetricForcing_lipschitz hε,
    smoothAsymmetricForcing_sublevel hε⟩

private theorem smoothAsymmetricCoeff_error {ε : ℝ} (hε : 0 < ε) :
    |smoothAsymmetricCoeff ε - 4 / π| ≤ 2 * ε := by
  have hi := (continuous_cos.abs.intervalIntegrable (μ := volume) 0 period)
  have hj := roundedAbs_integrable hε
  unfold smoothAsymmetricCoeff
  rw [← sub_div, ← integral_absolute_cos, ← intervalIntegral.integral_sub hj hi, abs_div,
    abs_of_pos pi_pos]
  apply (div_le_iff₀ pi_pos).mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := period) (C := ε) (f := fun t ↦ roundedAbs ε (cos t) - |cos t|)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (roundedAbs_le_abs hε.le _))]
      linarith only [abs_le_roundedAbs_add ε (cos t)])
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos period_pos] at h
  exact h.trans_eq (by unfold period; ring)

/-- The smooth forcings converge uniformly with an explicit error. -/
theorem smoothAsymmetricForcing_abs_sub_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |smoothAsymmetricForcing ε t - asymmetricForcing t| ≤ ε := by
  let u := cos t
  let A := smoothAsymmetricCoeff ε
  have hu : |u| ≤ 1 := abs_cos_le_one t
  have hs : u ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hA : |A - 4 / π| ≤ 2 * ε := smoothAsymmetricCoeff_error hε
  have he : smoothAsymmetricForcing ε t - asymmetricForcing t =
      (1 / 4 : ℝ) * ((roundedAbs ε u - |u|) - (A - 4 / π) * u ^ 2) := by
    unfold smoothAsymmetricForcing asymmetricForcing u A
    ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h := abs_sub_le_add_abs (roundedAbs ε u - |u|) ((A - 4 / π) * u ^ 2)
  rw [abs_mul, abs_of_nonneg (sq_nonneg u),
    abs_of_nonpos (sub_nonpos.mpr (roundedAbs_le_abs hε.le _))] at h
  have hprod : |A - 4 / π| * u ^ 2 ≤ 2 * ε := by
    simpa only [mul_one] using mul_le_mul hA hs (sq_nonneg u) (by positivity)
  linarith only [h, hprod, abs_le_roundedAbs_add ε u, hε]

/-- The approximants converge uniformly along positive smoothing parameters. -/
theorem tendstoUniformly_smoothAsymmetricForcing :
    TendstoUniformly smoothAsymmetricForcing asymmetricForcing (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have h := (Iio_mem_nhds hδ : Iio δ ∈ 𝓝 (0 : ℝ))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with ε hε hsmall t
  rw [Real.dist_eq, abs_sub_comm]
  exact (smoothAsymmetricForcing_abs_sub_le hε t).trans_lt hsmall


/-- Smoothing preserves every cosine zero and makes each one simple. -/
theorem smoothAsymmetricForcing_simple_zeros {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (smoothAsymmetricForcing ε t = 0 ↔ cos t = 0) ∧
    (smoothAsymmetricForcing ε t = 0 →
      HasDerivAt (smoothAsymmetricForcing ε) (-sin t) t ∧ -sin t ≠ 0) := by
  have hEq : smoothAsymmetricForcing ε t = 0 ↔ cos t = 0 := by
    constructor
    · intro h
      have hl := smoothAsymmetricForcing_abs_ge hε t
      rw [h, abs_zero] at hl
      exact abs_eq_zero.mp (by linarith only [hl, abs_nonneg (cos t)])
    · intro h
      simp only [smoothAsymmetricForcing, h, roundedAbs_zero hε.le, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, sub_zero, zero_add]
  refine ⟨hEq, fun h ↦ ?_⟩
  have hz := hEq.mp h
  have hC := hasDerivAt_cos t
  have hA := (roundedAbs_differentiable hε (cos t)).comp t hC
  have hD := hC.add ((hA.sub ((hC.pow 2).const_mul (smoothAsymmetricCoeff ε))).const_mul (1 / 4))
  have hS : sin t ≠ 0 := by
    intro hs
    have hi := sin_sq_add_cos_sq t
    rw [hz, hs] at hi
    norm_num at hi
  refine ⟨?_, neg_ne_zero.mpr hS⟩
  convert hD using 1
  · rfl
  · norm_num [hz]

end Josephson

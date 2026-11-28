module

public import Josephson.AsymmetricForcing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The signed mean for asymmetric slopes

The two signs of the cosine have different linear gains. Their regularized
inverse slopes have logarithmic contributions with unequal coefficients.
-/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- A signed regularization of the inverse slope, scaled by the forcing amplitude. -/
noncomputable def signedSlopeKernel (z v : ℝ) : ℝ :=
  v / (1 + z * v ^ 2)

private theorem continuous_signedSlopeKernel {z : ℝ} (hz : 0 < z) :
    Continuous (signedSlopeKernel z) :=
  continuous_id.div (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
    (fun _ ↦ by positivity)

private theorem signedSlopeKernel_neg (z v : ℝ) :
    signedSlopeKernel z (-v) = -signedSlopeKernel z v := by
  simp only [signedSlopeKernel, neg_sq, neg_div]

/-- Exact integral of the signed regularizer on one positive quarter period. -/
theorem integral_signedSlopeKernel_quarter {z l : ℝ} (hz : 0 < z) (hl : 0 < l) :
    (∫ t in (0 : ℝ)..(π / 2), signedSlopeKernel z (l * cos t)) =
      (log (√(1 + 1 / (z * l ^ 2)) + 1) - log (√(1 + 1 / (z * l ^ 2)) - 1)) /
        (2 * z * l * √(1 + 1 / (z * l ^ 2))) := by
  let r := √(1 + 1 / (z * l ^ 2))
  have hq : 0 < z * l ^ 2 := by positivity
  have hr : 1 < r := by
    unfold r
    rw [lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith only [one_div_pos.mpr hq]
  have hr₀ : 0 < r := by linarith
  have hr2 : r ^ 2 = 1 + 1 / (z * l ^ 2) := sq_sqrt (by positivity)
  have hqr : z * l ^ 2 * r ^ 2 = z * l ^ 2 + 1 := by
    rw [hr2]
    field_simp
  let P : ℝ → ℝ := fun t ↦ (log (r + sin t) - log (r - sin t)) / (2 * z * l * r)
  have hd (t : ℝ) : HasDerivAt P (signedSlopeKernel z (l * cos t)) t := by
    have hA : 0 < r + sin t := by linarith only [hr, neg_one_le_sin t]
    have hB : 0 < r - sin t := by linarith only [hr, sin_le_one t]
    have hda := ((hasDerivAt_sin t).const_add r).log hA.ne'
    have hdb := ((hasDerivAt_sin t).const_sub r).log hB.ne'
    convert ((hda.sub hdb).div_const (2 * z * l * r)) using 1
    change signedSlopeKernel z (l * cos t) =
      (cos t / (r + sin t) - (-cos t) / (r - sin t)) / (2 * z * l * r)
    have he : 1 + z * (l * cos t) ^ 2 =
        z * l ^ 2 * (r + sin t) * (r - sin t) := by
      linear_combination -(hqr) + (z * l ^ 2) * sin_sq_add_cos_sq t
    unfold signedSlopeKernel
    rw [he]
    field_simp [hz.ne', hl.ne', hr₀.ne', hA.ne', hB.ne']
    ring
  have hc : Continuous (fun t ↦ signedSlopeKernel z (l * cos t)) :=
    (continuous_signedSlopeKernel hz).comp (continuous_const.mul continuous_cos)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _)]
  simp [P, r, sin_pi_div_two]

private noncomputable def twoSlopeForcing (t : ℝ) : ℝ := cos t + |cos t| / 4

private theorem continuous_twoSlopeForcing : Continuous twoSlopeForcing :=
  continuous_cos.add (continuous_cos.abs.div_const 4)

private theorem twoSlopeForcing_nonneg_cos {t : ℝ} (ht : 0 ≤ cos t) :
    twoSlopeForcing t = (5 / 4) * cos t := by
  rw [twoSlopeForcing, abs_of_nonneg ht]
  ring

private theorem twoSlopeForcing_nonpos_cos {t : ℝ} (ht : cos t ≤ 0) :
    twoSlopeForcing t = (3 / 4) * cos t := by
  rw [twoSlopeForcing, abs_of_nonpos ht]
  ring

private theorem signedSlopeKernel_close (t : ℝ) {z : ℝ} (hz : 0 < z) :
    |signedSlopeKernel z (asymmetricForcing t) -
      signedSlopeKernel z (twoSlopeForcing t)| ≤ 2 / z := by
  let u := cos t
  let v := asymmetricForcing t
  let w := twoSlopeForcing t
  let A := 1 + z * v ^ 2
  let B := 1 + z * w ^ 2
  let D := 1 + (z / 4) * u ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have he : |v - w| = u ^ 2 / π := by
    rw [show v - w = -(u ^ 2 / π) by unfold v w u asymmetricForcing twoSlopeForcing; ring,
      abs_neg, abs_of_nonneg (by positivity)]
  have hv := asymmetricForcing_abs_ge t
  have hw : (3 / 4) * |u| ≤ |w| := by
    rcases le_total 0 u with h | h
    · rw [show w = (5 / 4) * u from twoSlopeForcing_nonneg_cos h,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      linarith only [abs_nonneg u]
    · rw [show w = (3 / 4) * u from twoSlopeForcing_nonpos_cos h,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hden (x : ℝ) (hx : (3 / 4) * |u| ≤ |x|) : D ≤ 1 + z * x ^ 2 := by
    have hh : |u| / 2 ≤ |x| := by linarith only [hx, abs_nonneg u]
    have hs := pow_le_pow_left₀ (show 0 ≤ |u| / 2 by positivity) hh 2
    rw [div_pow, sq_abs, sq_abs] at hs
    have hp := mul_le_mul_of_nonneg_left hs hz.le
    unfold D
    nlinarith only [hp]
  have hDA := hden v hv
  have hDB := hden w hw
  have hsum : 1 + z * |v * w| ≤ (A + B) / 2 := by
    have hh := mul_nonneg hz.le (sq_nonneg (|v| - |w|))
    rw [abs_mul]
    unfold A B
    nlinarith only [hh, sq_abs v, sq_abs w,
      congrArg (z * ·) (sq_abs v), congrArg (z * ·) (sq_abs w)]
  have hratio : (1 + z * |v * w|) / (A * B) ≤ 1 / D := by
    calc
      _ ≤ ((A + B) / 2) / (A * B) := div_le_div_of_nonneg_right hsum (by positivity)
      _ = (1 / A + 1 / B) / 2 := by field_simp [hA.ne', hB.ne']; ring
      _ ≤ _ := by
        linarith only [one_div_le_one_div_of_le hD hDA, one_div_le_one_div_of_le hD hDB]
  have hdiff : signedSlopeKernel z v - signedSlopeKernel z w =
      (v - w) * (1 - z * (v * w)) / (A * B) := by
    change v / A - w / B = _
    field_simp [hA.ne', hB.ne']
    unfold A B
    ring
  change |signedSlopeKernel z v - signedSlopeKernel z w| ≤ _
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hA hB), mul_div_assoc, he]
  have hn : |1 - z * (v * w)| ≤ 1 + z * |v * w| := by
    simpa only [sub_eq_add_neg, abs_neg, abs_one, abs_mul, abs_of_pos hz] using
      (abs_add_le (1 : ℝ) (-(z * (v * w))))
  calc
    _ ≤ (u ^ 2 / π) * ((1 + z * |v * w|) / (A * B)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (by positivity)) (by positivity)
    _ ≤ (u ^ 2 / π) * (1 / D) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ 2 / z := by
      have hpi : (2 : ℝ) ≤ π := by linarith [pi_gt_three]
      rw [mul_one_div, div_le_div_iff₀ hD hz]
      have hp := mul_le_mul_of_nonneg_right hpi (sq_nonneg u)
      have hu : u ^ 2 / π ≤ u ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hpi
      unfold D
      nlinarith only [mul_le_mul_of_nonneg_right hu hz.le]


private theorem invSlope_quarter_remainder {z l : ℝ}
    (hz : 1 ≤ z) (hl₁ : 3 / 4 ≤ l) (hl₂ : l ≤ 5 / 4) :
    |z * (∫ t in (0 : ℝ)..(π / 2), signedSlopeKernel z (l * cos t)) -
      log z / (2 * l)| ≤ 8 := by
  have hz₀ : 0 < z := by linarith
  have hl : 0 < l := by linarith
  have hzl : 0 < z * l ^ 2 := by positivity
  let r := √(1 + 1 / (z * l ^ 2))
  have hr : 1 < r := by
    unfold r
    rw [lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith only [one_div_pos.mpr hzl]
  have hr₀ : 0 < r := by linarith
  have hr2 : r ^ 2 = 1 + 1 / (z * l ^ 2) := sq_sqrt (by positivity)
  have hl2 : 1 / 2 ≤ l ^ 2 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hl₁ 2
    nlinarith only [hp]
  have hfrac : 1 / (z * l ^ 2) ≤ 2 / z := by
    rw [div_le_div_iff₀ hzl hz₀]
    nlinarith only [mul_le_mul_of_nonneg_left hl2 hz₀.le]
  have hbound : r ≤ 2 := by
    by_contra! h
    have h₂ := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 2) (n := 2) (by decide)
    have hsmall : 2 / z ≤ 2 := (div_le_iff₀ hz₀).mpr (by linarith)
    nlinarith only [h₂, hr2, hfrac, hsmall]
  have hrdev : r - 1 ≤ 2 / z := by
    have h : r - 1 ≤ r ^ 2 - 1 := by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hr.le)]
    exact h.trans (by linarith only [hr2, hfrac])
  have hlogl : |log l| ≤ 1 := by
    rw [abs_le]
    constructor
    · have hinv : l⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ hl]
        linarith
      have h := log_le_sub_one_of_pos (inv_pos.mpr hl)
      rw [log_inv] at h
      linarith only [h, hinv]
    · linarith only [log_le_sub_one_of_pos hl, hl₂]
  have hlogr : |log (r + 1)| ≤ 2 := by
    rw [abs_of_nonneg (log_nonneg (by linarith only [hr₀]))]
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < r + 1), hbound]
  have hlogz : 0 ≤ log z := log_nonneg hz
  have hlogz' : log z ≤ z := by linarith only [log_le_sub_one_of_pos hz₀]
  have hlogs : log (r + 1) - log (r - 1) =
      log z + 2 * log l + 2 * log (r + 1) := by
    have he : (r - 1) * (r + 1) = 1 / (z * l ^ 2) := by nlinarith only [hr2]
    have h := congrArg log he
    rw [log_mul (sub_pos.mpr hr).ne' (by positivity), one_div, log_inv,
      log_mul hz₀.ne' (pow_ne_zero _ hl.ne'), log_pow] at h
    push_cast at h
    linarith only [h]
  let N := 2 * log l + 2 * log (r + 1)
  have hN : |N| ≤ 6 := by
    unfold N
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hlogl, hlogr]
  have hlr : 1 ≤ 2 * l * r := by
    have hh := (mul_le_mul_of_nonneg_left hr.le (show 0 ≤ 2 * l by positivity))
    nlinarith only [hh, hl₁]
  have hnum : |N - (r - 1) * log z| ≤ 8 := by
    have h := (abs_add_le N (-((r - 1) * log z)))
    rw [abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr.le) hlogz)] at h
    have hh := mul_le_mul hrdev hlogz' hlogz (show 0 ≤ 2 / z by positivity)
    rw [div_mul_cancel₀ _ hz₀.ne'] at hh
    exact h.trans (by linarith only [hh, hN])
  rw [integral_signedSlopeKernel_quarter hz₀ hl]
  change |z * ((log (r + 1) - log (r - 1)) / (2 * z * l * r)) -
    log z / (2 * l)| ≤ 8
  rw [hlogs, show z * ((log z + 2 * log l + 2 * log (r + 1)) / (2 * z * l * r)) -
      log z / (2 * l) = (N - (r - 1) * log z) / (2 * l * r) by
        unfold N
        field_simp [hz₀.ne', hl.ne', hr₀.ne']
        ring,
    abs_div, abs_of_nonneg (show 0 ≤ 2 * l * r by positivity)]
  exact (div_le_self (abs_nonneg _) hlr).trans hnum

private theorem twoSlope_period_integral {z : ℝ} (hz : 0 < z) :
    (∫ t in (0 : ℝ)..period, signedSlopeKernel z (twoSlopeForcing t)) =
       2 * ((∫ t in (0 : ℝ)..(π / 2), signedSlopeKernel z ((5 / 4) * cos t)) -
        (∫ t in (0 : ℝ)..(π / 2), signedSlopeKernel z ((3 / 4) * cos t))) := by
  let f : ℝ → ℝ := fun t ↦ signedSlopeKernel z (twoSlopeForcing t)
  let p : ℝ → ℝ := fun t ↦ signedSlopeKernel z ((5 / 4) * cos t)
  let q : ℝ → ℝ := fun t ↦ signedSlopeKernel z ((3 / 4) * cos t)
  have hf : Continuous f := (continuous_signedSlopeKernel hz).comp continuous_twoSlopeForcing
  have ht : (fun t ↦ f (period - t)) = f := by
    funext t
    simp only [f, twoSlopeForcing, period, cos_two_pi_sub]
  have hfold := integral_comp_sub_left (a := (0 : ℝ)) (b := π) f period
  rw [ht, sub_zero, show period - π = π by unfold period; ring] at hfold
  have hcos {t : ℝ} (ht : t ∈ [[(0 : ℝ), π / 2]]) : 0 ≤ cos t := by
    rw [uIcc_of_le pi_div_two_pos.le] at ht
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [ht.1, pi_pos]) ht.2
  have hpos : (∫ t in (0 : ℝ)..(π / 2), f t) = ∫ t in (0 : ℝ)..(π / 2), p t := by
    apply integral_congr
    intro t ht
    unfold f p
    rw [twoSlopeForcing_nonneg_cos (hcos ht)]
  have hneg : (∫ t in (π / 2)..π, f t) = -(∫ t in (0 : ℝ)..(π / 2), q t) := by
    have hsh := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at hsh
    rw [← hsh, ← integral_neg]
    apply integral_congr
    intro t ht
    have h : cos (π - t) ≤ 0 := by rw [cos_pi_sub]; exact neg_nonpos.mpr (hcos ht)
    change signedSlopeKernel z (twoSlopeForcing (π - t)) = -signedSlopeKernel z ((3 / 4) * cos t)
    rw [twoSlopeForcing_nonpos_cos h, cos_pi_sub, mul_neg, signedSlopeKernel_neg]
  change (∫ t in (0 : ℝ)..period, f t) =
    2 * ((∫ t in (0 : ℝ)..(π / 2), p t) - (∫ t in (0 : ℝ)..(π / 2), q t))
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π period),
    ← hfold, ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (π / 2))
      (hf.intervalIntegrable (π / 2) π), hpos, hneg]
  ring

/-- The signed regularized mean retains a nonzero logarithmic term for the
admissible forcing with asymmetric slopes. -/
theorem asymmetricForcing_signed_mean (z : ℝ) (hz : 1 ≤ z) :
    |z * (∫ t in (0 : ℝ)..period, signedSlopeKernel z (asymmetricForcing t)) +
      (8 / 15) * log z| ≤ 48 := by
  have hz₀ : 0 < z := by linarith
  let G : ℝ → ℝ := fun t ↦ signedSlopeKernel z (asymmetricForcing t)
  let H : ℝ → ℝ := fun t ↦ signedSlopeKernel z (twoSlopeForcing t)
  have hG : Continuous G := (continuous_signedSlopeKernel hz₀).comp asymmetricForcing_lipschitz.continuous
  have hH : Continuous H := (continuous_signedSlopeKernel hz₀).comp continuous_twoSlopeForcing
  have hDelta : |(∫ t in (0 : ℝ)..period, G t) - (∫ t in (0 : ℝ)..period, H t)| ≤
      (2 / z) * period := by
    rw [← integral_sub (hG.intervalIntegrable _ _) (hH.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period)
      (f := fun t ↦ G t - H t) (C := 2 / z)
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact signedSlopeKernel_close t hz₀)
    simpa only [sub_zero, abs_of_pos period_pos] using h
  have hd' : |z * (∫ t in (0 : ℝ)..period, G t) - z * (∫ t in (0 : ℝ)..period, H t)| ≤
      2 * period := by
    rw [← mul_sub, abs_mul, abs_of_pos hz₀]
    calc
      _ ≤ z * ((2 / z) * period) := mul_le_mul_of_nonneg_left hDelta hz₀.le
      _ = _ := by
        have hz2 : z * (2 / z) = 2 := by field_simp
        rw [← mul_assoc, hz2]
  have hp := invSlope_quarter_remainder (l := 5 / 4) hz (by norm_num) le_rfl
  have hm := invSlope_quarter_remainder (l := 3 / 4) hz le_rfl (by norm_num)
  let P := z * (∫ t in (0 : ℝ)..(π / 2), signedSlopeKernel z ((5 / 4) * cos t)) -
    log z / (2 * (5 / 4))
  let M := z * (∫ t in (0 : ℝ)..(π / 2), signedSlopeKernel z ((3 / 4) * cos t)) -
    log z / (2 * (3 / 4))
  have he : z * (∫ t in (0 : ℝ)..period, H t) + (8 / 15) * log z = 2 * (P - M) := by
    unfold H P M
    rw [twoSlope_period_integral hz₀]
    ring
  have hbound : |z * (∫ t in (0 : ℝ)..period, H t) + (8 / 15) * log z| ≤ 32 := by
    have h := abs_add_le P (-M)
    rw [abs_neg] at h
    have hh : |P - M| ≤ 16 := h.trans (by linarith only [show |P| ≤ 8 from hp, show |M| ≤ 8 from hm])
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hh]
  change |z * (∫ t in (0 : ℝ)..period, G t) + (8 / 15) * log z| ≤ 48
  have htri := abs_add_le
    (z * (∫ t in (0 : ℝ)..period, G t) - z * (∫ t in (0 : ℝ)..period, H t))
    (z * (∫ t in (0 : ℝ)..period, H t) + (8 / 15) * log z)
  have hh : z * (∫ t in (0 : ℝ)..period, G t) - z * (∫ t in (0 : ℝ)..period, H t) +
      (z * (∫ t in (0 : ℝ)..period, H t) + (8 / 15) * log z) =
      z * (∫ t in (0 : ℝ)..period, G t) + (8 / 15) * log z := by ring
  rw [hh] at htri
  exact htri.trans (by linarith only [hd', hbound, period_lt_eight])


/-- Rewriting the signed kernel in the slope coordinates of the weighted estimate. -/
theorem signedSlopeKernel_rescale {z : ℝ} (hz : 0 < z) (v : ℝ) :
    (z * v) / ((z * v) ^ 2 + z) = signedSlopeKernel z v := by
  have h : 0 < 1 + z * v ^ 2 := by positivity
  unfold signedSlopeKernel
  field_simp [hz.ne', h.ne']
  ring

/-- The logarithmic coefficient of the signed mean is strictly negative. -/
theorem asymmetricForcing_signed_mean_limit :
    Tendsto (fun z : ℝ ↦ (∫ t in (0 : ℝ)..period, signedSlopeKernel z (asymmetricForcing t)) *
      (z / log z)) atTop (𝓝 (-(8 / 15 : ℝ))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hU : Tendsto (fun z : ℝ ↦ 48 / log z) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (48 : ℝ)
    simpa only [Function.comp_apply, ← div_eq_mul_inv, mul_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hU
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
  let A := ∫ t in (0 : ℝ)..period, signedSlopeKernel z (asymmetricForcing t)
  change ‖A * (z / log z) - -(8 / 15 : ℝ)‖ ≤ 48 / log z
  have hlog : 0 < log z := log_pos (by linarith)
  rw [show A * (z / log z) - -(8 / 15 : ℝ) =
        (z * A + (8 / 15) * log z) / log z by field_simp [hlog.ne']; ring,
    Real.norm_eq_abs, abs_div, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right (asymmetricForcing_signed_mean z (by linarith)) hlog.le

end Josephson

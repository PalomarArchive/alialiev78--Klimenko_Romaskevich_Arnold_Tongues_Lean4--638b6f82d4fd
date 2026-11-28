module

public import Josephson.Model
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Integral bounds for the cosine kernels

Reflection and translation reduce the two positive kernel integrals to the
first quadrant. The lower bound on cosine there is Jordan's inequality.
-/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval

namespace Josephson

private theorem integral_abs_cos (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..period, F |cos t|) =
      4 * (∫ t in (0 : ℝ)..(π / 2), F |cos t|) := by
  let f : ℝ → ℝ := fun t ↦ F |cos t|
  have hc : Continuous f := hF.comp continuous_cos.abs
  have hhalf : (∫ t in (π / 2)..π, f t) = ∫ t in (0 : ℝ)..(π / 2), f t := by
    have heq : (fun t ↦ f (π - t)) = f := by
      funext t
      simp [f, cos_sub]
    have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f π
    rw [heq, sub_zero, show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  have hfull : (∫ t in π..period, f t) = ∫ t in (0 : ℝ)..π, f t := by
    have heq : (fun t ↦ f (t + π)) = f := by
      funext t
      simp [f]
    have h := integral_comp_add_right (a := (0 : ℝ)) (b := π) f π
    rw [heq, zero_add, show π + π = period by unfold period; ring] at h
    exact h.symm
  change (∫ t in (0 : ℝ)..period, f t) = _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π period), hfull,
    ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π / 2))
      (hc.intervalIntegrable (π / 2) π), hhalf]
  ring

private theorem cos_lower_quarter {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    (π / 2 - t) / 2 ≤ |cos t| := by
  have h := mul_le_sin (x := π / 2 - t) (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  rw [sin_pi_div_two_sub] at h
  have hπ : (1 / 2 : ℝ) ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  exact (by
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right hπ (sub_nonneg.mpr ht.2) :
        (π / 2 - t) / 2 ≤ 2 / π * (π / 2 - t)).trans (h.trans (le_abs_self _))

/-- The smooth kernel controlling the loss from regularizing the phase derivative. -/
noncomputable def peakKernel (z t : ℝ) : ℝ := 1 / (1 + z * (cos t) ^ 2)

/-- The kernel controlling the term in which a derivative hits the amplitude. -/
noncomputable def logKernel (z t : ℝ) : ℝ := 1 / (√z + z * |cos t|)

theorem peakKernel_nonneg {z : ℝ} (hz : 0 ≤ z) (t : ℝ) : 0 ≤ peakKernel z t := by
  unfold peakKernel
  positivity

theorem logKernel_nonneg {z : ℝ} (hz : 0 ≤ z) (t : ℝ) : 0 ≤ logKernel z t := by
  unfold logKernel
  positivity

theorem continuous_peakKernel {z : ℝ} (hz : 0 ≤ z) : Continuous (peakKernel z) :=
  continuous_const.div (continuous_const.add (continuous_const.mul (continuous_cos.pow 2)))
    (fun x ↦ by positivity)

theorem continuous_logKernel {z : ℝ} (hz : 0 < z) : Continuous (logKernel z) :=
  continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos.abs))
    (fun x ↦ by positivity)

theorem log_le_two_sqrt {z : ℝ} (hz : 0 < z) : log z ≤ 2 * √z := by
  have ht := log_le_sub_one_of_pos (sqrt_pos.2 hz)
  rw [log_sqrt hz.le] at ht
  linarith

theorem sqrt_ge_two {z : ℝ} (hz : 4 ≤ z) : 2 ≤ √z := by
  have hs := sq_sqrt (show 0 ≤ z by linarith)
  by_contra! h
  nlinarith [sqrt_nonneg z]

theorem integral_peakKernel {z : ℝ} (hz : 0 < z) {T : ℝ} (hT : T ∈ Icc 0 period) :
    (∫ t in (0 : ℝ)..T, peakKernel z t) ≤ 16 / √z := by
  let s := √z
  have hs : 0 < s := sqrt_pos.2 hz
  have hsz : s ^ 2 = z := sq_sqrt hz.le
  let G : ℝ → ℝ := fun u ↦ 1 / (1 + z * u ^ 2)
  have hG : Continuous G :=
    continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
      (fun x ↦ by positivity)
  have hfold : (∫ t in (0 : ℝ)..period, peakKernel z t) =
        4 * (∫ t in (0 : ℝ)..(π / 2), peakKernel z t) := by
    simpa [G, peakKernel, sq_abs] using integral_abs_cos G hG
  have hcont := continuous_peakKernel hz.le
  have hcut : (∫ t in (0 : ℝ)..T, peakKernel z t) ≤ ∫ t in (0 : ℝ)..period, peakKernel z t := by
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 T)
      (hcont.intervalIntegrable T period)]
    exact le_add_of_nonneg_right (integral_nonneg hT.2 fun t _ ↦ peakKernel_nonneg hz.le t)
  let K : ℝ → ℝ := fun t ↦ 1 / (1 + (s / 2 * t) ^ 2)
  have hK : Continuous K :=
    continuous_const.div
      (continuous_const.add ((continuous_const.mul continuous_id).pow 2)) (by intros; positivity)
  have hq : (∫ t in (0 : ℝ)..(π / 2), peakKernel z t) ≤
      ∫ t in (0 : ℝ)..(π / 2), K (π / 2 - t) := by
    apply integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
      ((hK.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    intro t ht
    unfold peakKernel K
    apply one_div_le_one_div_of_le (by positivity)
    have hnon : 0 ≤ (π / 2 - t) / 2 := by linarith [ht.2]
    have hh := mul_le_mul_of_nonneg_left (cos_lower_quarter ht) hs.le
    have := pow_le_pow_left₀ (mul_nonneg hs.le hnon) hh 2
    simp only [mul_pow, hsz, sq_abs] at this
    change 1 + (s / 2 * (π / 2 - t)) ^ 2 ≤ 1 + z * cos t ^ 2
    nlinarith only [this, hsz]
  rw [integral_comp_sub_left K (π / 2), sub_self, sub_zero] at hq
  have hh : (∫ t in (0 : ℝ)..(π / 2), K t) =
      (s / 2)⁻¹ * (arctan ((s / 2) * (π / 2))) := by
    have h := integral_comp_mul_left (a := (0 : ℝ)) (b := π / 2)
      (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (show s / 2 ≠ 0 by positivity)
    rw [mul_zero, integral_inv_one_add_sq] at h
    simpa only [K, one_div, smul_eq_mul, arctan_zero, sub_zero] using h
  rw [hh] at hq
  have hb : (s / 2)⁻¹ * arctan (s / 2 * (π / 2)) ≤ 4 / s := by
    have h := mul_le_mul_of_nonneg_left
      ((arctan_lt_pi_div_two (s / 2 * (π / 2))).le.trans (show π / 2 ≤ 2 by linarith [pi_lt_four]))
      (show 0 ≤ (s / 2)⁻¹ by positivity)
    convert h using 1
    field_simp
    norm_num
  rw [hfold] at hcut
  calc
    _ ≤ 4 * (∫ t in (0 : ℝ)..(π / 2), peakKernel z t) := hcut
    _ ≤ 4 * (4 / s) := by gcongr; exact hq.trans hb
    _ = 16 / √z := by dsimp [s]; ring

theorem integral_logKernel {z : ℝ} (hz : 4 ≤ z) {T : ℝ} (hT : T ∈ Icc 0 period) :
    (∫ t in (0 : ℝ)..T, logKernel z t) ≤ (8 / z) * log z := by
  let s := √z
  have hz₀ : 0 < z := by linarith
  have hs₀ : 0 < s := sqrt_pos.2 hz₀
  have hs : 2 ≤ s := sqrt_ge_two hz
  have hsz : s ^ 2 = z := sq_sqrt hz₀.le
  let G : ℝ → ℝ := fun u ↦ 1 / (s + z * |u|)
  have hG : Continuous G :=
    continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
      (fun x ↦ by positivity)
  have hfold : (∫ t in (0 : ℝ)..period, logKernel z t) =
        4 * (∫ t in (0 : ℝ)..(π / 2), logKernel z t) := by
    simpa [G, s, logKernel] using integral_abs_cos G hG
  have hcont := continuous_logKernel hz₀
  have hcut : (∫ t in (0 : ℝ)..T, logKernel z t) ≤ ∫ t in (0 : ℝ)..period, logKernel z t := by
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 T)
      (hcont.intervalIntegrable T period)]
    exact le_add_of_nonneg_right (integral_nonneg hT.2 fun t _ ↦ logKernel_nonneg hz₀.le t)
  let L : ℝ → ℝ := fun t ↦ 1 / (s + (z / 2) * t)
  have hL : ContinuousOn L (Icc 0 (π / 2)) := by
    apply continuousOn_const.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    intro t ht
    change s + (z / 2) * t ≠ 0
    exact (add_pos_of_pos_of_nonneg hs₀ (mul_nonneg (by positivity) ht.1)).ne'
  have hq : (∫ t in (0 : ℝ)..(π / 2), logKernel z t) ≤
      ∫ t in (0 : ℝ)..(π / 2), L (π / 2 - t) := by
    have hmap : MapsTo (fun t ↦ π / 2 - t) (Icc 0 (π / 2)) (Icc 0 (π / 2)) := by
      intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hc := hL.comp (continuous_const.sub continuous_id).continuousOn hmap
    apply integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
      (hc.intervalIntegrable_of_Icc (by positivity))
    intro t ht
    have ht' := (hmap ht).1
    unfold logKernel L
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul_of_nonneg_left (cos_lower_quarter ht) hz₀.le
    dsimp [s]
    linarith only [this]
  rw [integral_comp_sub_left L (π / 2), sub_self, sub_zero] at hq
  have heval : (∫ t in (0 : ℝ)..(π / 2), L t) =
      (2 / z) * (log (s + (z / 2) * (π / 2)) - log s) := by
    have h := integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (2 / z) * log (s + (z / 2) * t))
      (a := 0) (b := π / 2) (f' := L) (fun t ht ↦ ?_) (hL.intervalIntegrable_of_Icc (by positivity))
    · simpa only [mul_zero, add_zero, ← mul_sub] using h
    · rw [uIcc_of_le (show (0 : ℝ) ≤ π / 2 by positivity)] at ht
      have ht₀ := ht.1
      have hlin := ((hasDerivAt_id t).const_mul (z / 2)).const_add s
      have hd := (hlin.log (by positivity)).const_mul (2 / z)
      convert hd using 1
      · rfl
      · simp only [L, id_eq, mul_one]
        field_simp
  have hb : log (s + (z / 2) * (π / 2)) - log s ≤ log z := by
    rw [← log_div (by positivity) hs₀.ne']
    apply log_le_log (by positivity)
    apply (div_le_iff₀ hs₀).2
    have hp := mul_le_mul_of_nonneg_left (show π / 2 ≤ 2 by linarith [pi_lt_four])
      (show 0 ≤ z / 2 by positivity)
    nlinarith only [hp, hs, hz, mul_nonneg (show 0 ≤ s - 2 by linarith)
      (show 0 ≤ z - 1 by linarith)]
  rw [hfold] at hcut
  calc
    _ ≤ 4 * (∫ t in (0 : ℝ)..(π / 2), logKernel z t) := hcut
    _ ≤ 4 * ((2 / z) * log z) := by
      gcongr
      exact hq.trans (heval ▸ mul_le_mul_of_nonneg_left hb (by positivity))
    _ = (8 / z) * log z := by ring

end Josephson

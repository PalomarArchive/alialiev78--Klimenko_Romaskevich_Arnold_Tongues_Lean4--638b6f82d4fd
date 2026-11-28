module

public import Josephson.SlowForcingModulatedLimit
import Josephson.SlowForcingGlobalAsymptotic
import Josephson.BesselBlowupLimit
import Josephson.SlowForcingBlowup
import Josephson.TransverseForcing
import Josephson.VariablePhaseBesselGlue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The sine moment governing the derivative of the slow forcing Bessel profile. -/

@[expose] public section

open Filter Function MeasureTheory Real Set intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

private noncomputable def weightedSlowBesselAmplitude (k : ℤ) (t : ℝ) : ℂ :=
  (responsePrimitive slowOscillatingForcing t : ℂ) * stationaryBesselAmplitude k t

private theorem weightedSlowBesselAmplitude_lipschitz (k : ℤ) :
    ∃ K : ℝ≥0, LipschitzWith K (weightedSlowBesselAmplitude k) := by
  let G := responsePrimitive slowOscillatingForcing
  let A := stationaryBesselAmplitude k
  let K : ℝ≥0 := ⟨2 + period * 2 * ‖(k : ℝ)‖, by have := period_pos; positivity⟩
  have hbound (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
    (slowOscillatingForcing_bound t).trans (by norm_num)
  have hG := responsePrimitive_lipschitz slowOscillatingForcing_lipschitz.continuous
    (by norm_num : (0 : ℝ) ≤ 2) hbound
  have hGb (t : ℝ) : ‖(G t : ℂ)‖ ≤ period * 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_responsePrimitive_le slowOscillatingForcing_lipschitz.continuous
      slowOscillatingForcing_periodic slowOscillatingForcing_mean_zero hbound t
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hGd : ‖(G x : ℂ) - (G y : ℂ)‖ ≤ 2 * dist x y := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    exact hG.dist_le_mul x y
  have hAd : ‖A x - A y‖ ≤ ‖(k : ℝ)‖ * dist x y := by
    rw [← dist_eq_norm]
    exact (stationaryBesselAmplitude_lipschitz k).dist_le_mul x y
  have hAx : ‖A x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change dist ((G x : ℂ) * A x) ((G y : ℂ) * A y) ≤ (K : ℝ) * dist x y
  rw [dist_eq_norm, show (G x : ℂ) * A x - (G y : ℂ) * A y =
    ((G x : ℂ) - (G y : ℂ)) * A x + (G y : ℂ) * (A x - A y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hAx, mul_one]
  calc
    _ ≤ 2 * dist x y + period * 2 * (‖(k : ℝ)‖ * dist x y) :=
      add_le_add hGd (mul_le_mul (hGb y) hAd (norm_nonneg _) (by have := period_pos; positivity))
    _ = _ := by
      change _ = (2 + period * 2 * ‖(k : ℝ)‖) * dist x y
      ring

private theorem slow_weighted_sine_half (k : ℤ) (z : ℝ) :
    (∫ t in (0 : ℝ)..period, responsePrimitive slowOscillatingForcing t *
      sin (z * responsePrimitive slowOscillatingForcing t + (k : ℝ) * t)) / period =
    (∫ t in (0 : ℝ)..π, responsePrimitive slowOscillatingForcing t *
      sin (z * responsePrimitive slowOscillatingForcing t + (k : ℝ) * t)) / π := by
  let G := responsePrimitive slowOscillatingForcing
  let f (t : ℝ) := G t * sin (z * G t + (k : ℝ) * t)
  have hGc : Continuous G := continuous_iff_continuousAt.mpr
    (fun t ↦ (responsePrimitive_deriv slowOscillatingForcing_lipschitz.continuous t).continuousAt)
  have hf : Continuous f := by unfold f; fun_prop
  have hreflect (t : ℝ) : f (period - t) = f t := by
    have h := responsePrimitive_periodic slowOscillatingForcing_lipschitz.continuous
      slowOscillatingForcing_periodic slowOscillatingForcing_mean_zero (-t)
    rw [show -t + period = period - t by ring,
      responsePrimitive_odd_of_even slowOscillatingForcing_even] at h
    change G (period - t) = -G t at h
    unfold f
    rw [h, show z * -G t + (k : ℝ) * (period - t) =
      -(z * G t + (k : ℝ) * t) + (k : ℝ) * (2 * π) by unfold period; ring,
      sin_add_int_mul_two_pi, sin_neg, neg_mul_neg]
  have h := integral_comp_sub_left (a := (0 : ℝ)) (b := π) f period
  simp only [hreflect, sub_zero, show period - π = π by unfold period; ring] at h
  change (∫ t in (0 : ℝ)..period, f t) / period = (∫ t in (0 : ℝ)..π, f t) / π
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π period), ← h]
  unfold period
  ring

private theorem scaledPhaseIntegral_weightedSlowBesselAmplitude_im (k : ℤ) (z : ℝ) :
    (scaledPhaseIntegral (responsePrimitive slowOscillatingForcing)
      (weightedSlowBesselAmplitude k) 0 π z).im =
    √z * (∫ t in (0 : ℝ)..π, responsePrimitive slowOscillatingForcing t *
      sin (z * responsePrimitive slowOscillatingForcing t + (k : ℝ) * t)) := by
  let G := responsePrimitive slowOscillatingForcing
  let f (t : ℝ) := (G t : ℂ) * Complex.exp (Complex.I * ((z * G t + (k : ℝ) * t : ℝ) : ℂ))
  have hGc : Continuous G := continuous_iff_continuousAt.mpr
    (fun t ↦ (responsePrimitive_deriv slowOscillatingForcing_lipschitz.continuous t).continuousAt)
  have hf : Continuous f := by unfold f; fun_prop
  have hpred (t : ℝ) : weightedSlowBesselAmplitude k t *
      Complex.exp (Complex.I * ((z * G t : ℝ) : ℂ)) = f t := by
    unfold weightedSlowBesselAmplitude stationaryBesselAmplitude f
    rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_add, mul_add, add_comm]
  change ((√z : ℂ) * ∫ t in (0 : ℝ)..π, weightedSlowBesselAmplitude k t *
    Complex.exp (Complex.I * ((z * G t : ℝ) : ℂ))).im = _
  simp_rw [hpred]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  congr 1
  change Complex.imCLM (∫ t in (0 : ℝ)..π, f t) = _
  rw [← Complex.imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable 0 π)]
  apply integral_congr
  intro t _
  simp only [f, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

private noncomputable def centeredHalf (g : ℝ → ℝ) (A : ℝ → ℂ) (s z : ℝ) : ℂ :=
  (√z : ℂ) * ∫ u in (0 : ℝ)..π / 2, A (π / 2 + s * u) *
    Complex.exp (Complex.I *
      ((z * (responsePrimitive g (π / 2 + s * u) - responsePrimitive g (π / 2)) : ℝ) : ℂ))

private theorem scaledPhaseIntegral_eq_centered_halves {g : ℝ → ℝ} {A : ℝ → ℂ}
    (hg : Continuous g) (hA : Continuous A) (z : ℝ) :
    scaledPhaseIntegral (responsePrimitive g) A 0 π z =
      Complex.exp (Complex.I * ((z * responsePrimitive g (π / 2) : ℝ) : ℂ)) *
        (centeredHalf g A (-1) z + centeredHalf g A 1 z) := by
  let G := responsePrimitive g
  let E := Complex.exp (Complex.I * ((z * G (π / 2) : ℝ) : ℂ))
  let f (t : ℝ) := A t * Complex.exp (Complex.I * ((z * (G t - G (π / 2)) : ℝ) : ℂ))
  have hG : Continuous G := continuous_iff_continuousAt.mpr
    fun t ↦ (responsePrimitive_deriv hg t).continuousAt
  have hf : Continuous f := by unfold f; fun_prop
  have hl : (∫ u in (0 : ℝ)..π / 2, f (π / 2 - u)) = ∫ t in (0 : ℝ)..π / 2, f t := by
    simpa only [sub_self, sub_zero] using
      integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
  have hr : (∫ u in (0 : ℝ)..π / 2, f (π / 2 + u)) = ∫ t in (π / 2 : ℝ)..π, f t := by
    simpa only [add_zero, add_halves] using
      integral_comp_add_left (a := (0 : ℝ)) (b := π / 2) f (π / 2)
  have hphase (t : ℝ) : E * f t =
      A t * Complex.exp (Complex.I * ((z * G t : ℝ) : ℂ)) := by
    have he : E * Complex.exp (Complex.I * ((z * (G t - G (π / 2)) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((z * G t : ℝ) : ℂ)) := by
      unfold E
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold f
    rw [← mul_left_comm, he]
  symm
  simp only [centeredHalf, neg_one_mul, one_mul, ← sub_eq_add_neg, ← mul_add]
  change E * ((√z : ℂ) * ((∫ u in (0 : ℝ)..π / 2, f (π / 2 - u)) +
    (∫ u in (0 : ℝ)..π / 2, f (π / 2 + u)))) = _
  rw [hl, hr, integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), mul_left_comm E, ← intervalIntegral.integral_const_mul]
  simp only [hphase, scaledPhaseIntegral, G]

private theorem mul_neg_I_re (w : ℂ) : (w * -Complex.I).re = w.im := by
  simp [Complex.mul_re]

private theorem weighted_stationary_coefficient_im (k : ℤ) (w : ℂ) {d : ℝ} (hd : 0 < d) :
    (w * (stationarySideCoefficient (weightedSlowBesselAmplitude k) (π / 2) (-d) +
      stationarySideCoefficient (weightedSlowBesselAmplitude k) (π / 2) (-d))).im / π =
    responsePrimitive slowOscillatingForcing (π / 2) *
      (√(2 / (π * d)) *
        (w * Complex.exp (Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ))).im) := by
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  let C := stationarySideCoefficient (stationaryBesselAmplitude k) (π / 2) (-d)
  let Cw := stationarySideCoefficient (weightedSlowBesselAmplitude k) (π / 2) (-d)
  have hC : Cw = (p : ℂ) * C := by
    simp only [Cw, C, stationarySideCoefficient, weightedSlowBesselAmplitude, p]
    ring
  change (w * (Cw + Cw)).im / π = _
  calc
    _ = p * ((w * (C + C)).im / π) := by
      rw [hC, ← mul_add, mul_left_comm w, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
    _ = p * (((w * -Complex.I) * (C + C)).re / π) := by
      rw [mul_right_comm w (-Complex.I), mul_neg_I_re]
    _ = _ := by
      rw [show (((w * -Complex.I) * (C + C)).re / π) = _ from
        variable_phase_stationary_coefficient_complex k (w * -Complex.I) hd,
        mul_right_comm w (-Complex.I), mul_neg_I_re]

private noncomputable def scaledSlowSineMoment (k : ℤ) (z : ℝ) : ℝ :=
  √z * ((∫ t in (0 : ℝ)..period, responsePrimitive slowOscillatingForcing t *
    sin (z * responsePrimitive slowOscillatingForcing t + (k : ℝ) * t)) / period)

private theorem tendsto_scaledSlowSineMoment_of_modulation (k : ℤ) {z : ℕ → ℝ}
    {s : ℝ} {w : ℂ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hs : Tendsto (fun n ↦ slowOscillatingModulation (z n)) atTop (𝓝 s))
    (hw : Tendsto (fun n ↦ Complex.exp (Complex.I *
      ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop (𝓝 w)) :
    Tendsto (fun n ↦ scaledSlowSineMoment k (z n)) atTop
      (𝓝 (responsePrimitive slowOscillatingForcing (π / 2) *
        (√(2 / (π * (1 + s / 4))) *
          (w * Complex.exp (Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ))).im))) := by
  let g := slowOscillatingForcing
  let A := weightedSlowBesselAmplitude k
  have hg := slowOscillatingForcing_lipschitz
  obtain ⟨K, hA⟩ := weightedSlowBesselAmplitude_lipschitz k
  have hscale : Tendsto (fun n ↦ (√(z n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hzTop)
  have hlower (u : ℝ) (hu : |u| ≤ π / 2) : (1 / 4 : ℝ) * |u| ≤ |g (π / 2 + u)| := by
    rcases le_total 0 u with hu₀ | hu₀
    · rw [abs_of_nonneg hu₀] at hu ⊢
      exact (slowOscillatingForcing_center_size hu₀ hu).2
    · rw [abs_of_nonpos hu₀] at hu ⊢
      simpa only [sub_neg_eq_add] using
        (slowOscillatingForcing_center_size (neg_nonneg.mpr hu₀) hu).1
  have hs₀ : -1 ≤ s := ge_of_tendsto' hs fun _ ↦ neg_one_le_sin _
  have hd : 0 < 1 + s / 4 := by linarith
  have hblowup (y : ℝ) : Tendsto (fun n ↦ √(z n) * g (π / 2 + y / √(z n))) atTop
      (𝓝 (-(1 + s / 4) * y)) := by
    have hpos (n : ℕ) : 0 < (√(z n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (hz n))
    refine (slowForcing_tendsto_scaled hpos hscale hs y).congr' (Eventually.of_forall fun n ↦ ?_)
    rw [show (√(z n))⁻¹ * y = y / √(z n) by ring, div_inv_eq_mul, mul_comm]
  have hside (r : ℝ) (hr : |r| = 1) :
      Tendsto (fun n ↦ centeredHalf g A r (z n)) atTop
        (𝓝 (stationarySideCoefficient A (π / 2) (-(1 + s / 4)))) :=
    tendsto_centered_half_of_linear_blowup hg hA slowOscillatingForcing_zero
      (by norm_num) hlower hd hz hzTop hblowup hr
  have him := Complex.continuous_im.continuousAt.tendsto.comp
    (hw.mul ((hside (-1) (by norm_num)).add (hside 1 (by norm_num))))
  have hscaled := him.div_const π
  rw [weighted_stationary_coefficient_im k w hd] at hscaled
  refine hscaled.congr fun n ↦ ?_
  change (Complex.exp (Complex.I * ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ)) *
    (centeredHalf g A (-1) (z n) + centeredHalf g A 1 (z n))).im / π = _
  rw [← scaledPhaseIntegral_eq_centered_halves (g := g) (A := A) hg.continuous hA.continuous]
  change (scaledPhaseIntegral (responsePrimitive slowOscillatingForcing)
    (weightedSlowBesselAmplitude k) 0 π (z n)).im / π = _
  rw [scaledPhaseIntegral_weightedSlowBesselAmplitude_im, scaledSlowSineMoment, slow_weighted_sine_half]
  ring

private theorem phase_shift_re_eq_im (w : ℂ) (q : ℝ) :
    (w * Complex.exp (Complex.I * ((q - π / 2 : ℝ) : ℂ))).re =
      (w * Complex.exp (Complex.I * (q : ℂ))).im := by
  have hs : Complex.exp (Complex.I * ((-(π / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm Complex.I, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    simpa only [neg_div] using Complex.exp_neg_pi_div_two_mul_I
  rw [sub_eq_add_neg, Complex.ofReal_add, mul_add, Complex.exp_add, hs, ← mul_assoc, mul_neg_I_re]

/-- The scaled sine moment obtained by differentiating the Bessel integral has
the modulated sine profile, with the central value of the forcing primitive as weight. -/
theorem slowOscillatingForcing_weighted_sine_asymptotic (k : ℤ) :
    Tendsto (fun z : ℝ ↦ √z * ((∫ t in (0 : ℝ)..period, responsePrimitive slowOscillatingForcing t *
      sin (z * responsePrimitive slowOscillatingForcing t + (k : ℝ) * t)) / period) -
      responsePrimitive slowOscillatingForcing (π / 2) * slowOscillatingEnvelope z *
        sin (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4))
      atTop (𝓝 0) := by
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  let δ := (k : ℝ) * (π / 2) - π / 4
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  have h := tendsto_modulated_cosine_asymptotic (F := fun z ↦ scaledSlowSineMoment k z / p)
    (v := slowOscillatingModulation) p (δ - π / 2)
    (fun z _ ↦ sin_mem_Icc _) (by
      intro z s w hz hzTop hs hw
      have hseq := (tendsto_scaledSlowSineMoment_of_modulation k hz hzTop hs hw).div_const p
      simp only [phase_shift_re_eq_im]
      have hcancel (r : ℝ) : p * r / p = r := mul_div_cancel_left₀ _ hp.ne'
      simpa only [p, δ, hcancel] using hseq)
  have h' := h.const_mul p
  rw [mul_zero] at h'
  refine h'.congr fun z ↦ ?_
  change p * (scaledSlowSineMoment k z / p -
      √(2 / (π * (1 + slowOscillatingModulation z / 4))) * cos (z * p + (δ - π / 2))) =
    scaledSlowSineMoment k z - p * slowOscillatingEnvelope z *
      sin (z * p + (k : ℝ) * (π / 2) - π / 4)
  rw [show z * p + (δ - π / 2) = (z * p + (k : ℝ) * (π / 2) - π / 4) - π / 2 by
      dsimp only [δ]; ring,
    cos_sub_pi_div_two, slowOscillatingEnvelope, Nat.cast_ofNat, Nat.cast_ofNat, mul_sub,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne', mul_assoc]

end Josephson

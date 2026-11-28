module

public import Josephson.SlowOscillatingForcing
public import Josephson.CorrectedBesselEstimate
import Josephson.BesselBlowupLimit
import Josephson.SlowForcingBlowup
import Josephson.VariablePhaseBesselGlue
import Mathlib.Tactic

/-! Subsequence asymptotics of the slow forcing at arbitrary phase and order. -/

@[expose] public section

open Filter Real Set
open scoped Interval NNReal Topology

namespace Josephson

/-- Slow modulation of the local slope on the frequency scale \(z\). -/
noncomputable def slowOscillatingModulation (z : ℝ) : ℝ :=
  sin (log (1 + |log ((√z)⁻¹)|))

/-- The positive envelope of the leading Bessel profile. -/
noncomputable def slowOscillatingEnvelope (z : ℝ) : ℝ :=
  √(((2 : ℕ) : ℝ) / (π * (1 + slowOscillatingModulation z / ((4 : ℕ) : ℝ))))

/-- A uniform positive lower bound for the slowly varying envelope. -/
theorem slowOscillatingEnvelope_lower (z : ℝ) :
    √(1 / π) ≤ slowOscillatingEnvelope z := by
  change √(1 / π) ≤ √(2 / (π * (1 + slowOscillatingModulation z / 4)))
  have hl : -1 ≤ slowOscillatingModulation z := neg_one_le_sin _
  have hu : slowOscillatingModulation z ≤ 1 := sin_le_one _
  have hpos : 0 < 1 + slowOscillatingModulation z / 4 := by linarith
  apply sqrt_le_sqrt
  apply (div_le_div_iff₀ pi_pos (mul_pos pi_pos hpos)).2
  have := mul_le_mul_of_nonneg_left (show 1 + slowOscillatingModulation z / 4 ≤ 2 by
    linarith) pi_pos.le
  linarith

/-- A linear rescaled limit of an even forcing determines the Bessel
limit at every integer order when the central phase converges. -/
theorem tendsto_bessel_of_linear_blowup_with_phase {g : ℝ → ℝ} {L : ℝ≥0} {m₀ d : ℝ}
    (hg : LipschitzWith L g) (hper : Function.Periodic g period)
    (hzero : (∫ t in (0 : ℝ)..period, g t) = 0) (heven : ∀ t, g (-t) = g t)
    (hg₀ : g (π / 2) = 0) (hm₀ : 0 < m₀)
    (hlower : ∀ u : ℝ, |u| ≤ π / 2 → m₀ * |u| ≤ |g (π / 2 + u)|)
    (hd : 0 < d) (k : ℤ) {z : ℕ → ℝ} {w : ℂ} (hz : ∀ n, 0 < z n)
    (hzTop : Tendsto z atTop atTop)
    (hphase : Tendsto (fun n ↦ Complex.exp (Complex.I *
      ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ))) atTop (𝓝 w))
    (hblowup : ∀ y : ℝ, Tendsto (fun n ↦ √(z n) * g (π / 2 + y / √(z n)))
      atTop (𝓝 (-d * y))) :
    Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop
      (𝓝 (√(2 / (π * d)) *
        (w * Complex.exp (Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ))).re)) := by
  let A := stationaryBesselAmplitude k
  have hside (s : ℝ) (hs : |s| = 1) :
      Tendsto (fun n ↦ centeredBesselHalfAmplitude g k s (z n)) atTop
        (𝓝 (stationarySideCoefficient A (π / 2) (-d))) :=
    tendsto_centered_half_of_linear_blowup hg (stationaryBesselAmplitude_lipschitz k)
      hg₀ hm₀ hlower hd hz hzTop hblowup hs
  have hsum := hphase.mul ((hside (-1) (by norm_num)).add (hside 1 (by norm_num)))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum
  have hscaled := hre.div_const π
  rw [show _ = _ from variable_phase_stationary_coefficient_complex k w hd] at hscaled
  refine hscaled.congr' (Eventually.of_forall fun n ↦ ?_)
  simpa only [Function.comp_apply] using
    (sqrt_mul_forcedBesselJ_eq_variable_phase_halves hg.continuous hper hzero heven k (z n)).symm

/-- The limiting modulation and complex phase determine the amplitude on
any subsequence of the slow oscillating forcing. -/
theorem slowOscillatingForcing_bessel_limit_of_modulation_and_phase (k : ℤ) {z : ℕ → ℝ}
    {s : ℝ} {w : ℂ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hs : Tendsto (fun n ↦ slowOscillatingModulation (z n)) atTop (𝓝 s))
    (hw : Tendsto (fun n ↦ Complex.exp (Complex.I *
      ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop (𝓝 w)) :
    Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing k (-(z n))) atTop
      (𝓝 (√(2 / (π * (1 + s / 4))) *
        (w * Complex.exp (Complex.I * (((k : ℝ) * (π / 2) - π / 4 : ℝ) : ℂ))).re)) := by
  have hscale : Tendsto (fun n ↦ (√(z n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hzTop)
  have hlower (u : ℝ) (hu : |u| ≤ π / 2) :
      (1 / 4 : ℝ) * |u| ≤ |slowOscillatingForcing (π / 2 + u)| := by
    rcases le_total 0 u with hu₀ | hu₀
    · rw [abs_of_nonneg hu₀] at hu ⊢
      exact (slowOscillatingForcing_center_size hu₀ hu).2
    · rw [abs_of_nonpos hu₀] at hu ⊢
      simpa only [sub_neg_eq_add] using
        (slowOscillatingForcing_center_size (neg_nonneg.mpr hu₀) hu).1
  have hs₀ : -1 ≤ s := ge_of_tendsto' hs fun _ ↦ neg_one_le_sin _
  have hd : 0 < 1 + s / 4 := by linarith
  have hblowup (y : ℝ) :
      Tendsto (fun n ↦ √(z n) * slowOscillatingForcing (π / 2 + y / √(z n)))
        atTop (𝓝 (-(1 + s / 4) * y)) := by
    have hpos (n : ℕ) : 0 < (√(z n))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (hz n))
    refine (slowForcing_tendsto_scaled hpos hscale hs y).congr' (Eventually.of_forall fun n ↦ ?_)
    rw [show (√(z n))⁻¹ * y = y / √(z n) by ring, div_inv_eq_mul, mul_comm]
  exact tendsto_bessel_of_linear_blowup_with_phase slowOscillatingForcing_lipschitz
    slowOscillatingForcing_periodic slowOscillatingForcing_mean_zero slowOscillatingForcing_even
    slowOscillatingForcing_zero (by norm_num) hlower hd k hz hzTop hw hblowup

/-- Real-angle form of the subsequential coefficient. -/
theorem slowOscillatingForcing_bessel_limit_of_modulation_and_angle (k : ℤ) {z : ℕ → ℝ}
    {s θ : ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hs : Tendsto (fun n ↦ slowOscillatingModulation (z n)) atTop (𝓝 s))
    (hw : Tendsto (fun n ↦ Complex.exp (Complex.I *
      ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (Complex.I * (θ : ℂ))))) :
    Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing k (-(z n))) atTop
      (𝓝 (√(2 / (π * (1 + s / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))) := by
  have h := slowOscillatingForcing_bessel_limit_of_modulation_and_phase k hz hzTop hs hw
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re] at h
  simpa only [← add_sub_assoc] using h

end Josephson

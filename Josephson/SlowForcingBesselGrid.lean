module

public import Josephson.PhaseGridZeros
public import Josephson.SlowForcingBesselRoots
import Josephson.ForcedBesselParameterDerivative
import Josephson.SlowForcingGlobalAsymptotic
import Mathlib.Tactic

/-! Uniqueness of the late Bessel zero in each full phase cell. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

/-- The modulated Bessel integral has exactly one zero in each sufficiently
late closed phase cell, whose endpoints are successive cosine extrema. -/
theorem slowOscillatingForcing_bessel_existsUnique_zero_in_phase_cell (k : ℤ) :
    let p := responsePrimitive slowOscillatingForcing (π / 2)
    let q := (k : ℝ) * (π / 2) - π / 4
    ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
      z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
        forcedBesselJ slowOscillatingForcing k (-z) = 0 := by
  intro p q
  let J (z : ℝ) := forcedBesselJ slowOscillatingForcing k (-z)
  let B (z : ℝ) := √z * J z
  let A := slowOscillatingEnvelope
  let c := √(1 / π)
  let phase (z : ℝ) := z * p + q
  let left (n : ℕ) := ((n : ℝ) * π - q) / p
  let center (n : ℕ) := (n : ℝ) * π + π / 2
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  have hc : 0 < c := by unfold c; positivity
  have hlower : ∀ z, c ≤ A z := slowOscillatingEnvelope_lower
  have hJ (z : ℝ) := hasDerivAt_forcedBesselJ_neg slowOscillatingForcing_lipschitz.continuous k z
  have hB : Continuous B := continuous_sqrt.mul (continuous_iff_continuousAt.mpr fun z ↦ (hJ z).continuousAt)
  have hBd {z : ℝ} (hz : 0 < z) : DifferentiableAt ℝ B z :=
    ((hasDerivAt_sqrt hz.ne').mul (hJ z)).differentiableAt
  have hprofile : Tendsto (fun z ↦ B z - A z * cos (phase z)) atTop (𝓝 0) := by
    simpa only [B, J, A, phase, p, q, ← add_sub_assoc] using
      slowOscillatingForcing_modulated_bessel_asymptotic k
  have hderiv : Tendsto (fun z ↦ deriv B z + p * A z * sin (phase z)) atTop (𝓝 0) := by
    simpa only [B, J, A, phase, p, q, ← add_sub_assoc] using
      slowOscillatingForcing_scaled_bessel_deriv_asymptotic k
  have hsmall : ∀ᶠ z in atTop, |B z - A z * cos (phase z)| < c / 2 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hprofile _ (by positivity)
  have hslope : ∀ᶠ z in atTop, |deriv B z + p * A z * sin (phase z)| < p * c / 4 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hderiv _ (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hsmall.and hslope))
  have hleftTop : Tendsto left atTop atTop :=
    (tendsto_atTop_add_const_right _ (-q) <|
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pi_pos).atTop_div_const hp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hleftTop.eventually (eventually_ge_atTop T))
  obtain ⟨N₂, hN₂⟩ := exists_zero_near_cosine_grid hB hp hc
    (show 0 < π / 3 by positivity) hlower hprofile
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := (le_max_left N₁ N₂).trans hn
  have hn₂ := (le_max_right N₁ N₂).trans hn
  have htail {z : ℝ} (hz : z ∈ Icc (left n) (left (n + 1))) := hT z ((hN₁ n hn₁).trans hz.1)
  have hcellPhase {z : ℝ} : z ∈ Icc (left n) (left (n + 1)) ↔ |phase z - center n| ≤ π / 2 := by
    simp only [mem_Icc, left, div_le_iff₀ hp, le_div_iff₀ hp, Nat.cast_add, Nat.cast_one,
      abs_le, phase, center]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  let lo := (center n - π / 3 - q) / p
  let hi := (center n + π / 3 - q) / p
  have hwindow {z : ℝ} : z ∈ Icc lo hi ↔ |phase z - center n| ≤ π / 3 := by
    simp only [mem_Icc, lo, hi, div_le_iff₀ hp, le_div_iff₀ hp, abs_le, phase]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hroot_window {z : ℝ} (hz : z ∈ Icc (left n) (left (n + 1))) (hzero : J z = 0) :
      z ∈ Icc lo hi := by
    have he := (htail hz).2.1
    have hAz := hlower z
    rw [show B z = 0 by simp [B, hzero], zero_sub, abs_neg, abs_mul,
      abs_of_pos (hc.trans_le hAz)] at he
    have hcos : |cos (phase z)| ≤ 1 / 2 := by
      apply le_of_lt
      apply (mul_lt_mul_iff_right₀ hc).mp
      exact ((mul_le_mul_of_nonneg_right hAz (abs_nonneg _)).trans_lt he).trans_eq (by ring)
    have hsin : |sin (phase z - center n)| = |cos (phase z)| := by
      rw [show phase z - center n = (phase z - π / 2) - (n : ℝ) * π by unfold center; ring,
        sin_sub_nat_mul_pi, sin_sub_pi_div_two]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb := ((mul_abs_le_abs_sin (hcellPhase.mp hz)).trans_eq hsin).trans hcos
    apply hwindow.mpr
    have hb' := mul_le_mul_of_nonneg_left hb pi_div_two_pos.le
    have hcancel : π / 2 * (2 / π * |phase z - center n|) = |phase z - center n| := by
      field_simp [pi_ne_zero]
    rw [hcancel] at hb'
    linarith only [hb', pi_pos]
  let σ : ℝ := (-1) ^ n
  have hσ : |σ| = 1 := by simp [σ, abs_pow]
  have hmon : StrictMonoOn (fun z ↦ -σ * B z) (Icc lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) (continuous_const.mul hB).continuousOn
      (fun z hz ↦ ?_)
    have hnear := hwindow.mp (interior_subset hz)
    have hzcell := hcellPhase.mpr (hnear.trans (by linarith only [pi_pos]))
    obtain ⟨hzpos, _, hE⟩ := htail hzcell
    have hsin : (1 : ℝ) / 2 ≤ σ * sin (phase z) :=
      signed_sin_ge_half_of_phase_near n hnear
    have hmodel : (p * c) / 2 ≤ σ * (p * A z * sin (phase z)) := by
      have hAz : 0 < A z := hc.trans_le (hlower z)
      calc
        _ ≤ (p * A z) / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlower z) hp.le) (by norm_num)
        _ ≤ (p * A z) * (σ * sin (phase z)) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hsin) (mul_nonneg hp.le hAz.le)
        _ = _ := by ring
    have hscaled : |σ * (deriv B z + p * A z * sin (phase z))| < p * c / 4 := by
      rwa [abs_mul, hσ, one_mul]
    rw [((hBd hzpos).hasDerivAt.const_mul (-σ)).deriv]
    have he := (abs_lt.mp hscaled).2
    rw [mul_add] at he
    rw [neg_mul]
    linarith only [he, hmodel, mul_pos hp hc]
  obtain ⟨z, hz, hzB, hzNear⟩ := hN₂ n hn₂
  have hzJ : J z = 0 := (mul_eq_zero.mp hzB).resolve_left (sqrt_pos.mpr hz).ne'
  have hzcell := hcellPhase.mpr (hzNear.le.trans (by linarith only [pi_pos]))
  refine ⟨z, ⟨hzcell, hzJ⟩, ?_⟩
  rintro w ⟨hwcell, hwJ⟩
  have hwB : B w = 0 := by simp [B, show J w = 0 from hwJ]
  exact hmon.injOn (hroot_window hwcell hwJ) (hroot_window hzcell hzJ) (by simp [hwB, hzB])

end Josephson

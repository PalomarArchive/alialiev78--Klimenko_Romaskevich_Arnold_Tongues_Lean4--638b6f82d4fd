module

public import Josephson.CorrectedBesselEstimate
public import Josephson.SlowOscillatingForcing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The rate of approximation of the signed return-bias gap by the generalized Bessel integral. -/

@[expose] public section

open Filter Function Real
open scoped Interval Topology

namespace Josephson

/-- The physical gap between the two phase return biases differs from twice
the generalized Bessel integral by at most a logarithmic-over-linear error.
After square-root scaling, the same estimate gives a logarithmic-over-square-root error. -/
theorem forcedBessel_gap_rate_fixed_damping {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) :
    ∃ C Z : ℝ, 0 < C ∧ 1 ≤ Z ∧ ∀ z ≥ Z,
      let D := forcedPhaseBias g (μ * z) μ k π - forcedPhaseBias g (μ * z) μ k 0
      let J := forcedBesselJ g k (-z)
      |D - 2 * J| ≤ C * ((1 + log z) / z) ∧
        |√z * D / 2 - √z * J| ≤ C * ((1 + log z) / √z) := by
  obtain ⟨C₁, C₂, K₁, K₂, K₃, hC₁, _, hK₁, hK₂, hK₃, hB⟩ :=
    section5_bessel_estimate_corrected h₀ h₁ h₂ h₃
  let R := (|(k : ℝ) * μ| + 1) / C₁
  let Z := max 1 (max (R ^ 2 / μ ^ 2) C₂)
  let A := K₁ + K₂ / μ ^ 3
  let B := K₃ / μ
  let C := 2 * (A + B)
  have hA : 0 < A := by unfold A; positivity
  have hB₀ : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have hZ : 1 ≤ Z := le_max_left _ _
  refine ⟨C, Z, hC, hZ, fun z hz ↦ ?_⟩
  have hz₁ : 1 ≤ z := hZ.trans hz
  have hz₀ : 0 < z := zero_lt_one.trans_le hz₁
  have hlog : 0 ≤ log z := log_nonneg hz₁
  have hR : 0 ≤ R := by unfold R; positivity
  have hzLarge : max (R ^ 2 / μ ^ 2) C₂ ≤ z := (le_max_right _ _).trans hz
  have hR₂ : R ^ 2 ≤ (μ * z) * μ := by
    rw [show (μ * z) * μ = z * μ ^ 2 by ring]
    exact (div_le_iff₀ (pow_pos hμ 2)).mp ((le_max_left _ _).trans hzLarge)
  have hS := sqrt_le_sqrt hR₂
  rw [sqrt_sq hR] at hS
  have hsize : |(k : ℝ) * μ| + 1 ≤ C₁ * √((μ * z) * μ) :=
    (div_le_iff₀' hC₁).mp hS
  have hb : C₂ * μ ≤ μ * z := by
    rw [mul_comm μ z]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hzLarge) hμ.le
  obtain ⟨hzero, hpi⟩ := hB g hg hgper hgeven hgN hgzero hsub (μ * z) μ k hμ hsize hb
  have hrescale : μ * z / μ = z := mul_div_cancel_left₀ _ hμ.ne'
  rw [hrescale] at hzero hpi
  let V (x : ℝ) := forcedPhaseBias g (μ * z) μ k x
  let D := V π - V 0
  let J := forcedBesselJ g k (-z)
  let E₀ := V 0 / μ - (k : ℝ) + (1 / μ) * J
  let Eπ := V π / μ - (k : ℝ) - (1 / μ) * J
  let W := (1 / (μ * z)) * (A + B * log z)
  have hE₀ : |E₀| ≤ W := hzero
  have hEπ : |Eπ| ≤ W := hpi
  have hE : |Eπ - E₀| ≤ W + W := by
    have htri := abs_add_le Eπ (-E₀)
    rw [← sub_eq_add_neg, abs_neg] at htri
    exact htri.trans (add_le_add hEπ hE₀)
  have hD : D - 2 * J = μ * (Eπ - E₀) := by
    unfold D Eπ E₀
    field_simp [hμ.ne']
    ring
  have hphysical : |D - 2 * J| ≤ C * ((1 + log z) / z) := by
    rw [hD, abs_mul, abs_of_pos hμ]
    calc
      μ * |Eπ - E₀| ≤ μ * (W + W) := mul_le_mul_of_nonneg_left hE hμ.le
      _ = 2 * (A + B * log z) / z := by
        unfold W
        field_simp [hμ.ne', hz₀.ne']
        ring
      _ ≤ C * ((1 + log z) / z) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hz₀.le
        unfold C
        nlinarith only [hB₀, mul_nonneg hA.le hlog]
  refine ⟨hphysical, ?_⟩
  change |√z * D / 2 - √z * J| ≤ C * ((1 + log z) / √z)
  have hs : 0 < √z := sqrt_pos.mpr hz₀
  have hs_div : √z / z = 1 / √z := by
    apply (div_eq_div_iff hz₀.ne' hs.ne').mpr
    rw [← pow_two, sq_sqrt hz₀.le, one_mul]
  rw [show √z * D / 2 - √z * J = (√z / 2) * (D - 2 * J) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ √z / 2)]
  calc
    (√z / 2) * |D - 2 * J| ≤ (√z / 2) * (C * ((1 + log z) / z)) :=
      mul_le_mul_of_nonneg_left hphysical (by positivity)
    _ = (C / 2) * (1 + log z) * (√z / z) := by ring
    _ = (C / 2) * ((1 + log z) / √z) := by rw [hs_div]; ring
    _ ≤ C * ((1 + log z) / √z) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)

/-- The two signed-gap estimates for the explicit slowly oscillating forcing. -/
theorem slowOscillatingForcing_bessel_gap_rate {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ C Z : ℝ, 0 < C ∧ 1 ≤ Z ∧ ∀ z ≥ Z,
      let D := forcedPhaseBias slowOscillatingForcing (μ * z) μ k π -
        forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0
      let J := forcedBesselJ slowOscillatingForcing k (-z)
      |D - 2 * J| ≤ C * ((1 + log z) / z) ∧
        |√z * D / 2 - √z * J| ≤ C * ((1 + log z) / √z) :=
  forcedBessel_gap_rate_fixed_damping (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic slowOscillatingForcing_even
    (fun t ↦ (slowOscillatingForcing_bound t).trans (by norm_num))
    slowOscillatingForcing_mean_zero slowOscillatingForcing_sublevel hμ k

/-- The normalized signed-gap error scale tends to zero. -/
theorem tendsto_forcedBessel_gap_rate_atTop :
    Tendsto (fun z : ℝ ↦ (1 + log z) / √z) atTop (𝓝 0) := by
  have hinv : Tendsto (fun z : ℝ ↦ 1 / √z) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hlog : Tendsto (fun z : ℝ ↦ log z / √z) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).tendsto_div_nhds_zero
  simpa only [add_div, add_zero] using hinv.add hlog

/-- A frequency shift of magnitude at most one changes the normalized error
bound by at most a factor of four for frequencies at least two. -/
theorem forcedBessel_gap_rate_shift_le {z h : ℝ} (hz : 2 ≤ z) (hh : |h| ≤ 1) :
    (1 + log (z + h)) / √(z + h) ≤ 4 * ((1 + log z) / √z) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  have hz₀ : 0 < z := by linarith only [hz]
  have hzh₀ : 0 < z + h := by linarith only [hz, hl]
  have hlog₀ : 0 ≤ log z := log_nonneg (by linarith only [hz])
  have hlog := log_le_log hzh₀ (show z + h ≤ 2 * z by linarith only [hz, hu])
  rw [log_mul two_ne_zero hz₀.ne'] at hlog
  have hlog₂ : log (2 : ℝ) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnum : 1 + log (z + h) ≤ 2 * (1 + log z) :=
    by linarith only [hlog, hlog₂, hlog₀]
  have hs : √z ≤ 2 * √(z + h) := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt hz₀.le, mul_pow, sq_sqrt hzh₀.le]
    linarith only [hz, hl]
  have hden : (√(z + h))⁻¹ ≤ 2 / √z := by
    rw [← one_div]
    exact (div_le_div_iff₀ (sqrt_pos.mpr hzh₀) (sqrt_pos.mpr hz₀)).mpr (by simpa using hs)
  rw [div_eq_mul_inv]
  calc
    (1 + log (z + h)) * (√(z + h))⁻¹ ≤ (2 * (1 + log z)) * (2 / √z) :=
      mul_le_mul hnum hden (by positivity) (by positivity)
    _ = 4 * ((1 + log z) / √z) := by ring

end Josephson

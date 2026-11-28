module

public import Josephson.SlowOscillatingForcing
import Josephson.StationaryFrequencySequences
import Josephson.SubsequenceQuadraticBlowup
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Rescaled profiles of the slowly oscillating forcing

A finite nonzero change of scale leaves the slow logarithmic phase unchanged
in the limit. Each subsequential limit of its sine therefore gives a linear
profile of the forcing around its zero at π/2.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

private theorem slow_log_phase_sub_tendsto_zero {h r : ℕ → ℝ} {v : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun n ↦ log (1 + |log (|h n * r n|)|) - log (1 + |log (h n)|))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n ↦ log (h n)) atTop atBot :=
    tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      h hzero (Eventually.of_forall hpos))
  have hh₁ := hzero.eventually (Iio_mem_nhds zero_lt_one)
  have hneglog : Tendsto (fun n ↦ -(log (h n))) atTop atTop :=
    tendsto_neg_atTop_iff.mpr hlog
  have hden : Tendsto (fun n ↦ 1 + |log (h n)|) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hh₁, tendsto_atTop.1 hneglog b] with n hn hlarge
    change b ≤ -(log (h n)) at hlarge
    change b ≤ 1 + |log (h n)|
    rw [abs_of_nonpos (log_nonpos (hpos n).le (le_of_lt hn))]
    linarith
  have hlog_r : Tendsto (fun n ↦ log |r n|) atTop (𝓝 (log |v|)) :=
    (continuousAt_log (abs_ne_zero.mpr hv)).tendsto.comp hr.abs
  have hdiv : Tendsto (fun n ↦ log |r n| / (1 + |log (h n)|)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      hlog_r.mul (tendsto_inv_atTop_zero.comp hden)
  have hprod : Tendsto (fun n ↦ |h n * r n|) atTop (𝓝 0) := by
    simpa only [zero_mul, abs_zero] using (hzero.mul hr).abs
  have hr_ne : ∀ᶠ n in atTop, r n ≠ 0 :=
    hr.eventually (isOpen_ne.mem_nhds hv)
  have hratio :
      Tendsto (fun n ↦ (1 + |log (|h n * r n|)|) / (1 + |log (h n)|)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦ 1 - log |r n| / (1 + |log (h n)|)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub hdiv
    refine hlim.congr' ?_
    filter_upwards [hh₁, hprod.eventually (Iio_mem_nhds zero_lt_one), hr_ne]
      with n hn hprod_n hr_n
    have hh_log := log_nonpos (hpos n).le (le_of_lt hn)
    have hprod_log := log_nonpos (abs_nonneg (h n * r n)) (le_of_lt hprod_n)
    have hmul : log |h n * r n| = log (h n) + log |r n| := by
      rw [abs_mul, abs_of_pos (hpos n), log_mul (hpos n).ne' (abs_ne_zero.mpr hr_n)]
    rw [abs_of_nonpos hh_log, abs_of_nonpos hprod_log, hmul]
    have hden_ne : 1 + -(log (h n)) ≠ 0 := by linarith
    field_simp
    ring
  have hlogratio :
      Tendsto (fun n ↦ log ((1 + |log (|h n * r n|)|) / (1 + |log (h n)|))) atTop
        (𝓝 0) := by
    rw [← log_one]
    exact (continuousAt_log (x := 1) one_ne_zero).tendsto.comp hratio
  refine hlogratio.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [log_div (by positivity) (by positivity)]

private theorem slow_sin_phase_tendsto {h r : ℕ → ℝ} {v c : ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 v)) (hv : v ≠ 0)
    (hphase : Tendsto (fun n ↦ sin (log (1 + |log (h n)|))) atTop (𝓝 c)) :
    Tendsto (fun n ↦ sin (log (1 + |log (|h n * r n|)|))) atTop (𝓝 c) := by
  have hdiff := (slow_log_phase_sub_tendsto_zero hpos hzero hr hv).abs
  have hsin : Tendsto (fun n ↦ sin (log (1 + |log (|h n * r n|)|)) -
      sin (log (1 + |log (h n)|))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_sin_sub_sin_le _ _) ?_
    simpa only [abs_zero] using hdiff
  simpa only [sub_add_cancel, zero_add] using hsin.add hphase

/-- A subsequential phase limit gives a linear rescaled profile at the forcing zero. -/
theorem slowForcing_tendsto_scaled {h : ℕ → ℝ}
    (hpos : ∀ n, 0 < h n) (hzero : Tendsto h atTop (𝓝 0)) {c : ℝ}
    (hphase : Tendsto (fun n ↦ sin (log (1 + |log (h n)|))) atTop (𝓝 c)) (u : ℝ) :
    Tendsto (fun n ↦ slowOscillatingForcing (π / 2 + h n * u) / h n)
      atTop (𝓝 (-(1 + c / 4) * u)) := by
  by_cases hu : u = 0
  · simp [hu, slowOscillatingForcing, slowOscillatingResponse, cos_pi_div_two]
  let r : ℕ → ℝ := fun n ↦ cos (π / 2 + h n * u) / h n
  have hcos : ∀ n, h n * r n = cos (π / 2 + h n * u) := by
    intro n
    exact mul_div_cancel₀ _ (hpos n).ne'
  have hu₀ : Tendsto (fun n ↦ h n * u) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [zero_mul] using (hzero.mul_const u)
    · exact Eventually.of_forall fun n ↦ mul_ne_zero (hpos n).ne' hu
  have hd : HasDerivAt cos (-1) (π / 2) := by
    simpa only [sin_pi_div_two] using hasDerivAt_cos (π / 2)
  have hr : Tendsto r atTop (𝓝 (-u)) := by
    have hs := (hd.tendsto_slope_zero.comp hu₀).mul_const u
    rw [neg_one_mul] at hs
    refine hs.congr' (Eventually.of_forall fun n ↦ ?_)
    change ((h n * u)⁻¹ • (cos (π / 2 + h n * u) - cos (π / 2))) * u = r n
    rw [cos_pi_div_two, sub_zero, smul_eq_mul]
    dsimp only [r]
    have hh_ne := (hpos n).ne'
    field_simp
  have hsine := slow_sin_phase_tendsto hpos hzero hr (neg_ne_zero.mpr hu) hphase
  have hfactor : Tendsto (fun n ↦ 1 + sin (log (1 + |log (|h n * r n|)|)) / 4)
      atTop (𝓝 (1 + c / 4)) :=
    (hsine.div_const 4).const_add 1
  have hlim := hfactor.mul hr
  rw [mul_neg, ← neg_mul] at hlim
  refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
  change (1 + sin (log (1 + |log (|h n * r n|)|)) / 4) * r n =
    slowOscillatingForcing (π / 2 + h n * u) / h n
  rw [hcos]
  simp only [r, slowOscillatingForcing, slowOscillatingResponse]
  ring

/-- The forcing primitive has a quadratic rescaling limit along each sequence for
which the slow phase has a limit. -/
theorem slowForcing_tendsto_primitive_blowup {z : ℕ → ℝ}
    (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop) {c : ℝ}
    (hphase : Tendsto (fun n ↦ sin (log (1 + |log ((√(z n))⁻¹)|))) atTop (𝓝 c))
    (y : ℝ) :
    Tendsto (fun n ↦ z n *
      (responsePrimitive slowOscillatingForcing (π / 2 + y / √(z n)) -
        responsePrimitive slowOscillatingForcing (π / 2))) atTop
      (𝓝 (-(1 + c / 4) * y ^ 2 / 2)) := by
  apply tendsto_subsequence_quadratic_blowup hz
    (responsePrimitive_deriv slowOscillatingForcing_lipschitz.continuous)
    slowOscillatingForcing_lipschitz slowOscillatingForcing_zero _ y
  intro u
  have hpos : ∀ n, 0 < (√(z n))⁻¹ := fun n ↦ inv_pos.mpr (sqrt_pos.mpr (hz n))
  have hzero : Tendsto (fun n ↦ (√(z n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hzTop)
  refine (slowForcing_tendsto_scaled hpos hzero hphase u).congr fun n ↦ ?_
  rw [inv_mul_eq_div, div_inv_eq_mul, mul_comm]

/-- The Lipschitz forcing has no derivative at its stationary zero. -/
theorem slowOscillatingForcing_not_differentiableAt_center :
    ¬ DifferentiableAt ℝ slowOscillatingForcing (π / 2) := by
  intro hdiff
  have hslope (q : ℝ) (hq : 0 ≤ q) :
      deriv slowOscillatingForcing (π / 2) = -(1 + sin q / 4) := by
    obtain ⟨z, hz, _, hzero, _, hphase⟩ :=
      exists_stationary_frequency_sequence_exp (p := 1) one_pos hq
    let h : ℕ → ℝ := fun n ↦ (√(z n))⁻¹
    have hpos : ∀ n, 0 < h n := fun n ↦ inv_pos.mpr (sqrt_pos.mpr (hz n))
    have hright : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hzero
        (Eventually.of_forall hpos)
    have hlim := hdiff.hasDerivAt.tendsto_slope_zero_right.comp hright
    have hmodel := slowForcing_tendsto_scaled hpos hzero hphase 1
    rw [mul_one] at *
    apply tendsto_nhds_unique _ hmodel
    refine hlim.congr fun n ↦ ?_
    change (h n)⁻¹ • (slowOscillatingForcing (π / 2 + h n) -
      slowOscillatingForcing (π / 2)) = slowOscillatingForcing (π / 2 + h n * 1) / h n
    rw [mul_one, slowOscillatingForcing_zero, sub_zero, smul_eq_mul]
    exact (div_eq_inv_mul _ _).symm
  have hpos := hslope (π / 2) (by positivity)
  have hneg := hslope (π / 2 + π) (by positivity)
  rw [sin_pi_div_two] at hpos
  rw [sin_add_pi, sin_pi_div_two] at hneg
  linarith

end Josephson

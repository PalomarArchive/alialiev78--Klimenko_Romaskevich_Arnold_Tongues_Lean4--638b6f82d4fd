module

public import Josephson.Flow
public import Josephson.KernelEstimates
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Integral estimates from a small-level-set bound

The forcing need not be sinusoidal. A linear bound for the measure of its
small values gives the two kernel bounds by the layer-cake formula.
-/

@[expose] public section

open MeasureTheory Real Set Filter intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- Quantitative transversality in Section 5, measured over a forcing period. -/
def ForcingSublevelBound (g : ℝ → ℝ) (L₀ L₃ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / L₀ →
    (volume.restrict (Ioc 0 period)).real {t : ℝ | |g t| < ε} ≤ L₃ * ε

/-- Kernel controlling the small-slope portion of the regularized integral. -/
noncomputable def forcingPeakKernel (g : ℝ → ℝ) (z t : ℝ) : ℝ :=
  1 / (1 + z * (g t) ^ 2)

/-- Kernel controlling the absolute integral of the regularizer. -/
noncomputable def forcingLogKernel (g : ℝ → ℝ) (z t : ℝ) : ℝ :=
  1 / (√z + z * |g t|)

theorem continuous_forcingPeakKernel {g : ℝ → ℝ} {z : ℝ} (hg : Continuous g)
    (hz : 0 ≤ z) : Continuous (forcingPeakKernel g z) :=
  continuous_const.div (continuous_const.add (continuous_const.mul (hg.pow 2)))
    (fun _ ↦ by positivity)

theorem continuous_forcingLogKernel {g : ℝ → ℝ} {z : ℝ} (hg : Continuous g)
    (hz : 0 < z) : Continuous (forcingLogKernel g z) :=
  continuous_const.div (continuous_const.add (continuous_const.mul hg.abs))
    (fun _ ↦ by positivity)

private noncomputable def periodMeasure : Measure ℝ := volume.restrict (Ioc 0 period)

private instance : IsFiniteMeasure periodMeasure := Real.isFiniteMeasure_restrict_Ioc _ _

private theorem periodMeasure_univ : periodMeasure.real univ = period := by
  rw [periodMeasure, measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero,
    max_eq_left period_pos.le]

private theorem sublevel_le_global {g : ℝ → ℝ} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 ≤ L₃) (h : ForcingSublevelBound g L₀ L₃)
    {ε : ℝ} (hε : 0 < ε) :
    periodMeasure.real {t | |g t| ≤ ε} ≤ (2 * (L₃ + period * L₀)) * ε := by
  by_cases hsmall : 2 * ε < 1 / L₀
  · calc
      _ ≤ periodMeasure.real {t | |g t| < 2 * ε} := by
        refine measureReal_mono (fun t ht ↦ ?_) (measure_ne_top periodMeasure _)
        change |g t| ≤ ε at ht
        change |g t| < 2 * ε
        exact lt_of_le_of_lt ht (by linarith)
      _ ≤ L₃ * (2 * ε) := h (2 * ε) (by positivity) hsmall
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg period_pos.le h₀.le) hε.le]
  · have hm : 1 ≤ 2 * ε * L₀ := by
      exact (div_le_iff₀ h₀).mp (le_of_not_gt hsmall)
    calc
      _ ≤ period := periodMeasure_univ ▸ measureReal_mono (subset_univ _)
      _ ≤ period * (2 * ε * L₀) := le_mul_of_one_le_right period_pos.le hm
      _ ≤ _ := by nlinarith only [mul_nonneg h₃ hε.le]

private theorem layerCakeUnitIntegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {K : α → ℝ}
    (hK : Measurable K) (hn : ∀ t, 0 ≤ K t) (hb : ∀ t, K t ≤ 1) :
    (∫ t, K t ∂ν) = ∫ s in (0 : ℝ)..1, ν.real {t | s ≤ K t} := by
  have hI : Integrable K ν := Integrable.of_bound hK.aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hn t)]; exact hb t)
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact hI.integral_eq_integral_Ioc_meas_le (Eventually.of_forall hn) (Eventually.of_forall hb)

private theorem tail_antitone {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (K : α → ℝ) :
    Antitone (fun u ↦ ν.real {t | u ≤ K t}) :=
  fun _ _ huv ↦ measureReal_mono fun _ ht ↦ huv.trans ht

private theorem inverse_sqrt_integrals (C : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ C * t ^ (-(1 / 2) : ℝ)) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, C * t ^ (-(1 / 2) : ℝ)) = 2 * C := by
  constructor
  · exact (intervalIntegrable_rpow' (by norm_num : -(1 / 2 : ℝ) > -1)).const_mul C
  · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : -(1 / 2 : ℝ) > -1))]
    norm_num [Real.zero_rpow]
    ring

private theorem sqrt_tail_bound {s u v : ℝ} (hs : 0 < s) (hu : 0 < u)
    (h : u ≤ 1 / (1 + (s * v) ^ 2)) : |v| ≤ 1 / (s * √u) := by
  have hden : 0 < 1 + (s * v) ^ 2 := by positivity
  have hh := (le_div_iff₀ hden).mp h
  have sq : (s * √u * |v|) ^ 2 = u * (s * v) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt hu.le, sq_abs, mul_pow]
    ring
  apply (le_div_iff₀ (by positivity : 0 < s * √u)).mpr
  by_contra! bad
  have hbad : 1 < s * √u * |v| := by rwa [mul_comm]
  have hi := pow_lt_pow_left₀ hbad zero_le_one (n := 2) (by decide)
  rw [one_pow, sq] at hi
  nlinarith only [hh, hi, hu]

/-- A linear measure bound on the sublevel sets implies an inverse-square-root
integral bound for the inverse quadratic kernel on any finite measure space. -/
theorem integral_inverse_quadratic_of_sublevels {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ} {L z : ℝ}
    (hg : Measurable g)
    (hsub : ∀ ε > 0, ν.real {t | |g t| ≤ ε} ≤ L * ε) (hz : 0 < z) :
    (∫ t, 1 / (1 + z * (g t) ^ 2) ∂ν) ≤ (2 * L) / √z := by
  let s := √z
  have hs : 0 < s := sqrt_pos.mpr hz
  have hs2 : s ^ 2 = z := sq_sqrt hz.le
  let K : α → ℝ := fun t ↦ 1 / (1 + z * (g t) ^ 2)
  let P : ℝ → ℝ := fun u ↦ ν.real {t | u ≤ K t}
  have hK : Measurable K :=
    measurable_const.div (measurable_const.add (measurable_const.mul (hg.pow_const 2)))
  have hP : (∫ t, K t ∂ν) = ∫ u in (0 : ℝ)..1, P u := by
    apply layerCakeUnitIntegral hK
    · intro t
      unfold K
      positivity
    · intro t
      unfold K
      exact (div_le_iff₀ (by positivity)).mpr (by
        simp only [one_mul, le_add_iff_nonneg_right]
        positivity)
  change (∫ t, K t ∂ν) ≤ _
  rw [hP]
  have hcalc := inverse_sqrt_integrals (L / s)
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, L / s * u ^ (-(1 / 2) : ℝ) := by
      refine integral_mono_on_of_le_Ioo zero_le_one
        ((tail_antitone (ν := ν) K).intervalIntegrable) hcalc.1 ?_
      intro u hu
      have hu₀ : 0 < u := hu.1
      have hu' : 0 < 1 / (s * √u) := by positivity
      have hset : {t | u ≤ K t} ⊆ {t | |g t| ≤ 1 / (s * √u)} := by
        intro t ht
        change u ≤ 1 / (1 + z * g t ^ 2) at ht
        rw [← hs2, ← mul_pow] at ht
        exact sqrt_tail_bound hs hu₀ ht
      have he := (measureReal_mono hset).trans (hsub (1 / (s * √u)) hu')
      change P u ≤ L * (1 / (s * √u)) at he
      rw [Real.rpow_neg hu₀.le, ← sqrt_eq_rpow]
      exact he.trans_eq (by ring)
    _ = _ := by rw [hcalc.2]; dsimp [s]; ring

private theorem reciprocal_tail_bound {s u v : ℝ} (hs : 0 < s) (hu : 0 < u)
    (h : u ≤ 1 / (1 + s * |v|)) : |v| ≤ 1 / (s * u) := by
  have hh := (le_div_iff₀ (show 0 < 1 + s * |v| by positivity)).mp h
  apply (le_div_iff₀ (by positivity : 0 < s * u)).mpr
  nlinarith only [hh, hu]

private theorem integral_scaled_logKernel {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ} {L s : ℝ}
    (hg : Measurable g)
    (hsub : ∀ ε > 0, ν.real {t | |g t| ≤ ε} ≤ L * ε) (hs : 1 ≤ s) :
    (∫ t, (1 / (1 + s * |g t|)) ∂ν) ≤ (ν.real univ + L * log s) / s := by
  have hs₀ : 0 < s := by linarith
  let J : α → ℝ := fun t ↦ 1 / (1 + s * |g t|)
  have hJ : Measurable J :=
    measurable_const.div (measurable_const.add (measurable_const.mul (continuous_abs.measurable.comp hg)))
  have hJb (t : α) : J t ≤ 1 := by
    change 1 / (1 + s * |g t|) ≤ 1
    exact (div_le_iff₀ (by positivity)).mpr (by simp [mul_nonneg hs₀.le (abs_nonneg (g t))])
  let P : ℝ → ℝ := fun u ↦ ν.real {t | u ≤ J t}
  have hP : (∫ t, J t ∂ν) = ∫ u in (0 : ℝ)..1, P u :=
    layerCakeUnitIntegral hJ (fun t ↦ by unfold J; positivity) hJb
  change (∫ t, J t ∂ν) ≤ _
  rw [hP, ← integral_add_adjacent_intervals
    ((tail_antitone (ν := ν) J).intervalIntegrable (a := 0) (b := 1 / s))
    ((tail_antitone (ν := ν) J).intervalIntegrable (a := 1 / s) (b := 1))]
  have hs₁ : 1 / s ≤ 1 := (div_le_iff₀ hs₀).mpr (by simpa only [one_mul] using hs)
  have hs₂ : 0 < 1 / s := by positivity
  have hleft : (∫ u in (0 : ℝ)..(1 / s), P u) ≤ ν.real univ / s := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..(1 / s), ν.real univ := by
        apply integral_mono_on hs₂.le (tail_antitone (ν := ν) J).intervalIntegrable
          (continuous_const.intervalIntegrable _ _)
        intro u _
        exact measureReal_mono (subset_univ _)
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hright : (∫ u in (1 / s)..(1 : ℝ), P u) ≤ L * log s / s := by
    have hInv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Icc (1 / s) 1) :=
      continuousOn_id.inv₀ (fun _ hu ↦ (hs₂.trans_le hu.1).ne')
    calc
      _ ≤ ∫ u in (1 / s)..(1 : ℝ), L / s * u⁻¹ := by
        apply integral_mono_on hs₁ (tail_antitone (ν := ν) J).intervalIntegrable
          ((continuousOn_const.mul hInv).intervalIntegrable_of_Icc hs₁)
        intro u hu
        have hu₀ : 0 < u := hs₂.trans_le hu.1
        have hset : {t | u ≤ J t} ⊆ {t | |g t| ≤ 1 / (s * u)} := by
          intro t ht
          exact reciprocal_tail_bound hs₀ hu₀ ht
        have he := (measureReal_mono hset).trans
          (hsub (1 / (s * u)) (by positivity))
        exact he.trans_eq (by change L * (1 / (s * u)) = L / s * u⁻¹; ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs₂ zero_lt_one,
          one_div_div, div_one]
        ring
  exact (add_le_add hleft hright).trans_eq (by ring)

/-- The inverse linear kernel has a logarithmic integral bound on a finite measure space. -/
theorem integral_inverse_linear_of_sublevels {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℝ} {L z : ℝ}
    (hg : Measurable g)
    (hsub : ∀ ε > 0, ν.real {t | |g t| ≤ ε} ≤ L * ε) (hz : 1 ≤ z) :
    (∫ t, 1 / (√z + z * |g t|) ∂ν) ≤ (ν.real univ + (L / 2) * log z) / z := by
  have hz₀ : 0 < z := by linarith
  have hs : 0 < √z := sqrt_pos.mpr hz₀
  have hs₁ : 1 ≤ √z := by simpa only [sqrt_one] using sqrt_le_sqrt hz
  have hscale : (∫ t, 1 / (√z + z * |g t|) ∂ν) =
      1 / √z * (∫ t, 1 / (1 + √z * |g t|) ∂ν) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    exact Eventually.of_forall fun t ↦ by
      change (1 / (√z + z * |g t|)) = 1 / √z * (1 / (1 + √z * |g t|))
      have hden : √z + z * |g t| = √z * (1 + √z * |g t|) := by
        rw [mul_add, mul_one, ← mul_assoc, ← pow_two, sq_sqrt hz₀.le]
      rw [hden]
      simp only [one_div, mul_inv_rev, mul_comm]
  rw [hscale]
  calc
    _ ≤ 1 / √z * ((ν.real univ + L * log (√z)) / √z) :=
      mul_le_mul_of_nonneg_left (integral_scaled_logKernel hg hsub hs₁) (by positivity)
    _ = _ := by
      rw [show 1 / √z * ((ν.real univ + L * log √z) / √z) =
        (ν.real univ + L * log √z) / (√z) ^ 2 by ring, sq_sqrt hz₀.le,
        log_sqrt hz₀.le]
      ring

/-- The kernel estimates with constants uniform in the forcing law. -/
theorem forcing_kernel_estimates {g : ℝ → ℝ} {L₀ L₃ z : ℝ}
    (hg : Continuous g) (h₀ : 0 < L₀) (h₃ : 0 ≤ L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hz : 4 ≤ z) :
    (∫ t in (0 : ℝ)..period, forcingPeakKernel g z t) ≤
        (4 * (L₃ + period * L₀)) / √z ∧
    (∫ t in (0 : ℝ)..period, forcingLogKernel g z t) ≤
        (period + 2 * (L₃ + period * L₀)) / z * log z := by
  have hz₀ : 0 < z := by linarith
  let L := 2 * (L₃ + period * L₀)
  have hL : 0 ≤ L := by
    have hp := period_pos
    unfold L
    positivity
  have hglobal (ε : ℝ) (hε : 0 < ε) :
      periodMeasure.real {t | |g t| ≤ ε} ≤ L * ε := sublevel_le_global h₀ h₃ hsub hε
  have hPeak := integral_inverse_quadratic_of_sublevels hg.measurable hglobal hz₀
  have hLog := integral_inverse_linear_of_sublevels hg.measurable hglobal (show 1 ≤ z by linarith)
  rw [intervalIntegral.integral_of_le period_pos.le,
    intervalIntegral.integral_of_le period_pos.le]
  change (∫ t, 1 / (1 + z * (g t) ^ 2) ∂periodMeasure) ≤ _ ∧
    (∫ t, 1 / (√z + z * |g t|) ∂periodMeasure) ≤ _
  refine ⟨hPeak.trans_eq (by unfold L; ring), hLog.trans ?_⟩
  have hlog : 1 ≤ log z := by
    have h := log_two_gt_d9
    have hk : log 4 ≤ log z := log_le_log (by norm_num) hz
    have heq : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
      norm_num
    linarith
  rw [periodMeasure_univ]
  calc
    _ ≤ ((period + L) * log z) / z := by
      apply div_le_div_of_nonneg_right _ hz₀.le
      nlinarith only [mul_le_mul_of_nonneg_left hlog period_pos.le,
        mul_nonneg hL (show 0 ≤ log z by linarith)]
    _ = _ := by unfold L; ring


private theorem cosine_sublevel_on_half_period {x ε : ℝ} (hx₀ : 0 ≤ x) (hxπ : x ≤ π)
    (h : |cos x| < ε) : |x - π / 2| < π / 2 * ε := by
  have hb : |π / 2 - x| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hJordan := mul_le_sin (abs_nonneg (π / 2 - x)) hb
  rw [← abs_sin_eq_sin_abs_of_abs_le_pi (hb.trans (by linarith [pi_pos])),
    sin_pi_div_two_sub] at hJordan
  have hs := hJordan.trans_lt h
  have hs' : (2 * |π / 2 - x|) / π < ε := by convert hs using 1; ring
  have hh := (div_lt_iff₀ pi_pos).mp hs'
  rw [abs_sub_comm]
  linarith only [hh]

/-- The ordinary cosine forcing satisfies the small-level-set bound, with
total length at most `2π ε` for every positive threshold. -/
theorem forcingSublevelBound_cos : ForcingSublevelBound cos 1 period := by
  intro ε hε _
  let r := π / 2 * ε
  have hr : 0 < r := by unfold r; positivity
  let S₀ := Ioo (π / 2 - r) (π / 2 + r)
  let S₁ := Ioo (3 * π / 2 - r) (3 * π / 2 + r)
  have hM : MeasurableSet {t : ℝ | |cos t| < ε} :=
    measurableSet_lt (continuous_abs.comp continuous_cos).measurable measurable_const
  rw [measureReal_restrict_apply hM]
  have hsub : {t : ℝ | |cos t| < ε} ∩ Ioc 0 period ⊆ S₀ ∪ S₁ := by
    intro t ht
    obtain ⟨hc, ht₀, hT⟩ := ht
    change |cos t| < ε at hc
    by_cases htπ : t ≤ π
    · have hh := abs_lt.mp (cosine_sublevel_on_half_period ht₀.le htπ hc)
      exact Or.inl ⟨by dsimp [r]; linarith only [hh.1], by dsimp [r]; linarith only [hh.2]⟩
    · have hu₀ : 0 ≤ t - π := by linarith
      have huπ : t - π ≤ π := by unfold period at hT; linarith
      have hc' : |cos (t - π)| < ε := by simpa only [cos_sub_pi, abs_neg] using hc
      have hh := abs_lt.mp (cosine_sublevel_on_half_period hu₀ huπ hc')
      exact Or.inr ⟨by dsimp [r]; linarith only [hh.1], by dsimp [r]; linarith only [hh.2]⟩
  have hfinite : volume (S₀ ∪ S₁) ≠ ⊤ := (measure_union_lt_top
    (by simp [S₀, Real.volume_Ioo]) (by simp [S₁, Real.volume_Ioo])).ne
  calc
    _ ≤ volume.real (S₀ ∪ S₁) := measureReal_mono hsub hfinite
    _ ≤ volume.real S₀ + volume.real S₁ := measureReal_union_le S₀ S₁
    _ = _ := by
      have hS₀ : π / 2 - r ≤ π / 2 + r := by linarith
      have hS₁ : 3 * π / 2 - r ≤ 3 * π / 2 + r := by linarith
      change volume.real (Ioo (π / 2 - r) (π / 2 + r)) +
        volume.real (Ioo (3 * π / 2 - r) (3 * π / 2 + r)) = _
      rw [Real.volume_real_Ioo_of_le hS₀, Real.volume_real_Ioo_of_le hS₁]
      unfold period r
      ring

end Josephson

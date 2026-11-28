module

public import Josephson.BesselAmplitude
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Identifying the leading harmonic by a Laplace limit

The large-argument harmonic of a real function with an integrable tail error
is detected by the square-root singularity of its Laplace transform at the
positive imaginary unit.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Josephson

/-- The Laplace transform of the restriction of a real function to positive arguments. -/
noncomputable def realLaplace (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)

private noncomputable def halfPowerLaplace (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) / (Real.sqrt t : ℂ)

private theorem integrableOn_halfPowerLaplace_kernel {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) / (Real.sqrt t : ℂ)) (Ioi 0) := by
  apply (integrable_norm_iff ((show Measurable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) by fun_prop).div
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable |>.aestronglyMeasurable)).mp
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -(1 / 2 : ℝ))
    (b := s.re) (by norm_num) one_pos hs
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht₀ : 0 < t := ht
  change t ^ (-(1 / 2 : ℝ)) * Real.exp (-s.re * t ^ (1 : ℝ)) =
    ‖Complex.exp (-s * (t : ℂ)) / (Real.sqrt t : ℂ)‖
  rw [norm_div, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_one, Real.sqrt_eq_rpow,
    Real.rpow_neg ht₀.le]
  simp only [div_eq_mul_inv, mul_comm]

private theorem halfPowerLaplace_eq {s : ℂ} (hs : 0 < s.re) :
    halfPowerLaplace s = ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) := by
  unfold halfPowerLaplace
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (g := fun t : ℝ ↦
    Complex.exp (-s * (t : ℂ)) / (Real.sqrt t : ℂ)) (by norm_num)]
  rw [← mul_div_cancel₀ (((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ)) (two_ne_zero : (2 : ℂ) ≠ 0)]
  rw [← integral_gaussian_complex_Ioi hs, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : 0 < t := ht
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_ofNat,
    Real.sqrt_sq h.le, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  field_simp [show (t : ℂ) ≠ 0 by exact Complex.ofReal_ne_zero.mpr h.ne']

private theorem sqrt_mul_halfPowerLaplace_real {ε : ℝ} (hε : 0 < ε) :
    (Real.sqrt ε : ℂ) * halfPowerLaplace (ε : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [halfPowerLaplace_eq (by simpa using hε), ← Complex.ofReal_div]
  have h : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [← h, ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hε.le), ← Real.sqrt_eq_rpow,
    ← Complex.ofReal_mul, Real.sqrt_div Real.pi_pos.le]
  congr 1
  field_simp [(Real.sqrt_pos.2 hε).ne']

private theorem sqrt_mul_halfPowerLaplace_shifted :
    Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ) * halfPowerLaplace ((ε : ℂ) + 2 * I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hden : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  let K (ε : ℝ) := (((Real.pi : ℂ) / ((ε : ℂ) + 2 * I)) ^ (1 / 2 : ℂ))
  have hK : ContinuousAt K 0 := by
    have harg : ContinuousAt (fun ε : ℝ ↦ (Real.pi : ℂ) / ((ε : ℂ) + 2 * I)) 0 := by
      exact continuousAt_const.div (continuous_ofReal.continuousAt.add continuousAt_const)
        (by simp)
    have hmem : (Real.pi : ℂ) / ((0 : ℝ) + 2 * I) ∈ Complex.slitPlane := by
      apply (Complex.mem_slitPlane_iff).mpr
      right
      simp [Complex.div_im, Complex.normSq_mul, Real.pi_ne_zero]
    have hp : ContinuousAt (fun s : ℂ ↦ s ^ (1 / 2 : ℂ))
        ((Real.pi : ℂ) / ((0 : ℝ) + 2 * I)) := continuousAt_cpow_const hmem
    exact ContinuousAt.comp (f := fun ε : ℝ ↦ (Real.pi : ℂ) / ((ε : ℂ) + 2 * I)) hp harg
  have hzero : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
    simpa only [ContinuousAt, Real.sqrt_zero, Complex.ofReal_zero] using h.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply Tendsto.congr' (f₁ := fun ε : ℝ ↦ (Real.sqrt ε : ℂ) * K ε)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    rw [halfPowerLaplace_eq (by simpa using hε₀)]
  · simpa only [zero_mul] using hzero.mul hK.continuousWithinAt

private theorem inv_sqrt_eq_rpow {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg ht]

private theorem integrableOn_harmonic_remainder {f : ℝ → ℝ} (hf : Continuous f)
    {a b C : ℝ}
    (h : ∀ t ≥ 1, |Real.sqrt t * f t - (a * Real.cos t + b * Real.sin t)| ≤ C / t) :
    IntegrableOn (fun t : ℝ ↦ f t - (a * Real.cos t + b * Real.sin t) / Real.sqrt t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  have hbound (t : ℝ) : |a * Real.cos t + b * Real.sin t| ≤ |a| + |b| := by
    calc
      _ ≤ |a * Real.cos t| + |b * Real.sin t| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have hmeas : Measurable (fun t : ℝ ↦ (a * Real.cos t + b * Real.sin t) / Real.sqrt t) :=
    (show Continuous (fun t : ℝ ↦ a * Real.cos t + b * Real.sin t) by fun_prop).measurable.div
      Real.continuous_sqrt.measurable
  constructor
  · apply (hf.intervalIntegrable 0 1).1.sub
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)).1.const_mul (|a| + |b|)
    refine hi.mono' hmeas.aestronglyMeasurable (eventually_of_mem (ae_restrict_mem measurableSet_Ioc) fun t ht ↦ ?_)
    have ht₀ : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg t), div_eq_mul_inv,
      inv_sqrt_eq_rpow ht₀.le]
    exact mul_le_mul_of_nonneg_right (hbound t) (Real.rpow_nonneg ht₀.le _)
  · have hi := (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := 1)
      (by norm_num) one_pos).const_mul C
    refine hi.mono' (hf.measurable.sub hmeas).aestronglyMeasurable (eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun t ht ↦ ?_)
    have ht₁ : 1 < t := ht
    have ht₀ := zero_lt_one.trans ht₁
    have hs := Real.sqrt_pos.2 ht₀
    rw [Real.norm_eq_abs, ← mul_div_cancel_left₀ (f t) hs.ne', ← sub_div, abs_div,
      abs_of_pos hs]
    refine (div_le_div_of_nonneg_right (h t ht₁.le) hs.le).trans_eq ?_
    rw [div_eq_mul_inv (C / t), div_eq_mul_inv C, inv_sqrt_eq_rpow ht₀.le, mul_assoc,
      ← Real.rpow_neg_one, ← Real.rpow_add ht₀]
    congr 2
    norm_num


private theorem norm_exp_kernel_le_one {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ} (ht : t ∈ Ioi 0) :
    ‖Complex.exp (-s * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (show 0 < t from ht).le

private theorem integrableOn_laplace_kernel {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  have he : Continuous (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) := by fun_prop
  refine hf.norm.mono' (he.aestronglyMeasurable.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
    hf.aestronglyMeasurable)) (eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_exp_kernel_le_one hs ht)

private theorem tendsto_sqrt_mul_realLaplace_remainder {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ) * realLaplace f ((ε : ℂ) + I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun ε : ℝ ↦ Real.sqrt ε * (∫ t : ℝ in Ioi 0, ‖f t‖)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    have h : ‖realLaplace f ((ε : ℂ) + I)‖ ≤ (∫ t : ℝ in Ioi 0, ‖f t‖) :=
      norm_integral_le_of_norm_le hf.norm (eventually_of_mem (ae_restrict_mem measurableSet_Ioi) fun t ht ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_exp_kernel_le_one (s := (ε : ℂ) + I) (by simpa using hε₀.le) ht))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε)]
    exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg ε)
  · have h : ContinuousAt (fun ε : ℝ ↦ Real.sqrt ε * (∫ t : ℝ in Ioi 0, ‖f t‖)) 0 :=
      Real.continuous_sqrt.continuousAt.mul continuousAt_const
    simpa only [Real.sqrt_zero, zero_mul] using h.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private theorem harmonic_exp_identity (a b ε t : ℝ) :
    Complex.exp (-((ε : ℂ) + I) * (t : ℂ)) *
        ((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) =
      ((a : ℂ) - (b : ℂ) * I) / 2 * Complex.exp (-(ε : ℂ) * (t : ℂ)) +
      ((a : ℂ) + (b : ℂ) * I) / 2 * Complex.exp (-((ε : ℂ) + 2 * I) * (t : ℂ)) := by
  have hcoeff : ((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) =
      ((a : ℂ) - (b : ℂ) * I) / 2 * Complex.exp ((t : ℂ) * I) +
      ((a : ℂ) + (b : ℂ) * I) / 2 * Complex.exp (-(t : ℂ) * I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
    ring_nf
    rw [show I ^ (2 : ℕ) = -1 by simp only [pow_two, Complex.I_mul_I]]
    ring
  rw [hcoeff, mul_add]
  conv_lhs =>
    pattern Complex.exp _ * (_ * Complex.exp _)
    rw [mul_left_comm, ← Complex.exp_add,
      show -((ε : ℂ) + I) * (t : ℂ) + (t : ℂ) * I = -(ε : ℂ) * (t : ℂ) by ring]
  conv_lhs =>
    pattern Complex.exp _ * (_ * Complex.exp _)
    rw [mul_left_comm, ← Complex.exp_add,
      show -((ε : ℂ) + I) * (t : ℂ) + (-(t : ℂ)) * I = -((ε : ℂ) + 2 * I) * (t : ℂ) by ring]

private theorem realLaplace_harmonic {f : ℝ → ℝ} {a b ε : ℝ}
    (hε : 0 < ε) (hf : IntegrableOn (fun t : ℝ ↦
      f t - (a * Real.cos t + b * Real.sin t) / Real.sqrt t) (Ioi 0)) :
    realLaplace f ((ε : ℂ) + I) =
      ((a : ℂ) - (b : ℂ) * I) / 2 * halfPowerLaplace (ε : ℂ) +
      ((a : ℂ) + (b : ℂ) * I) / 2 * halfPowerLaplace ((ε : ℂ) + 2 * I) +
      realLaplace (fun t : ℝ ↦ f t - (a * Real.cos t + b * Real.sin t) / Real.sqrt t) ((ε : ℂ) + I) := by
  have h1 := (integrableOn_halfPowerLaplace_kernel (s := ε) (by simpa using hε)).const_mul
    (((a : ℂ) - (b : ℂ) * I) / 2)
  have h2 := (integrableOn_halfPowerLaplace_kernel (s := (ε : ℂ) + 2 * I)
    (by simpa using hε)).const_mul (((a : ℂ) + (b : ℂ) * I) / 2)
  have h3 := integrableOn_laplace_kernel hf (s := (ε : ℂ) + I) (by simpa using hε.le)
  unfold realLaplace halfPowerLaplace
  rw [← integral_const_mul, ← integral_const_mul]
  calc
    _ = ∫ t : ℝ in Ioi 0,
          ((a : ℂ) - (b : ℂ) * I) / 2 * (cexp (-(ε : ℂ) * t) / (Real.sqrt t : ℂ)) +
          ((a : ℂ) + (b : ℂ) * I) / 2 * (cexp (-((ε : ℂ) + 2 * I) * t) / (Real.sqrt t : ℂ)) +
          cexp (-((ε : ℂ) + I) * t) * ((f t - (a * Real.cos t + b * Real.sin t) / Real.sqrt t : ℝ) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp only
        have hp : cexp (-((ε : ℂ) + I) * t) *
            (((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) / (Real.sqrt t : ℂ)) =
            ((a : ℂ) - (b : ℂ) * I) / 2 * (cexp (-(ε : ℂ) * t) / (Real.sqrt t : ℂ)) +
            ((a : ℂ) + (b : ℂ) * I) / 2 * (cexp (-((ε : ℂ) + 2 * I) * t) / (Real.sqrt t : ℂ)) := by
          rw [← mul_div_assoc, harmonic_exp_identity a b ε t, add_div, mul_div_assoc, mul_div_assoc]
        rw [Complex.ofReal_sub, Complex.ofReal_div, mul_sub, hp]
        ring
    _ = _ := (integral_add (h1.add h2) h3).trans (congrArg (· + _) (integral_add h1 h2))

/-- The resonant Laplace transform recovers the leading cosine and sine coefficients. -/
theorem realLaplace_abel_limit_of_harmonic {f : ℝ → ℝ} (hf : Continuous f)
    {a b C : ℝ}
    (h : ∀ t ≥ 1, |Real.sqrt t * f t - (a * Real.cos t + b * Real.sin t)| ≤ C / t) :
    Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ) * realLaplace f ((ε : ℂ) + I))
      (𝓝[>] (0 : ℝ)) (𝓝 (((a : ℂ) - (b : ℂ) * I) / 2 * (Real.sqrt Real.pi : ℂ))) := by
  let r (t : ℝ) := f t - (a * Real.cos t + b * Real.sin t) / Real.sqrt t
  have hr : IntegrableOn r (Ioi 0) := integrableOn_harmonic_remainder hf h
  have hzero := tendsto_sqrt_mul_realLaplace_remainder hr
  have hshift := sqrt_mul_halfPowerLaplace_shifted
  have hc : Tendsto (fun _ : ℝ ↦ ((a : ℂ) - (b : ℂ) * I) / 2 * (Real.sqrt Real.pi : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((a : ℂ) - (b : ℂ) * I) / 2 * (Real.sqrt Real.pi : ℂ))) :=
    tendsto_const_nhds
  have htotal := (hc.add (hshift.const_mul (((a : ℂ) + (b : ℂ) * I) / 2))).add hzero
  simp only [mul_zero, add_zero] at htotal
  refine htotal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  rw [realLaplace_harmonic hε₀ hr, mul_add, mul_add,
    mul_left_comm (↑(Real.sqrt ε)) (((a : ℂ) - (b : ℂ) * I) / 2),
    sqrt_mul_halfPowerLaplace_real hε₀]
  ring


private theorem complex_half_limit_value {w : ℂ} (hRe : 0 ≤ w.re)
    (h : 2 * I * w ^ (2 : ℕ) = 1) :
    w.re = 1 / 2 ∧ w.im = -(1 / 2) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  norm_num [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  have hprod : w.re * w.im = -(1 / 4) := by nlinarith only [hr]
  have hsq : w.re ^ 2 = w.im ^ 2 := by nlinarith only [hi]
  have hp : 0 < w.re := by
    refine lt_of_le_of_ne hRe (Ne.symm ?_)
    intro he
    rw [he, zero_mul] at hprod
    norm_num at hprod
  have hn : w.im < 0 := by
    by_contra! he
    nlinarith only [mul_nonneg hp.le he, hprod]
  have hneg : w.im = -w.re := by
    have he : (w.re - w.im) * (w.re + w.im) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp he with hzero | hzero
    · linarith only [hzero, hp, hn]
    · linarith only [hzero]
  rw [hneg] at hprod
  have he : w.re = (1 / 2 : ℝ) := (sq_eq_sq₀ hp.le (by norm_num)).mp (by nlinarith only [hprod])
  exact ⟨he, hneg.trans (congrArg Neg.neg he)⟩

/-- The harmonic coefficients are uniquely determined by the square of the Laplace transform
and positivity of its real part on the resonant ray. -/
theorem harmonic_coefficients_of_laplace_square {f : ℝ → ℝ} (hf : Continuous f) {a b C : ℝ}
    (h : ∀ t ≥ 1, |Real.sqrt t * f t - (a * Real.cos t + b * Real.sin t)| ≤ C / t)
    (hSq : ∀ ε > (0 : ℝ),
      (((ε : ℂ) + I) ^ (2 : ℕ) + 1) * realLaplace f ((ε : ℂ) + I) ^ (2 : ℕ) = 1)
    (hRe : ∀ ε > (0 : ℝ), 0 ≤ (realLaplace f ((ε : ℂ) + I)).re) :
    a = 1 / Real.sqrt Real.pi ∧ b = 1 / Real.sqrt Real.pi := by
  let G (ε : ℝ) := (Real.sqrt ε : ℂ) * realLaplace f ((ε : ℂ) + I)
  let w := ((a : ℂ) - (b : ℂ) * I) / 2 * (Real.sqrt Real.pi : ℂ)
  have hG : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 w) := realLaplace_abel_limit_of_harmonic hf h
  have hpos : 0 ≤ w.re := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (Complex.continuous_re.continuousAt.tendsto.comp hG)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    change 0 ≤ (G ε).re
    unfold G
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (hRe ε hε₀)
  have hTan : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + 2 * I) (𝓝[>] (0 : ℝ)) (𝓝 (2 * I)) := by
    have hh : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) + 2 * I) 0 :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    simpa only [Complex.ofReal_zero, zero_add] using hh.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hprod := hTan.mul (hG.pow 2)
  have hProdOne : (fun ε : ℝ ↦ ((ε : ℂ) + 2 * I) * (G ε) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε₀ : 0 < ε := hε
    have hs : ((Real.sqrt ε : ℝ) : ℂ) ^ (2 : ℕ) = (ε : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hε₀.le]
    have he : ((ε : ℂ) + 2 * I) * (ε : ℂ) = ((ε : ℂ) + I) ^ (2 : ℕ) + 1 := by
      ring_nf
      rw [show I ^ (2 : ℕ) = -1 by simp only [pow_two, Complex.I_mul_I]]
      ring
    change ((ε : ℂ) + 2 * I) * (G ε) ^ 2 = 1
    unfold G
    rw [mul_pow, hs, ← mul_assoc, he]
    exact hSq ε hε₀
  have hw := tendsto_nhds_unique_of_eventuallyEq hprod tendsto_const_nhds hProdOne
  obtain ⟨ha, hb⟩ := complex_half_limit_value hpos hw
  have hw' : w = ((a * Real.sqrt Real.pi / 2 : ℝ) : ℂ) -
      ((b * Real.sqrt Real.pi / 2 : ℝ) : ℂ) * I := by
    unfold w
    push_cast
    ring
  rw [hw'] at ha hb
  simp [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im] at ha hb
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  constructor <;> apply (eq_div_iff hp.ne').2 <;> linarith only [ha, hb]

end Josephson

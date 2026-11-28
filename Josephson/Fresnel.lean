module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Half-line Fresnel integrals

Gaussian damping gives a family with known integrals. An integration by
parts bound is uniform in the nonnegative damping parameter, so its limit
also evaluates the undamped improper integral.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Interval Topology ComplexConjugate

namespace Josephson

private noncomputable def dampedCoeff (a : ℝ) : ℂ := -(a : ℂ) + I

private noncomputable def fresnelKernel (a x : ℝ) : ℂ :=
  Complex.exp (dampedCoeff a * (x : ℂ) ^ 2)

private theorem continuous_fresnelKernel (a : ℝ) : Continuous (fresnelKernel a) := by
  unfold fresnelKernel
  fun_prop

private theorem norm_dampedCoeff (a : ℝ) : 1 ≤ ‖dampedCoeff a‖ := by
  have h := Complex.abs_im_le_norm (dampedCoeff a)
  simpa [dampedCoeff] using h

private theorem norm_fresnelKernel {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ‖fresnelKernel a x‖ ≤ 1 := by
  rw [fresnelKernel, Complex.norm_exp, Real.exp_le_one_iff]
  have h : (dampedCoeff a * (x : ℂ) ^ 2).re = -a * x ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [dampedCoeff]
  rw [h]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg x)

private noncomputable def tailFactor (a : ℝ) : ℂ := (2 * dampedCoeff a)⁻¹

private theorem norm_tailFactor (a : ℝ) : ‖tailFactor a‖ ≤ 1 / 2 := by
  rw [tailFactor, norm_inv, one_div]
  have h₂ : (2 : ℝ) ≤ ‖(2 : ℂ) * dampedCoeff a‖ := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_dampedCoeff a]
  exact (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) h₂) (by norm_num)).2 h₂

private theorem dampedCoeff_ne_zero (a : ℝ) : dampedCoeff a ≠ 0 := by
  intro h
  have h₁ := norm_dampedCoeff a
  rw [h, norm_zero] at h₁
  norm_num at h₁

private theorem hasDerivAt_fresnelKernel (a x : ℝ) :
    HasDerivAt (fresnelKernel a) (2 * dampedCoeff a * (x : ℂ) * fresnelKernel a x) x := by
  convert ((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2 |>.const_mul (dampedCoeff a)).cexp using 1
  · rfl
  · simp only [fresnelKernel, Pi.pow_apply, Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring

private theorem hasDerivAt_fresnelPrimitive (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ tailFactor a * ((t : ℂ)⁻¹ * fresnelKernel a t))
      (fresnelKernel a x - tailFactor a * ((x : ℂ) ^ 2)⁻¹ * fresnelKernel a x) x := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd := (Complex.ofRealCLM.hasDerivAt (x := x)).inv hn
  convert (hd.mul (hasDerivAt_fresnelKernel a x)).const_mul (tailFactor a) using 1
  · rfl
  · unfold tailFactor
    simp only [Pi.inv_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, neg_div]
    field_simp [dampedCoeff_ne_zero a, hn]
    ring

private theorem integral_inv_square {R T : ℝ} (hR : 0 < R) (hRT : R ≤ T) :
    (∫ x in R..T, (x ^ 2)⁻¹) = R⁻¹ - T⁻¹ := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) [[R, T]] := by
    rw [uIcc_of_le hRT]
    exact (continuous_id.pow 2).continuousOn.inv₀ fun x hx ↦
      pow_ne_zero 2 (hR.trans_le hx.1).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ -x⁻¹) (f' := fun x : ℝ ↦ (x ^ 2)⁻¹)
    (fun x hx ↦ by
      rw [uIcc_of_le hRT] at hx
      have hh := ((hasDerivAt_id x).inv (hR.trans_le hx.1).ne').neg
      convert hh using 1
      · rfl
      · simp only [id_eq, neg_div, one_div, neg_neg])
    hcont.intervalIntegrable
  linarith

private theorem norm_inv_ofReal_power {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖((x : ℂ) ^ n)⁻¹‖ = (x ^ n)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

private theorem norm_fresnelPrimitive {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    ‖tailFactor a * ((x : ℂ)⁻¹ * fresnelKernel a x)‖ ≤ (1 / 2) * x⁻¹ := by
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  calc
    _ ≤ ‖tailFactor a‖ * (x⁻¹ * 1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_fresnelKernel ha x) (by positivity)) (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (norm_tailFactor a) (by positivity)

private theorem norm_fresnelKernel_integral_le {a R T : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRT : R ≤ T) :
    ‖∫ x in R..T, fresnelKernel a x‖ ≤ 1 / R := by
  let F (x : ℝ) : ℂ := tailFactor a * ((x : ℂ)⁻¹ * fresnelKernel a x)
  let D (x : ℝ) : ℂ := tailFactor a * ((x : ℂ) ^ 2)⁻¹ * fresnelKernel a x
  have hx {x : ℝ} (h : x ∈ [[R,T]]) : 0 < x := by
    rw [uIcc_of_le hRT] at h
    exact hR.trans_le h.1
  have hDc : ContinuousOn D [[R,T]] := by
    unfold D
    exact (continuousOn_const.mul ((Complex.continuous_ofReal.pow 2).continuousOn.inv₀
      fun x h ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hx h).ne'))).mul
      (continuous_fresnelKernel a).continuousOn
  have hD : IntervalIntegrable D volume R T := hDc.intervalIntegrable
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (f' := fun x ↦ fresnelKernel a x - D x)
    (fun x h ↦ hasDerivAt_fresnelPrimitive a (hx h))
    (((continuous_fresnelKernel a).intervalIntegrable R T).sub hD)
  rw [intervalIntegral.integral_sub ((continuous_fresnelKernel a).intervalIntegrable R T) hD] at hF
  have hsplit : (∫ x in R..T, fresnelKernel a x) = F T - F R + ∫ x in R..T, D x := by
    rw [← hF]
    abel
  have hDnorm : ‖∫ x in R..T, D x‖ ≤ (1 / 2) * (R⁻¹ - T⁻¹) := by
    have hcomp : ContinuousOn (fun x : ℝ ↦ (1 / 2) * (x ^ 2)⁻¹) [[R,T]] :=
      continuousOn_const.mul ((continuous_id.pow 2).continuousOn.inv₀
        fun x h ↦ pow_ne_zero 2 (hx h).ne')
    have ht := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := D) (g := fun x : ℝ ↦ (1 / 2) * (x ^ 2)⁻¹)
       hRT (Eventually.of_forall fun x h ↦ by
        have hx₀ : 0 < x := hR.trans_le h.1.le
        unfold D
        rw [norm_mul, norm_mul, norm_inv_ofReal_power hx₀]
        exact (mul_le_of_le_one_right (by positivity) (norm_fresnelKernel ha x)).trans
          (mul_le_mul_of_nonneg_right (norm_tailFactor a) (by positivity)))
      hcomp.intervalIntegrable
    simpa only [intervalIntegral.integral_const_mul, integral_inv_square hR hRT] using ht
  rw [hsplit]
  calc
    _ ≤ ‖F T - F R‖ + ‖∫ x in R..T, D x‖ := norm_add_le _ _
    _ ≤ (‖F T‖ + ‖F R‖) + ‖∫ x in R..T, D x‖ :=
      add_le_add_left (norm_sub_le _ _) _
    _ ≤ ((1 / 2) * T⁻¹ + (1 / 2) * R⁻¹) + (1 / 2) * (R⁻¹ - T⁻¹) :=
      add_le_add (add_le_add (norm_fresnelPrimitive ha (hR.trans_le hRT))
        (norm_fresnelPrimitive ha hR)) hDnorm
    _ = _ := by ring

/-- A quantitative finite tail bound for the positive Fresnel phase. -/
theorem norm_fresnel_pos_interval_le {R T : ℝ} (hR : 0 < R) (hRT : R ≤ T) :
    ‖∫ x in R..T, Complex.exp (I * (x : ℂ) ^ 2)‖ ≤ 1 / R := by
  simpa only [fresnelKernel, dampedCoeff, Complex.ofReal_zero, neg_zero, zero_add] using
    norm_fresnelKernel_integral_le (a := 0) le_rfl hR hRT


private noncomputable def fresnelGaussian (a : ℝ) : ℂ :=
  ∫ x : ℝ in Ioi 0, fresnelKernel a x

private theorem fresnelKernel_eq_gaussian (a : ℝ) :
    fresnelKernel a = fun x : ℝ ↦ Complex.exp (-((a : ℂ) - I) * (x : ℂ) ^ 2) := by
  funext x
  unfold fresnelKernel dampedCoeff
  congr 1
  ring

private theorem integrable_fresnelKernel {a : ℝ} (ha : 0 < a) :
    Integrable (fresnelKernel a) := by
  rw [fresnelKernel_eq_gaussian]
  exact integrable_cexp_neg_mul_sq (b := (a : ℂ) - I) (by simpa using ha)

private theorem fresnelGaussian_eq {a : ℝ} (ha : 0 < a) :
    fresnelGaussian a = ((Real.pi : ℂ) / ((a : ℂ) - I)) ^ (1 / 2 : ℂ) / 2 := by
  rw [fresnelGaussian, fresnelKernel_eq_gaussian]
  exact integral_gaussian_complex_Ioi (b := (a : ℂ) - I) (by simpa using ha)

private theorem norm_fresnelGaussian_sub_interval {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖fresnelGaussian a - ∫ x in (0 : ℝ)..R, fresnelKernel a x‖ ≤ 1 / R := by
  have hi : IntegrableOn (fresnelKernel a) (Ioi R) := (integrable_fresnelKernel ha).integrableOn
  have h0 : IntegrableOn (fresnelKernel a) (Ioi 0) := (integrable_fresnelKernel ha).integrableOn
  have he := intervalIntegral.integral_Ioi_sub_Ioi h0 hR.le
  have hEq : (fresnelGaussian a - ∫ x in (0 : ℝ)..R, fresnelKernel a x) =
      ∫ x : ℝ in Ioi R, fresnelKernel a x := by unfold fresnelGaussian; rw [← he]; abel
  rw [hEq]
  exact le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi R hi tendsto_id).norm)
    ((eventually_ge_atTop R).mono fun T hRT ↦ norm_fresnelKernel_integral_le ha.le hR hRT)

private theorem pi_div_neg_I :
    (Real.pi : ℂ) / (-I) = (Real.pi : ℂ) * I := by
  have hh : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  apply (div_eq_iff hh).2
  rw [mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one]

private theorem positive_fresnel_constant :
    ((Real.pi : ℂ) / (-I)) ^ (1 / 2 : ℂ) / 2 =
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) := by
  rw [pi_div_neg_I, Complex.cpow_def_of_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero),
    Complex.log_ofReal_mul Real.pi_pos I_ne_zero, Complex.log_I]
  have he :
      (((Real.log Real.pi : ℝ) : ℂ) + (Real.pi : ℂ) / 2 * I) * (1 / 2 : ℂ) =
        ((Real.log Real.pi * (1 / 2) : ℝ) : ℂ) + (((Real.pi / 4 : ℝ) : ℂ) * I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos Real.pi_pos,
    ← Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_ofNat]
  push_cast
  ring

private theorem tendsto_fresnelGaussian :
    Tendsto fresnelGaussian (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I))) := by
  let Q (a : ℝ) := (Real.pi : ℂ) / ((a : ℂ) - I)
  have hQ : ContinuousAt Q 0 := by
    apply continuousAt_const.div (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
    change (0 : ℂ) - I ≠ 0
    simpa only [Complex.ofReal_zero, zero_sub, neg_ne_zero] using I_ne_zero
  have hQ0 : Q 0 = (Real.pi : ℂ) * I := by
    unfold Q
    rw [Complex.ofReal_zero, zero_sub, pi_div_neg_I]
  have hmem : Q 0 ∈ Complex.slitPlane := by
    rw [hQ0, Complex.mem_slitPlane_iff]
    right
    simp [Complex.mul_im]
  have hpow : ContinuousAt (fun a : ℝ ↦ Q a ^ (1 / 2 : ℂ)) 0 :=
    (continuousAt_cpow_const hmem).comp hQ
  have hc := (hpow.div_const 2).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hQeq : Q 0 ^ (1 / 2 : ℂ) / 2 =
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) := by
    simp only [Q, Complex.ofReal_zero, zero_sub]
    exact positive_fresnel_constant
  rw [hQeq] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (fresnelGaussian_eq ha).symm

/-- The positive half-line Fresnel integral and its quantitative tail. -/
theorem norm_fresnel_pos_sub_limit_le {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0 : ℝ)..R, Complex.exp (I * (x : ℂ) ^ 2)) -
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)‖ ≤ 1 / R := by
  let G (a : ℝ) := ∫ x in (0 : ℝ)..R, fresnelKernel a x
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      unfold Function.uncurry fresnelKernel dampedCoeff
      fun_prop) 0 R
  have hlim := tendsto_fresnelGaussian.sub
    (hG.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have h := le_of_tendsto hlim.norm (eventually_of_mem self_mem_nhdsWithin fun a ha ↦
    norm_fresnelGaussian_sub_interval ha hR)
  rw [norm_sub_rev] at h
  simpa only [G, fresnelKernel, dampedCoeff, Complex.ofReal_zero, neg_zero, zero_add] using h

/-- The half-line Fresnel integral with phase `+ix²`. -/
theorem tendsto_fresnel_pos :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Complex.exp (I * (x : ℂ) ^ 2)) atTop
      (𝓝 (((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (g := fun R : ℝ ↦ 1 / R) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ norm_fresnel_pos_sub_limit_le h)
    (by simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ))

private theorem intervalIntegral_fresnel_neg_eq (R T : ℝ) :
    (∫ x in R..T, Complex.exp (-I * (x : ℂ) ^ 2)) =
      conj (∫ x in R..T, Complex.exp (I * (x : ℂ) ^ 2)) := by
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  simp [← Complex.exp_conj]

/-- A quantitative finite tail bound for the negative Fresnel phase. -/
theorem norm_fresnel_neg_interval_le {R T : ℝ} (hR : 0 < R) (hRT : R ≤ T) :
    ‖∫ x in R..T, Complex.exp (-I * (x : ℂ) ^ 2)‖ ≤ 1 / R := by
  rw [intervalIntegral_fresnel_neg_eq, Complex.norm_conj]
  exact norm_fresnel_pos_interval_le hR hRT

private theorem conj_fresnel_limit :
    conj (((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)) =
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I) := by
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg,
    Complex.ofReal_neg, neg_mul]

/-- The negative half-line Fresnel integral and its quantitative tail. -/
theorem norm_fresnel_neg_sub_limit_le {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0 : ℝ)..R, Complex.exp (-I * (x : ℂ) ^ 2)) -
      ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I)‖ ≤ 1 / R := by
  rw [intervalIntegral_fresnel_neg_eq, ← conj_fresnel_limit, ← map_sub, Complex.norm_conj]
  exact norm_fresnel_pos_sub_limit_le hR

/-- The half-line Fresnel integral with phase `-ix²`. -/
theorem tendsto_fresnel_neg :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Complex.exp (-I * (x : ℂ) ^ 2)) atTop
      (𝓝 (((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I))) := by
  have h := Complex.conjCLE.continuous.continuousAt.tendsto.comp tendsto_fresnel_pos
  change Tendsto (fun R : ℝ ↦ conj (∫ x in (0 : ℝ)..R, Complex.exp (I * (x : ℂ) ^ 2))) atTop
    (𝓝 (conj (((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)))) at h
  rw [conj_fresnel_limit] at h
  exact h.congr' (Eventually.of_forall fun R ↦ (intervalIntegral_fresnel_neg_eq 0 R).symm)

end Josephson

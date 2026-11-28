module

public import Josephson.StationaryPhaseGlobal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! Integration by parts for complex oscillatory integrals with Lipschitz data. -/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

private theorem complex_ac_ae_differentiableAt {U : ℝ → ℂ} {a b : ℝ}
    (hU : AbsolutelyContinuousOnInterval U a b) :
    ∀ᵐ t ∂volume, t ∈ uIcc a b → DifferentiableAt ℝ U t := by
  have hre : AbsolutelyContinuousOnInterval (fun t ↦ (U t).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hU
  have him : AbsolutelyContinuousOnInterval (fun t ↦ (U t).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hU
  filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with t htRe htIm ht
  have h := ((htRe ht).hasDerivAt.ofReal_comp).add ((htIm ht).hasDerivAt.ofReal_comp.mul_const Complex.I)
  convert h.differentiableAt using 1
  exact funext (fun t ↦ (Complex.re_add_im (U t)).symm)

private theorem complex_ac_integral_eq_sub {U V : ℝ → ℂ} {a b : ℝ}
    (hU : AbsolutelyContinuousOnInterval U a b)
    (hV : ∀ᵐ t ∂volume.restrict (uIoc a b), HasDerivAt U (V t) t) :
    IntervalIntegrable V volume a b ∧ (∫ t in a..b, V t) = U b - U a := by
  let Ure : ℝ → ℝ := fun t ↦ (U t).re
  let Uim : ℝ → ℝ := fun t ↦ (U t).im
  have hre : AbsolutelyContinuousOnInterval Ure a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hU
  have him : AbsolutelyContinuousOnInterval Uim a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hU
  let R : ℝ → ℂ := fun t ↦ ((deriv Ure t : ℝ) : ℂ)
  let S : ℝ → ℂ := fun t ↦ ((deriv Uim t : ℝ) : ℂ)
  have hR : IntervalIntegrable R volume a b := intervalIntegrable_iff.mpr <|
    Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.mp hre.intervalIntegrable_deriv)
  have hS : IntervalIntegrable S volume a b := intervalIntegrable_iff.mpr <|
    Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.mp him.intervalIntegrable_deriv)
  have hSI : IntervalIntegrable (fun t ↦ S t * Complex.I) volume a b :=
    hS.mul_continuousOn continuousOn_const
  have hrep : V =ᵐ[volume.restrict (uIoc a b)] fun t ↦ R t + S t * Complex.I := by
    have hmem := ae_restrict_mem (μ := volume) (s := uIoc a b) measurableSet_uIoc
    filter_upwards [hV, ae_restrict_of_ae hre.ae_differentiableAt,
      ae_restrict_of_ae him.ae_differentiableAt, hmem] with t htV htRe htIm ht
    have hd := ((htRe (uIoc_subset_uIcc ht)).hasDerivAt.ofReal_comp).add
      ((htIm (uIoc_subset_uIcc ht)).hasDerivAt.ofReal_comp.mul_const Complex.I)
    have hd' : HasDerivAt U (R t + S t * Complex.I) t := by
      convert hd using 1
      exact funext (fun t ↦ (Complex.re_add_im (U t)).symm)
    exact htV.deriv.symm.trans hd'.deriv
  refine ⟨(hR.add hSI).congr_ae hrep.symm, ?_⟩
  have hr : (∫ t in a..b, R t) = (Ure b : ℂ) - (Ure a : ℂ) := by
    change (∫ t in a..b, Complex.ofRealCLM (deriv Ure t)) = _
    rw [Complex.ofRealCLM.intervalIntegral_comp_comm hre.intervalIntegrable_deriv,
      hre.integral_deriv_eq_sub, map_sub]
    rfl
  have hi : (∫ t in a..b, S t) = (Uim b : ℂ) - (Uim a : ℂ) := by
    change (∫ t in a..b, Complex.ofRealCLM (deriv Uim t)) = _
    rw [Complex.ofRealCLM.intervalIntegral_comp_comm him.intervalIntegrable_deriv,
      him.integral_deriv_eq_sub, map_sub]
    rfl
  rw [integral_congr_ae_restrict hrep, integral_add hR hSI, intervalIntegral.integral_mul_const, hr, hi]
  change ((U b).re : ℂ) - ((U a).re : ℂ) +
    (((U b).im : ℂ) - ((U a).im : ℂ)) * Complex.I = _
  rw [show ((U b).re : ℂ) - ((U a).re : ℂ) +
      (((U b).im : ℂ) - ((U a).im : ℂ)) * Complex.I =
      (((U b).re : ℂ) + ((U b).im : ℂ) * Complex.I) -
      (((U a).re : ℂ) + ((U a).im : ℂ) * Complex.I) by ring,
    Complex.re_add_im, Complex.re_add_im]

private theorem lipschitzOnWith_inv_of_lower_norm {D : ℝ → ℂ} {K : ℝ≥0} {s : Set ℝ}
    {η : ℝ} (hD : LipschitzOnWith K D s) (hη : 0 < η) (hmin : ∀ t ∈ s, η ≤ ‖D t‖) :
    LipschitzOnWith ⟨(K : ℝ) / η ^ 2, by positivity⟩ (fun t ↦ (D t)⁻¹) s := by
  refine LipschitzOnWith.of_dist_le_mul (fun t ht u hu ↦ ?_)
  have ht₀ := hη.trans_le (hmin t ht)
  have hu₀ := hη.trans_le (hmin u hu)
  have htu : η ^ 2 ≤ ‖D t‖ * ‖D u‖ := by
    rw [pow_two]
    exact mul_le_mul (hmin t ht) (hmin u hu) hη.le ht₀.le
  change dist (D t)⁻¹ (D u)⁻¹ ≤ ((K : ℝ) / η ^ 2) * dist t u
  rw [dist_eq_norm, inv_sub_inv (norm_pos_iff.mp ht₀) (norm_pos_iff.mp hu₀),
    norm_div, norm_mul, ← dist_eq_norm, dist_comm (D u) (D t)]
  calc
    _ ≤ (K * dist t u) / η ^ 2 :=
      div_le_div₀ (by positivity) (hD.dist_le_mul t ht u hu) (by positivity) htu
    _ = _ := by ring

private theorem phase_integration_parts {P F : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    {LF LA : ℝ≥0} (hab : a ≤ b) (hP : ∀ t, HasDerivAt P (F t) t)
    (hF : LipschitzOnWith LF F (Icc a b)) (hA : LipschitzOnWith LA A (Icc a b))
    (hF₀ : ∀ t ∈ Icc a b, F t ≠ 0) (z : ℝ) :
    let E : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))
    let W : ℝ → ℂ := fun t ↦ A t / (Complex.I * (F t : ℂ))
    let W₁ : ℝ → ℂ := fun t ↦ deriv A t / (Complex.I * (F t : ℂ)) -
      A t * ((deriv F t : ℝ) : ℂ) / (Complex.I * (F t : ℂ) ^ 2)
    IntervalIntegrable (fun t ↦ W₁ t * E t) volume a b ∧
      (z : ℂ) * (∫ t in a..b, A t * E t) = W b * E b - W a * E a -
        (∫ t in a..b, W₁ t * E t) := by
  intro E W W₁
  let D : ℝ → ℂ := fun t ↦ Complex.I * (F t : ℂ)
  have hD₀ (t : ℝ) (ht : t ∈ Icc a b) : D t ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hF₀ t ht))
  have hD : LipschitzOnWith LF D (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul (fun t ht u hu ↦ ?_)
    change dist (Complex.I * (F t : ℂ)) (Complex.I * (F u : ℂ)) ≤ _
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, ← dist_eq_norm]
    exact hF.dist_le_mul t ht u hu
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hD.continuousOn.norm
  have hDi := lipschitzOnWith_inv_of_lower_norm hD (norm_pos_iff.mpr (hD₀ t₀ ht₀)) hmin
  rw [← uIcc_of_le hab] at hF hA hDi
  have hFac := hF.absolutelyContinuousOnInterval
  have hAac := hA.absolutelyContinuousOnInterval
  have hWac : AbsolutelyContinuousOnInterval W a b := by
    change AbsolutelyContinuousOnInterval (fun t ↦ A t / D t) a b
    simpa only [div_eq_mul_inv, smul_eq_mul] using
      (hAac.fun_smul hDi.absolutelyContinuousOnInterval)
  have hEc : Continuous E := by
    have hPc : Continuous P := continuous_iff_continuousAt.mpr (fun t ↦ (hP t).continuousAt)
    unfold E
    fun_prop
  let E₁ : ℝ → ℂ := fun t ↦ E t * (Complex.I * ((z * F t : ℝ) : ℂ))
  have hE (t : ℝ) : HasDerivAt E (E₁ t) t :=
    ((((hP t).const_mul z).ofReal_comp).const_mul Complex.I).cexp
  have hE₁c : ContinuousOn E₁ (uIcc a b) :=
    hEc.continuousOn.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hFac.continuousOn)))
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hE₁c
  have hEac : AbsolutelyContinuousOnInterval E a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨max 0 B, le_max_left ..⟩)
    rw [uIcc_of_le hab]
    refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ ↦ (hE t).hasDerivWithinAt) (fun t ht ↦ ?_)
    exact (hB t (by rwa [uIcc_of_le hab])).trans (le_max_right ..)
  have hWEac : AbsolutelyContinuousOnInterval (fun t ↦ W t * E t) a b := by
    simpa only [smul_eq_mul] using hWac.fun_smul hEac
  have hscaled (t : ℝ) (ht : t ∈ Icc a b) : W t * E₁ t = (z : ℂ) * (A t * E t) := by
    change (A t / D t) * (E t * (Complex.I * ((z * F t : ℝ) : ℂ))) = _
    push_cast
    rw [show Complex.I * ((z : ℂ) * (F t : ℂ)) = (z : ℂ) * D t by unfold D; ring]
    field_simp [hD₀ t ht]
  let V : ℝ → ℂ := fun t ↦ (z : ℂ) * (A t * E t) + W₁ t * E t
  have hV : ∀ᵐ t ∂volume.restrict (uIoc a b), HasDerivAt (fun t ↦ W t * E t) (V t) t := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [complex_ac_ae_differentiableAt hAac, hFac.ae_differentiableAt] with t htA htF ht
    have htU := uIoc_subset_uIcc ht
    have htI := (uIcc_of_le hab) ▸ htU
    have hD' : HasDerivAt D (Complex.I * ((deriv F t : ℝ) : ℂ)) t :=
      ((htF htU).hasDerivAt.ofReal_comp).const_mul Complex.I
    have hW' : HasDerivAt W (W₁ t) t := by
      have hd := (htA htU).hasDerivAt.div hD' (hD₀ t htI)
      convert hd using 1
      have hFt := Complex.ofReal_ne_zero.mpr (hF₀ t htI)
      dsimp [W₁, D]
      field_simp [Complex.I_ne_zero, hFt]
    have hprod := hW'.mul (hE t)
    rw [hscaled t htI, add_comm] at hprod
    exact hprod
  obtain ⟨hVi, hFTC⟩ := complex_ac_integral_eq_sub hWEac hV
  have hMain : IntervalIntegrable (fun t ↦ (z : ℂ) * (A t * E t)) volume a b :=
    ((hAac.continuousOn.mul hEc.continuousOn).intervalIntegrable).const_mul _
  have hLast : IntervalIntegrable (fun t ↦ W₁ t * E t) volume a b := by
    convert hVi.sub hMain using 1
    funext t
    exact (add_sub_cancel_left _ _).symm
  refine ⟨hLast, ?_⟩
  change (∫ t in a..b, (z : ℂ) * (A t * E t) + W₁ t * E t) = _ at hFTC
  rw [integral_add hMain hLast, intervalIntegral.integral_const_mul] at hFTC
  exact eq_sub_of_add_eq hFTC

/-- Integration by parts on a nonstationary interval with Lipschitz derivative and amplitude. -/
theorem complex_integral_mul_exp_phase_by_parts_of_lipschitzOn
    {P F : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} {LF LA : ℝ≥0}
    (hab : a ≤ b) (hP : ∀ t, HasDerivAt P (F t) t) (hF : LipschitzOnWith LF F (Icc a b))
    (hA : LipschitzOnWith LA A (Icc a b)) (hF₀ : ∀ t ∈ Icc a b, F t ≠ 0) (z : ℝ) :
    (z : ℂ) * (∫ t in a..b, A t * Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))) =
      (A b / (Complex.I * (F b : ℂ))) * Complex.exp (Complex.I * ((z * P b : ℝ) : ℂ)) -
      (A a / (Complex.I * (F a : ℂ))) * Complex.exp (Complex.I * ((z * P a : ℝ) : ℂ)) -
      ∫ t in a..b, (deriv A t / (Complex.I * (F t : ℂ)) -
        A t * ((deriv F t : ℝ) : ℂ) / (Complex.I * (F t : ℂ) ^ 2)) *
        Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) :=
  (phase_integration_parts hab hP hF hA hF₀ z).2

/-- The quotient-derivative term in the Lipschitz phase identity is integrable. -/
theorem complex_intervalIntegrable_phase_by_parts_derivative_of_lipschitzOn
    {P F : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} {LF LA : ℝ≥0}
    (hab : a ≤ b) (hP : ∀ t, HasDerivAt P (F t) t) (hF : LipschitzOnWith LF F (Icc a b))
    (hA : LipschitzOnWith LA A (Icc a b)) (hF₀ : ∀ t ∈ Icc a b, F t ≠ 0) (z : ℝ) :
    IntervalIntegrable (fun t ↦ (deriv A t / (Complex.I * (F t : ℂ)) -
      A t * ((deriv F t : ℝ) : ℂ) / (Complex.I * (F t : ℂ) ^ 2)) *
      Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))) volume a b :=
  (phase_integration_parts hab hP hF hA hF₀ z).1

/-- Inverse-frequency decay under a Lipschitz phase derivative and amplitude. -/
theorem complex_nonstationary_phase_bound_of_lipschitzOn
    {P F : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} {LF LA : ℝ≥0}
    (hab : a ≤ b) (hP : ∀ t, HasDerivAt P (F t) t) (hF : LipschitzOnWith LF F (Icc a b))
    (hA : LipschitzOnWith LA A (Icc a b)) (hF₀ : ∀ t ∈ Icc a b, F t ≠ 0) :
    ∃ C ≥ 0, ∀ {z : ℝ}, 0 < z →
      ‖∫ t in a..b, A t * Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))‖ ≤ C / z := by
  let W : ℝ → ℂ := fun t ↦ A t / (Complex.I * (F t : ℂ))
  let W₁ : ℝ → ℂ := fun t ↦ deriv A t / (Complex.I * (F t : ℂ)) -
    A t * ((deriv F t : ℝ) : ℂ) / (Complex.I * (F t : ℂ) ^ 2)
  let C : ℝ := ‖W b‖ + ‖W a‖ + ∫ t in a..b, ‖W₁ t‖
  have hC : 0 ≤ C := by
    have h : 0 ≤ ∫ t in a..b, ‖W₁ t‖ := integral_nonneg hab (fun _ _ ↦ norm_nonneg _)
    unfold C
    positivity
  refine ⟨C, hC, fun {z} hz ↦ ?_⟩
  let E : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))
  have hE (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hIbP : (z : ℂ) * (∫ t in a..b, A t * E t) =
      W b * E b - W a * E a - ∫ t in a..b, W₁ t * E t :=
    (phase_integration_parts hab hP hF hA hF₀ z).2
  have hrem : ‖∫ t in a..b, W₁ t * E t‖ ≤ ∫ t in a..b, ‖W₁ t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    apply integral_congr
    intro t _
    change ‖W₁ t * E t‖ = ‖W₁ t‖
    rw [norm_mul, hE, mul_one]
  change ‖∫ t in a..b, A t * E t‖ ≤ C / z
  apply (le_div_iff₀ hz).mpr
  have hn := congrArg norm hIbP
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz] at hn
  rw [mul_comm _ z, hn]
  unfold C
  calc
    _ ≤ ‖W b * E b - W a * E a‖ + ‖∫ t in a..b, W₁ t * E t‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add ((norm_sub_le _ _).trans_eq (by simp only [norm_mul, hE, mul_one])) hrem

/-- A Lipschitz nonstationary interval vanishes at the stationary-phase scale. -/
theorem complex_nonstationary_phase_tendsto_of_lipschitzOn
    {P F : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ} {LF LA : ℝ≥0}
    (hab : a ≤ b) (hP : ∀ t, HasDerivAt P (F t) t) (hF : LipschitzOnWith LF F (Icc a b))
    (hA : LipschitzOnWith LA A (Icc a b)) (hF₀ : ∀ t ∈ Icc a b, F t ≠ 0) :
    Tendsto (scaledPhaseIntegral P A a b) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := complex_nonstationary_phase_bound_of_lipschitzOn hab hP hF hA hF₀
  apply squeeze_zero_norm' (a := fun z : ℝ ↦ C / √z)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hs := Real.sqrt_pos.mpr hz
    rw [scaledPhaseIntegral, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (hC hz) hs.le).trans_eq ?_
    field_simp [hs.ne', hz.ne']
    rw [Real.sq_sqrt hz.le, mul_comm]
  · simpa only [Function.comp_apply, ← div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C

end Josephson

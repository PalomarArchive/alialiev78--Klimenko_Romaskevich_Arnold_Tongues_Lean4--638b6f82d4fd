module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Nonstationary phase on a compact interval

Integration by parts with the quotient of the amplitude and the phase
derivative yields inverse-frequency decay whenever the derivative has no
zeros on the integration interval.
-/

@[expose] public section

open Filter Set intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- Inverse-frequency decay for phase and amplitude specified by their
derivatives on the integration interval. -/
theorem complex_nonstationary_phase_bound_of_derivatives
    {a b : ℝ} {φ φ₁ φ₂ : ℝ → ℝ} {A A₁ : ℝ → ℂ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ₁ t) (Icc a b) t)
    (hφ₁ : ∀ t ∈ Icc a b, HasDerivWithinAt φ₁ (φ₂ t) (Icc a b) t)
    (hA : ∀ t ∈ Icc a b, HasDerivWithinAt A (A₁ t) (Icc a b) t)
    (hφ₂c : ContinuousOn φ₂ (Icc a b)) (hA₁c : ContinuousOn A₁ (Icc a b))
    (hφ₀ : ∀ t ∈ Icc a b, φ₁ t ≠ 0) :
    ∃ C ≥ 0, ∀ {frequency : ℝ}, 0 < frequency →
      ‖∫ t in a..b, A t * Complex.exp (Complex.I * ((frequency * φ t : ℝ) : ℂ))‖ ≤ C / frequency := by
  let D : ℝ → ℂ := fun t ↦ Complex.I * (φ₁ t : ℂ)
  let D₁ : ℝ → ℂ := fun t ↦ Complex.I * (φ₂ t : ℂ)
  let W : ℝ → ℂ := fun t ↦ A t / D t
  let W₁ : ℝ → ℂ := fun t ↦ (A₁ t * D t - A t * D₁ t) / (D t) ^ 2
  have hD₀ (t : ℝ) (ht : t ∈ Icc a b) : D t ≠ 0 := by
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hφ₀ t ht))
  have hAc : ContinuousOn A (Icc a b) := fun t ht ↦ (hA t ht).continuousWithinAt
  have hD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt D (D₁ t) (Icc a b) t :=
    ((hφ₁ t ht).ofReal_comp).const_mul Complex.I
  have hDc : ContinuousOn D (Icc a b) := fun t ht ↦ (hD t ht).continuousWithinAt
  have hD₁c : ContinuousOn D₁ (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ₂c)
  have hW (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt W (W₁ t) (Icc a b) t :=
    (hA t ht).div (hD t ht) (hD₀ t ht)
  have hW₁c : ContinuousOn W₁ (Icc a b) :=
    ((hA₁c.mul hDc).sub (hAc.mul hD₁c)).div (hDc.pow 2)
      (fun t ht ↦ pow_ne_zero _ (hD₀ t ht))
  let C : ℝ := ‖W b‖ + ‖W a‖ + ∫ t in a..b, ‖W₁ t‖
  have hC : 0 ≤ C := by
    have h : 0 ≤ ∫ t in a..b, ‖W₁ t‖ :=
      intervalIntegral.integral_nonneg hab (fun t _ ↦ norm_nonneg _)
    unfold C
    positivity
  refine ⟨C, hC, ?_⟩
  intro frequency hfrequency
  let E : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((frequency * φ t : ℝ) : ℂ))
  let E₁ : ℝ → ℂ := fun t ↦ E t * (Complex.I * ((frequency * φ₁ t : ℝ) : ℂ))
  have hE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt E (E₁ t) (Icc a b) t :=
    ((((hφ t ht).const_mul frequency).ofReal_comp).const_mul Complex.I).cexp
  have hEc : ContinuousOn E (Icc a b) := fun t ht ↦ (hE t ht).continuousWithinAt
  have hφ₁c : ContinuousOn φ₁ (Icc a b) := fun t ht ↦ (hφ₁ t ht).continuousWithinAt
  have hE₁c : ContinuousOn E₁ (Icc a b) :=
    hEc.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hφ₁c)))
  have hnormE (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hIbP : (∫ t in a..b, W t * E₁ t) =
      W b * E b - W a * E a - ∫ t in a..b, W₁ t * E t := by
    refine integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt ?_ ?_
      (hW₁c.intervalIntegrable_of_Icc hab) (hE₁c.intervalIntegrable_of_Icc hab)
    · rw [uIcc_of_le hab]
      exact hW
    · rw [uIcc_of_le hab]
      exact hE
  have hscale : (frequency : ℂ) * (∫ t in a..b, A t * E t) = ∫ t in a..b, W t * E₁ t := by
    rw [← integral_const_mul]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    change (frequency : ℂ) * (A t * E t) =
      (A t / D t) * (E t * (Complex.I * ((frequency * φ₁ t : ℝ) : ℂ)))
    push_cast
    rw [show Complex.I * ((frequency : ℂ) * (φ₁ t : ℂ)) = (frequency : ℂ) * D t by
      unfold D
      ring]
    field_simp [hD₀ t ht]
  change ‖∫ t in a..b, A t * E t‖ ≤ C / frequency
  apply (le_div_iff₀ hfrequency).mpr
  have hleft := congrArg norm (hscale.trans hIbP)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hfrequency] at hleft
  rw [mul_comm _ frequency, hleft]
  have hbound :
      ‖∫ t in a..b, W₁ t * E t‖ ≤ ∫ t in a..b, ‖W₁ t‖ := by
    refine (norm_integral_le_integral_norm hab).trans_eq ?_
    apply integral_congr
    intro t _
    change ‖W₁ t * E t‖ = ‖W₁ t‖
    rw [norm_mul, hnormE, mul_one]
  unfold C
  calc
    _ ≤ ‖W b * E b - W a * E a‖ + ‖∫ t in a..b, W₁ t * E t‖ := norm_sub_le ..
    _ ≤ _ := by
      apply add_le_add _ hbound
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul, hnormE, hnormE, mul_one, mul_one])

/-- The standard compact-interval nonstationary phase estimate for a
twice continuously differentiable phase and once differentiable amplitude. -/
theorem complex_nonstationary_phase_bound {φ : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 1 A)
    (hφ₀ : ∀ t ∈ Icc a b, deriv φ t ≠ 0) :
    ∃ C ≥ 0, ∀ {frequency : ℝ}, 0 < frequency →
      ‖∫ t in a..b, A t * Complex.exp (Complex.I * ((frequency * φ t : ℝ) : ℂ))‖ ≤ C / frequency := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  exact complex_nonstationary_phase_bound_of_derivatives hab
    (fun t _ ↦ (hφ.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ (hφ₁.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ (hA.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt)
    hφ₁.continuous_deriv_one.continuousOn hA.continuous_deriv_one.continuousOn hφ₀

/-- Nonstationary phase requires smoothness only on the interval of integration. -/
theorem complex_nonstationary_phase_bound_on {φ : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Icc a b)) (hA : ContDiffOn ℝ 1 A (Icc a b))
    (hφ₀ : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t ≠ 0) :
    ∃ C ≥ 0, ∀ {frequency : ℝ}, 0 < frequency →
      ‖∫ t in a..b, A t * Complex.exp (Complex.I * ((frequency * φ t : ℝ) : ℂ))‖ ≤ C / frequency := by
  have hUnique := uniqueDiffOn_Icc hab
  have hφ₁ : ContDiffOn ℝ 1 (derivWithin φ (Icc a b)) (Icc a b) :=
    hφ.derivWithin hUnique (by norm_num)
  exact complex_nonstationary_phase_bound_of_derivatives hab.le
    (fun t ht ↦ (hφ.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    (fun t ht ↦ (hφ₁.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    (fun t ht ↦ (hA.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    (hφ₁.continuousOn_derivWithin hUnique le_rfl)
    (hA.continuousOn_derivWithin hUnique le_rfl) hφ₀

private theorem tendsto_sqrt_smul_of_inverse_bound {F : ℝ → ℂ} {C : ℝ}
    (hC : ∀ {frequency : ℝ}, 0 < frequency → ‖F frequency‖ ≤ C / frequency) :
    Tendsto (fun frequency : ℝ ↦ √frequency • F frequency) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun frequency : ℝ ↦ C / √frequency)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with frequency hfrequency
    have hs := Real.sqrt_pos.mpr hfrequency
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (hC hfrequency) hs.le).trans_eq ?_
    field_simp [hs.ne', hfrequency.ne']
    rw [Real.sq_sqrt hfrequency.le]
    exact mul_comm _ _
  · simpa only [Function.comp_apply, ← div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C

/-- A nonstationary interval contributes zero at the inverse square-root
scale used in stationary phase. -/
theorem complex_nonstationary_phase_tendsto {φ : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hφ : ContDiff ℝ 2 φ) (hA : ContDiff ℝ 1 A)
    (hφ₀ : ∀ t ∈ Icc a b, deriv φ t ≠ 0) :
    Tendsto (fun frequency : ℝ ↦ √frequency •
      (∫ t in a..b, A t * Complex.exp (Complex.I * ((frequency * φ t : ℝ) : ℂ)))) atTop (𝓝 0) := by
  obtain ⟨_, _, hC⟩ := complex_nonstationary_phase_bound hab hφ hA hφ₀
  exact tendsto_sqrt_smul_of_inverse_bound hC

/-- The square-root-scaled limit with smoothness restricted to the interval. -/
theorem complex_nonstationary_phase_tendsto_on {φ : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Icc a b)) (hA : ContDiffOn ℝ 1 A (Icc a b))
    (hφ₀ : ∀ t ∈ Icc a b, derivWithin φ (Icc a b) t ≠ 0) :
    Tendsto (fun frequency : ℝ ↦ √frequency •
      (∫ t in a..b, A t * Complex.exp (Complex.I * ((frequency * φ t : ℝ) : ℂ)))) atTop (𝓝 0) := by
  obtain ⟨_, _, hC⟩ := complex_nonstationary_phase_bound_on hab hφ hA hφ₀
  exact tendsto_sqrt_smul_of_inverse_bound hC

end Josephson

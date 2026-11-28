module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Josephson.LipschitzPhaseIntegration
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Uniform inverse-frequency bounds outside a linearly nondegenerate stationary point. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

namespace Josephson

private theorem inverse_square_integrable {u d : ℝ} (hu : 0 < u) (hud : u ≤ d) :
    IntervalIntegrable (fun x : ℝ ↦ (x ^ 2)⁻¹) volume u d := by
  apply ContinuousOn.intervalIntegrable_of_Icc hud
  exact (continuous_id.pow 2).continuousOn.inv₀
    (fun x hx ↦ pow_ne_zero 2 (hu.trans_le hx.1).ne')

private theorem integral_inverse_square_le {u d : ℝ} (hu : 0 < u) (hud : u ≤ d) :
    (∫ x in u..d, (x ^ 2)⁻¹) ≤ u⁻¹ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ -x⁻¹) (f' := fun x : ℝ ↦ (x ^ 2)⁻¹) (a := u) (b := d)
    (by
      rw [uIcc_of_le hud]
      intro x hx
      simpa only [Pi.neg_def, neg_neg] using (hasDerivAt_inv (hu.trans_le hx.1).ne').neg)
    (inverse_square_integrable hu hud)
  rw [h]
  linarith only [inv_nonneg.mpr (hu.trans_le hud).le]

/-- The oscillatory tail beyond `u > 0` is bounded by `C / (z * u)` when the phase
derivative grows at least linearly. The same constant works for every `u` and `z`. -/
theorem exists_stationaryLinearTail_bound
    {P F : ℝ → ℝ} {A : ℝ → ℂ} {d m : ℝ} {L₁ L₂ : ℝ≥0}
    (hd : 0 < d) (hm : 0 < m) (hP : ∀ x, HasDerivAt P (F x) x)
    (hF : LipschitzOnWith L₁ F (Icc 0 d))
    (hA : LipschitzOnWith L₂ A (Icc 0 d))
    (hlower : ∀ x ∈ Icc 0 d, m * x ≤ |F x|) :
    ∃ C > 0, ∀ u ∈ Ioc 0 d, ∀ z > 0,
      ‖∫ x in u..d, A x * Complex.exp (Complex.I * ((z * P x : ℝ) : ℂ))‖ ≤ C / (z * u) := by
  let M : ℝ := 1 + ‖A 0‖ + L₂ * d
  let B : ℝ := L₂ * d / m + M * L₁ / m ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAbound (x : ℝ) (hx : x ∈ Icc 0 d) : ‖A x‖ ≤ M := by
    have h := hA.dist_le_mul x hx 0 (left_mem_Icc.mpr hd.le)
    rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at h
    calc
      ‖A x‖ = ‖(A x - A 0) + A 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖A x - A 0‖ + ‖A 0‖ := norm_add_le _ _
      _ ≤ (L₂ : ℝ) * d + ‖A 0‖ :=
        add_le_add (h.trans (mul_le_mul_of_nonneg_left hx.2 L₂.coe_nonneg)) le_rfl
      _ ≤ M := by dsimp [M]; linarith
  refine ⟨2 * M / m + B, by positivity, ?_⟩
  intro u hu z hz
  let E : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((z * P x : ℝ) : ℂ))
  let W : ℝ → ℂ := fun x ↦ A x / (Complex.I * (F x : ℂ))
  let Q : ℝ → ℂ := fun x ↦ deriv A x / (Complex.I * (F x : ℂ)) -
    A x * ((deriv F x : ℝ) : ℂ) / (Complex.I * (F x : ℂ) ^ 2)
  have hE (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hEnd (x : ℝ) (hx : x ∈ Icc u d) : ‖W x * E x‖ ≤ M / (m * u) := by
    have hxd : x ∈ Icc 0 d := ⟨hu.1.le.trans hx.1, hx.2⟩
    have hpos : 0 < m * u := mul_pos hm hu.1
    have hden : m * u ≤ |F x| :=
      (mul_le_mul_of_nonneg_left hx.1 hm.le).trans (hlower x hxd)
    simp only [W, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      hE, mul_one, one_mul]
    exact (div_le_div_of_nonneg_right (hAbound x hxd) (hpos.trans_le hden).le).trans
      (div_le_div_of_nonneg_left hM.le hpos hden)
  have hQ (x : ℝ) (hx : x ∈ Ioo u d) : ‖Q x * E x‖ ≤ B * (x ^ 2)⁻¹ := by
    have hx₀ : 0 < x := hu.1.trans hx.1
    have hxd : x ∈ Icc 0 d := ⟨hx₀.le, hx.2.le⟩
    have hnhds := Icc_mem_nhds hx₀ hx.2
    have hda := norm_deriv_le_of_lipschitzOn hnhds hA
    have hdf : |deriv F x| ≤ L₁ := by
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn hnhds hF
    have hpos : 0 < m * x := mul_pos hm hx₀
    have hden := hlower x hxd
    have hdenpos : 0 < |F x| := hpos.trans_le hden
    have h₁ : ‖deriv A x‖ / |F x| ≤ (L₂ : ℝ) / (m * x) :=
      (div_le_div_of_nonneg_right hda hdenpos.le).trans
        (div_le_div_of_nonneg_left L₂.coe_nonneg hpos hden)
    have h₂ : ‖A x‖ * |deriv F x| / |F x| ^ 2 ≤ M * L₁ / (m * x) ^ 2 := by
      apply (div_le_div_of_nonneg_right _ (sq_nonneg (|F x|))).trans
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hpos.le hden 2)
      · exact mul_le_mul (hAbound x hxd) hdf (abs_nonneg _) hM.le
    rw [norm_mul, hE, mul_one]
    apply (norm_sub_le ..).trans
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      one_mul]
    calc
      _ ≤ (L₂ : ℝ) / (m * x) + M * L₁ / (m * x) ^ 2 := add_le_add h₁ h₂
      _ = (L₂ * x / m + M * L₁ / m ^ 2) * (x ^ 2)⁻¹ := by
        field_simp [hm.ne', hx₀.ne']
      _ ≤ B * (x ^ 2)⁻¹ := by
        unfold B
        gcongr
        exact hx.2.le
  have hInt : ‖∫ x in u..d, Q x * E x‖ ≤ B / u := by
    calc
      _ ≤ ∫ x in u..d, B * (x ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        apply MeasureTheory.norm_integral_le_of_norm_le
        · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ((inverse_square_integrable hu.1 hu.2).const_mul B).1
        · exact (ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ hQ x hx)
      _ ≤ B / u := by
        rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (integral_inverse_square_le hu.1 hu.2) hB
  have hsubset : Icc u d ⊆ Icc 0 d := Icc_subset_Icc_left hu.1.le
  have hF₀ (x : ℝ) (hx : x ∈ Icc u d) : F x ≠ 0 :=
    abs_pos.mp ((mul_pos hm (hu.1.trans_le hx.1)).trans_le (hlower x (hsubset hx)))
  have hidentity : (z : ℂ) * (∫ x in u..d, A x * E x) =
      W d * E d - W u * E u - ∫ x in u..d, Q x * E x :=
    complex_integral_mul_exp_phase_by_parts_of_lipschitzOn hu.2 hP
      (hF.mono hsubset) (hA.mono hsubset) hF₀ z
  change ‖∫ x in u..d, A x * E x‖ ≤ (2 * M / m + B) / (z * u)
  rw [mul_comm z u, ← div_div, le_div_iff₀ hz, mul_comm _ z, ← abs_of_pos hz, ← Real.norm_eq_abs,
    ← Complex.norm_real, ← norm_mul, hidentity]
  calc
    _ ≤ ‖W d * E d - W u * E u‖ + ‖∫ x in u..d, Q x * E x‖ := norm_sub_le _ _
    _ ≤ M / (m * u) + M / (m * u) + B / u := by
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hInt
      · exact hEnd d ⟨hu.2, le_rfl⟩
      · exact hEnd u ⟨le_rfl, hu.2⟩
    _ = (2 * M / m + B) / u := by ring

end Josephson

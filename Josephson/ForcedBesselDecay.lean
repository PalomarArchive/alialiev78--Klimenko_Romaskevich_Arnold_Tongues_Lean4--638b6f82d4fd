module

public import Josephson.CorrectedBesselEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! Uniform decay of the generalized Bessel integral under quantitative transversality. -/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Interval NNReal

namespace Josephson

private theorem transverse_cosine_integral_bound {g : ℝ → ℝ} {L : ℝ≥0} {p z : ℝ}
    (hg : LipschitzWith L g) (hz : 0 < z) (hp : |p| ≤ √z) :
    |∫ t in (0 : ℝ)..period, cos (p * t + z * responsePrimitive g t)| ≤
      2 / √z + (3 * (1 + (L : ℝ))) * (∫ t in (0 : ℝ)..period, forcingPeakKernel g z t) := by
  let θ : ℝ → ℝ := fun t ↦ p * t + z * responsePrimitive g t
  let d : ℝ → ℝ := fun t ↦ p + z * g t
  let R : ℝ → ℝ := fun t ↦ rationalWeight z (d t)
  let F : ℝ → ℝ := fun t ↦ sin (θ t)
  let V : ℝ → ℝ := fun t ↦ z / ((d t) ^ 2 + z)
  let K := forcingPeakKernel g z
  have hRac : AbsolutelyContinuousOnInterval R 0 period :=
    ((rationalWeight_lipschitz hz).comp (affine_lipschitz hg p hz.le)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hd : Continuous d := continuous_const.add (continuous_const.mul hg.continuous)
  have hθ (t : ℝ) : HasDerivAt θ (d t) t := by
    convert (((hasDerivAt_id t).const_mul p).add
      ((responsePrimitive_deriv hg.continuous t).const_mul z)) using 1
    · rfl
    · simp [d]
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt
  have hF (t : ℝ) : HasDerivAt F (cos (θ t) * d t) t := (hθ t).sin
  have hFac : AbsolutelyContinuousOnInterval F 0 period := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_cos.comp hθc).mul hd).continuousOn (s := Icc 0 period)
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨max 0 B, le_max_left ..⟩)
    rw [uIcc_of_le period_pos.le]
    refine (convex_Icc 0 period).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ ↦ (hF t).hasDerivWithinAt) (fun t ht ↦ ?_)
    exact (hB t ht).trans (le_max_right ..)
  have hVc : Continuous V :=
    continuous_const.div ((hd.pow 2).add continuous_const) (fun _ ↦ by positivity)
  have hcos : Continuous (fun t ↦ cos (θ t)) := continuous_cos.comp hθc
  let E : ℝ → ℝ := fun t ↦ deriv R t * F t - V t * cos (θ t)
  have hEi : IntervalIntegrable E MeasureTheory.volume 0 period :=
    (hRac.intervalIntegrable_deriv.mul_continuousOn hFac.continuousOn).sub
      ((hVc.mul hcos).intervalIntegrable 0 period)
  have hFTC := hRac.integral_deriv_mul_eq_sub hFac
  have hsplit : (∫ t in (0 : ℝ)..period, deriv R t * F t + R t * deriv F t) =
      ∫ t in (0 : ℝ)..period, cos (θ t) + E t := by
    apply integral_congr
    intro t _
    change deriv R t * F t + R t * deriv F t = cos (θ t) + E t
    have hRV : R t * d t = 1 - V t := by
      have hden : (d t) ^ 2 + z ≠ 0 := by positivity
      dsimp [R, rationalWeight, V]
      field_simp [hden]
      ring
    rw [(hF t).deriv]
    unfold E
    linear_combination (cos (θ t)) * hRV
  rw [hsplit, integral_add (hcos.intervalIntegrable 0 period) hEi] at hFTC
  have hEndpoint (t : ℝ) : |R t * F t| ≤ 1 / √z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one (θ t))).trans
      (rationalWeight_bounds g hz hp t).1
  let M : ℝ := 3 * (1 + (L : ℝ))
  have htri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hMK : Continuous (fun t ↦ M * K t) :=
    (continuous_forcingPeakKernel hg.continuous hz.le).const_mul M
  have hError : |∫ t in (0 : ℝ)..period, E t| ≤ M * (∫ t in (0 : ℝ)..period, K t) := by
    rw [← integral_const_mul, ← norm_eq_abs]
    refine norm_integral_le_of_norm_le period_pos.le ?_ (hMK.intervalIntegrable 0 period)
    have hgac : AbsolutelyContinuousOnInterval g 0 period :=
      hg.lipschitzOnWith.absolutelyContinuousOnInterval
    filter_upwards [hgac.ae_differentiableAt] with t ht hti
    have ht' := ht (by rw [uIcc_of_le period_pos.le]; exact ⟨hti.1.le, hti.2⟩)
    have h₁ : |deriv R t * F t| ≤ 3 * K t * L := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one (θ t))).trans
        (deriv_rationalWeight_bound hg hz hp t ht')
    have h₂ : |V t * cos (θ t)| ≤ 3 * K t := by
      have hV : 0 ≤ V t := by unfold V; positivity
      rw [abs_mul, abs_of_nonneg hV]
      exact (mul_le_of_le_one_right hV (abs_cos_le_one (θ t))).trans
        (rationalWeight_bounds g hz hp t).2.2
    change ‖E t‖ ≤ M * K t
    rw [norm_eq_abs]
    unfold E
    calc
      _ ≤ |deriv R t * F t| + |V t * cos (θ t)| := htri ..
      _ ≤ 3 * K t * L + 3 * K t := add_le_add h₁ h₂
      _ = _ := by unfold M; ring
  change |∫ t in (0 : ℝ)..period, cos (θ t)| ≤ _
  rw [eq_sub_of_add_eq hFTC]
  calc
    _ ≤ |R period * F period - R 0 * F 0| + |∫ t in (0 : ℝ)..period, E t| := htri ..
    _ ≤ (1 / √z + 1 / √z) + M * (∫ t in (0 : ℝ)..period, K t) :=
      add_le_add ((htri ..).trans (add_le_add (hEndpoint period) (hEndpoint 0))) hError
    _ = _ := by unfold M K; ring

/-- The entire quantitatively transverse Lipschitz class has a uniform
inverse-square-root bound, including when the forcing has corners at its zeros. -/
theorem forcedBesselJ_abs_le_inv_sqrt {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (h₃ : 0 ≤ L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (k : ℤ) {z : ℝ} (hz : 0 < z) (hk : |(k : ℝ)| ≤ √z) :
    |forcedBesselJ g k (-z)| ≤
      (2 + (2 + 12 * (1 + (L : ℝ)) * (L₃ + period * L₀)) / period) / √z := by
  let C : ℝ := 2 + 12 * (1 + (L : ℝ)) * (L₃ + period * L₀)
  let f : ℝ → ℝ := fun t ↦ cos ((k : ℝ) * t + z * responsePrimitive g t)
  have hC : 0 ≤ C := by have := period_pos; unfold C; positivity
  have hs := sqrt_pos.mpr hz
  have hJ : forcedBesselJ g k (-z) = (∫ t in (0 : ℝ)..period, f t) / period := by
    simp only [f, forcedBesselJ, neg_mul, sub_neg_eq_add]
  rw [hJ, abs_div, abs_of_pos period_pos]
  change |∫ t in (0 : ℝ)..period, f t| / period ≤ (2 + C / period) / √z
  by_cases hlarge : 4 ≤ z
  · have hpeak := (forcing_kernel_estimates hg.continuous h₀ h₃ hsub hlarge).1
    have hcos := transverse_cosine_integral_bound hg hz hk
    have hInt : |∫ t in (0 : ℝ)..period, f t| ≤ C / √z := by
      have hM : 0 ≤ 3 * (1 + (L : ℝ)) := by positivity
      refine hcos.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hpeak hM)).trans_eq ?_)
      unfold C
      ring
    calc
      _ ≤ (C / √z) / period := div_le_div_of_nonneg_right hInt period_pos.le
      _ = (C / period) / √z := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hs.le
  · have hsle : √z ≤ 2 := by
      simpa using sqrt_le_sqrt (show z ≤ (2 : ℝ) ^ 2 by linarith only [lt_of_not_ge hlarge])
    have hInt : |∫ t in (0 : ℝ)..period, f t| ≤ period := by
      simpa [Real.norm_eq_abs, abs_of_pos period_pos] using
        norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period) (f := f) (C := 1)
          (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
    have hu : |∫ t in (0 : ℝ)..period, f t| / period ≤ 1 :=
      (div_le_iff₀ period_pos).mpr (by simpa only [one_mul] using hInt)
    refine hu.trans ?_
    apply (le_div_iff₀ hs).mpr
    rw [one_mul]
    exact hsle.trans (le_add_of_nonneg_right (div_nonneg hC period_pos.le))

end Josephson

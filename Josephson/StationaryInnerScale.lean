module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The inner rescaling at a one-sided stationary point

One-sided differentiability of the phase derivative gives the quadratic
expansion on the corresponding half-interval. The inner rescaled integral
then converges on every fixed bounded interval.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set
open scoped Asymptotics Interval Topology

namespace Josephson

private theorem right_linear_error {F : ℝ → ℝ} {m η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hF₀ : F 0 = 0) (hm : HasDerivWithinAt F m (Ici 0) 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Icc 0 δ, |F x - m * x| ≤ η * x := by
  have h := Asymptotics.isLittleO_iff.mp hm.isLittleO hη
  have hs : ∀ᶠ x in 𝓝[Ici (0 : ℝ)] 0, |F x - m * x| ≤ η * |x| := by
    simpa only [hF₀, sub_zero, Real.norm_eq_abs, smul_eq_mul, mul_comm _ m] using h
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨d, hd, hdS⟩ := Metric.mem_nhds_iff.mp hS
  let δ := min (d / 2) r
  refine ⟨δ, lt_min (half_pos hd) hr, min_le_right _ _, fun x hx ↦ ?_⟩
  have hxd : x < d := by
    have hx' := hx.2.trans (min_le_left (d / 2) r)
    linarith only [hx', hd]
  have hxS : x ∈ S := hdS (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hxd)
  have hmem := hsub (show x ∈ S ∩ Ici (0 : ℝ) from ⟨hxS, hx.1⟩)
  simpa only [mem_ofPred_eq, abs_of_nonneg hx.1] using hmem

/-- A quadratic remainder estimate on a sufficiently short interval to the right of zero. -/
theorem stationary_phase_right_quadratic_bound {P F : ℝ → ℝ} {r m η : ℝ}
    (hr : 0 < r) (hP : ∀ x ∈ Icc 0 r, HasDerivAt P (F x) x)
    (hFc : ContinuousOn F (Icc 0 r)) (hF₀ : F 0 = 0)
    (hm : HasDerivWithinAt F m (Ici 0) 0) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Icc 0 δ,
      |P x - P 0 - m * x ^ 2 / 2| ≤ η * x ^ 2 := by
  obtain ⟨δ, hδ, hδr, hbound⟩ := right_linear_error hη hr hF₀ hm
  refine ⟨δ, hδ, hδr, fun x hx ↦ ?_⟩
  have hsub : Icc 0 x ⊆ Icc 0 r := Icc_subset_Icc_right (hx.2.trans hδr)
  have hFint : IntervalIntegrable F volume 0 x :=
    (hFc.mono hsub).intervalIntegrable_of_Icc hx.1
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P)
    (fun t ht ↦ hP t (hsub (uIcc_of_le hx.1 ▸ ht))) hFint
  have hlin : Continuous (fun t : ℝ ↦ m * t) := continuous_const.mul continuous_id
  have hlin_int : (∫ t in (0 : ℝ)..x, m * t) = m * x ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← hp, ← hlin_int, ← intervalIntegral.integral_sub hFint (hlin.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (C := η * x) (f := fun t ↦ F t - m * t) (fun t ht ↦ by
      rw [uIoc_of_le hx.1] at ht
      rw [Real.norm_eq_abs]
      exact (hbound t ⟨ht.1.le, ht.2.trans hx.2⟩).trans (mul_le_mul_of_nonneg_left ht.2 hη.le))
  simpa only [sub_zero, abs_of_nonneg hx.1, pow_two, mul_assoc] using h

private theorem tendsto_stationary_scaled_input (y : ℝ) :
    Tendsto (fun z : ℝ ↦ y / √z) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul y

private theorem eventually_stationary_scaled_mem {r R : ℝ} (hr : 0 < r) :
    ∀ᶠ z in atTop, ∀ y ∈ Icc 0 R, y / √z ∈ Icc 0 r := by
  have hs := (tendsto_stationary_scaled_input R).eventually (Iio_mem_nhds hr)
  filter_upwards [hs] with z hz y hy
  exact ⟨div_nonneg hy.1 (sqrt_nonneg _),
    (div_le_div_of_nonneg_right hy.2 (sqrt_nonneg _)).trans (le_of_lt hz)⟩

/-- The phase increment converges to its right-hand quadratic model after rescaling. -/
theorem tendsto_stationary_scaled_phase {P F : ℝ → ℝ} {r m y : ℝ} (hr : 0 < r)
    (hP : ∀ x ∈ Icc 0 r, HasDerivAt P (F x) x) (hFc : ContinuousOn F (Icc 0 r))
    (hF₀ : F 0 = 0) (hm : HasDerivWithinAt F m (Ici 0) 0) (hy : 0 ≤ y) :
    Tendsto (fun z : ℝ ↦ z * (P (y / √z) - P 0)) atTop (𝓝 (m * y ^ 2 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let d := η / (y ^ 2 + 1)
  have hd : 0 < d := div_pos hη (by positivity)
  obtain ⟨δ, hδ, _, hbound⟩ := stationary_phase_right_quadratic_bound hr hP hFc hF₀ hm hd
  filter_upwards [eventually_stationary_scaled_mem (R := y) hδ, eventually_gt_atTop (0 : ℝ)] with z hz hz₀
  have hmem : y / √z ∈ Icc 0 δ := hz y ⟨hy, le_rfl⟩
  have hs : 0 < √z := sqrt_pos.2 hz₀
  have hscale : z * (y / √z) ^ 2 = y ^ 2 := by rw [div_pow, sq_sqrt hz₀.le]; field_simp
  have he : z * (P (y / √z) - P 0) - m * y ^ 2 / 2 =
      z * (P (y / √z) - P 0 - m * (y / √z) ^ 2 / 2) := by
    linear_combination (m / 2) * hscale
  rw [Real.dist_eq, he, abs_mul, abs_of_pos hz₀]
  calc
    _ ≤ z * (d * (y / √z) ^ 2) := mul_le_mul_of_nonneg_left (hbound _ hmem) hz₀.le
    _ = d * y ^ 2 := by rw [← hscale]; ring
    _ < η := by
      have heq : d * (y ^ 2 + 1) = η := by unfold d; field_simp
      nlinarith only [heq, hd]

/-- On a fixed bounded interval the rescaled oscillatory integrals converge
to the integral of the quadratic model with the amplitude at the critical point. -/
theorem tendsto_stationary_inner_scale {P F : ℝ → ℝ} {A : ℝ → ℂ} {r m R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R)
    (hP : ∀ x ∈ Icc 0 r, HasDerivAt P (F x) x) (hFc : ContinuousOn F (Icc 0 r))
    (hF₀ : F 0 = 0) (hm : HasDerivWithinAt F m (Ici 0) 0) (hA : ContinuousOn A (Icc 0 r)) :
    Tendsto (fun z : ℝ ↦ ∫ y in (0 : ℝ)..R, A (y / √z) *
      Complex.exp (Complex.I * ((z * (P (y / √z) - P 0) : ℝ) : ℂ))) atTop
        (𝓝 (A 0 * ∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * ((m * y ^ 2 / 2 : ℝ) : ℂ)))) := by
  let K (z y : ℝ) := A (y / √z) * Complex.exp (Complex.I * ((z * (P (y / √z) - P 0) : ℝ) : ℂ))
  let Q (y : ℝ) := A 0 * Complex.exp (Complex.I * ((m * y ^ 2 / 2 : ℝ) : ℂ))
  have hPc : ContinuousOn P (Icc 0 r) := fun y hy ↦ (hP y hy).continuousAt.continuousWithinAt
  have hMaps : ∀ᶠ z in atTop, MapsTo (fun y : ℝ ↦ y / √z) (Icc 0 R) (Icc 0 r) :=
    eventually_stationary_scaled_mem hr
  have hC : ∀ᶠ z in atTop, ContinuousOn (K z) (Icc 0 R) := hMaps.mono fun z hz ↦ by
    have hu : Continuous (fun y : ℝ ↦ y / √z) := continuous_id.div_const _
    have hp : ContinuousOn (fun y : ℝ ↦ z * (P (y / √z) - P 0)) (Icc 0 R) :=
      (hPc.comp hu.continuousOn hz).sub continuousOn_const |>.const_mul z
    have he : ContinuousOn (fun y : ℝ ↦
        Complex.exp (Complex.I * ((z * (P (y / √z) - P 0) : ℝ) : ℂ))) (Icc 0 R) :=
      (show Continuous (fun w : ℝ ↦ Complex.exp (Complex.I * (w : ℂ))) by fun_prop).comp_continuousOn hp
    exact (hA.comp hu.continuousOn hz).mul he
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hA.norm
  have hA_bound {x : ℝ} (hx : x ∈ Icc 0 r) : ‖A x‖ ≤ M :=
    hM (mem_image_of_mem _ hx)
  have hlim : ∀ y ∈ Icc 0 R, Tendsto (fun z ↦ K z y) atTop (𝓝 (Q y)) := by
    intro y hy
    have hmeasure : ∀ᶠ z in atTop, y / √z ∈ Icc (0 : ℝ) r :=
      hMaps.mono fun _ hz ↦ hz hy
    have hx : Tendsto (fun z : ℝ ↦ y / √z) atTop (𝓝[Icc (0 : ℝ) r] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_stationary_scaled_input y) hmeasure
    have ha : Tendsto (fun z : ℝ ↦ A (y / √z)) atTop (𝓝 (A 0)) :=
      (hA 0 ⟨le_rfl, hr.le⟩).tendsto.comp hx
    have hp := tendsto_stationary_scaled_phase hr hP hFc hF₀ hm hy.1
    have he : Continuous (fun w : ℝ ↦ Complex.exp (Complex.I * (w : ℂ))) := by fun_prop
    exact ha.mul (he.continuousAt.tendsto.comp hp)
  have hDC := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := R) (F := K) (f := Q) (bound := fun _ ↦ M)
    (hC.mono fun _ hc ↦ by
      rw [uIoc_of_le hR]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (hMaps.mono fun z hz ↦ Eventually.of_forall fun y hy ↦ by
      rw [uIoc_of_le hR] at hy
      unfold K
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
      exact hA_bound (hz ⟨hy.1.le, hy.2⟩))
    (continuous_const.intervalIntegrable 0 R)
    (Eventually.of_forall fun y hy ↦ by
      rw [uIoc_of_le hR] at hy
      exact hlim y ⟨hy.1.le, hy.2⟩)
  rw [← intervalIntegral.integral_const_mul]
  exact hDC

end Josephson

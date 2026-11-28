module

public import Josephson.OneSidedBesselProfile
import Josephson.LipschitzStationaryLocal
import Josephson.StationaryLinearTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! One-sided stationary phase along a sequence with a quadratic rescaling limit. -/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Interval NNReal Topology

namespace Josephson

private theorem tendsto_inner_of_subsequence_profile {P : ℝ → ℝ} {A : ℝ → ℂ}
    {z : ℕ → ℝ} {d m R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    (hP : Continuous P) (hA : ContinuousOn A (Icc 0 d)) (hz : Tendsto z atTop atTop)
    (hprofile : ∀ y ≥ 0, Tendsto (fun n ↦ z n * (P (y / √(z n)) - P 0))
      atTop (𝓝 (m * y ^ 2 / 2))) :
    Tendsto (fun n ↦ ∫ y in (0 : ℝ)..R, A (y / √(z n)) *
        Complex.exp (Complex.I * ((z n * (P (y / √(z n)) - P 0) : ℝ) : ℂ))) atTop
      (𝓝 (A 0 * ∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * ((m * y ^ 2 / 2 : ℝ) : ℂ)))) := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
  let K (n : ℕ) (y : ℝ) := A (y / √(z n)) * E (z n * (P (y / √(z n)) - P 0))
  have hE : Continuous E := by dsimp only [E]; fun_prop
  have hscaled (y : ℝ) : Tendsto (fun n ↦ y / √(z n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hz)).const_mul y
  have hmaps : ∀ᶠ n in atTop, MapsTo (fun y : ℝ ↦ y / √(z n)) (Icc 0 R) (Icc 0 d) := by
    filter_upwards [(hscaled R).eventually (Iio_mem_nhds hd)] with n hR' y hy
    exact ⟨div_nonneg hy.1 (sqrt_nonneg _),
      (div_le_div_of_nonneg_right hy.2 (sqrt_nonneg _)).trans (le_of_lt hR')⟩
  have hK : ∀ᶠ n in atTop, ContinuousOn (K n) (Icc 0 R) := hmaps.mono fun n hn ↦ by
    have hinput : Continuous (fun y : ℝ ↦ y / √(z n)) := continuous_id.div_const _
    have hphase : Continuous (fun y ↦ z n * (P (y / √(z n)) - P 0)) :=
      ((hP.comp hinput).sub continuous_const).const_mul _
    exact (hA.comp hinput.continuousOn hn).mul (hE.comp hphase).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hA.norm
  have hlim (y : ℝ) (hy : y ∈ Icc 0 R) :
      Tendsto (fun n ↦ K n y) atTop (𝓝 (A 0 * E (m * y ^ 2 / 2))) := by
    have hinput : Tendsto (fun n ↦ y / √(z n)) atTop (𝓝[Icc (0 : ℝ) d] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hscaled y)
        (hmaps.mono fun _ hn ↦ hn hy)
    have ha := (hA 0 ⟨le_rfl, hd.le⟩).tendsto.comp hinput
    exact ha.mul (hE.continuousAt.tendsto.comp (hprofile y hy.1))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (F := K) (f := fun y ↦ A 0 * E (m * y ^ 2 / 2)) (bound := fun _ ↦ B)
  · filter_upwards [hK] with n hn
    rw [uIoc_of_le hR]
    exact (hn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hmaps] with n hn
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [uIoc_of_le hR] at hy
    dsimp only [K, E]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hB (mem_image_of_mem _ (hn ⟨hy.1.le, hy.2⟩))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun y hy ↦ hlim y (Ioc_subset_Icc_self (uIoc_of_le hR ▸ hy))

/-- A quadratic rescaling limit along a frequency sequence suffices for the
one-sided Fresnel asymptotic, provided the phase derivative obeys a linear lower
bound that controls the oscillatory tail. -/
theorem subsequence_stationary_phase_right {P F : ℝ → ℝ} {A : ℝ → ℂ} {z : ℕ → ℝ}
    {d m₀ m : ℝ} {LF LA : ℝ≥0} (hd : 0 < d) (hm₀ : 0 < m₀)
    (hP : ∀ x, HasDerivAt P (F x) x) (hF : LipschitzOnWith LF F (Icc 0 d))
    (hA : LipschitzOnWith LA A (Icc 0 d)) (hlower : ∀ u ∈ Icc 0 d, m₀ * u ≤ |F u|)
    (hz : Tendsto z atTop atTop) (hm : m ≠ 0)
    (hprofile : ∀ y ≥ 0, Tendsto (fun n ↦ z n * (P (y / √(z n)) - P 0))
      atTop (𝓝 (m * y ^ 2 / 2))) :
    Tendsto (fun n ↦ (↑(√(z n)) : ℂ) * ∫ u in (0 : ℝ)..d,
      A u * Complex.exp (Complex.I * ((z n * (P u - P 0) : ℝ) : ℂ))) atTop
      (𝓝 (stationarySideCoefficient A 0 m)) := by
  let G (f x : ℝ) := A x * Complex.exp (Complex.I * ((f * (P x - P 0) : ℝ) : ℂ))
  let M (R : ℝ) := A 0 * ∫ y in (0 : ℝ)..R,
    Complex.exp (Complex.I * ((m * y ^ 2 / 2 : ℝ) : ℂ))
  have hPc : Continuous P := continuous_iff_continuousAt.mpr (fun x ↦ (hP x).continuousAt)
  have hG (f : ℝ) : ContinuousOn (G f) (Icc 0 d) :=
    hA.continuousOn.mul (show Continuous (fun x ↦
      Complex.exp (Complex.I * ((f * (P x - P 0) : ℝ) : ℂ))) by fun_prop).continuousOn
  obtain ⟨C, _, hTail⟩ := exists_stationaryLinearTail_bound hd hm₀
    (fun x ↦ (hP x).sub_const (P 0)) hF hA hlower
  refine tendsto_of_stationaryCutoff (G := G) (M := M) hz hd hG hTail ?_ ?_
  · intro R hR
    have h := tendsto_inner_of_subsequence_profile hd hR.le hPc hA.continuousOn hz hprofile
    refine h.congr' ?_
    filter_upwards [hz.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    simpa only [G, Complex.real_smul, zero_div] using
      intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := R) (G (z n)) (sqrt_pos.mpr hn).ne'
  · exact tendsto_stationaryQuadraticIntegral hm (A 0)

end Josephson

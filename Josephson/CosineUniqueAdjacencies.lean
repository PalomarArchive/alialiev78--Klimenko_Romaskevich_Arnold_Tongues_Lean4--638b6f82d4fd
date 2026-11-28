module

public import Josephson.AnalyticBias
public import Josephson.PhaseGridTransversality
import Josephson.CosineGapDerivative
import Josephson.ForcedBesselGapRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! One transverse coincidence per late phase cell for cosine forcing. -/

@[expose] public section

open Filter Real Set intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- The classical leading cosine gives the signed physical gap of the two
return biases at fixed damping. -/
theorem cosineForcing_signed_gap_asymptotic {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let q := (k : ℝ) * (π / 2) - π / 4
    let D := fun z : ℝ ↦ phaseBias (μ * z) μ k π - phaseBias (μ * z) μ k 0
    Tendsto (fun z ↦ √z * D z - 2 * √(2 / π) * cos (z + q)) atTop (𝓝 0) := by
  intro q D
  have hzero : (∫ t in (0 : ℝ)..period, cos t) = 0 := by
    rw [integral_cos, sin_zero, sub_zero]
    exact sin_two_pi
  obtain ⟨C, Z, _, _, hgap⟩ :=
    forcedBessel_gap_rate_fixed_damping (g := cos) (L₀ := 1) (L₁ := 1) (L₂ := 1)
      (L₃ := period) (by norm_num) (by norm_num) (by norm_num) period_pos
      lipschitzWith_cos cos_periodic cos_neg abs_cos_le_one hzero forcingSublevelBound_cos hμ k
  have hclose :
      Tendsto (fun z ↦ √z * D z / 2 - √z * besselJ k (-z)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun z : ℝ ↦ C * ((1 + log z) / √z))
    · filter_upwards [eventually_ge_atTop Z] with z hz
      simpa only [D, Real.norm_eq_abs, forcedPhaseBias_cos, forcedBesselJ_cos] using (hgap z hz).2
    · simpa only [mul_zero] using tendsto_forcedBessel_gap_rate_atTop.const_mul C
  have hBessel :
      Tendsto (fun z ↦ √z * besselJ k (-z) - √(2 / π) * cos (z + q)) atTop (𝓝 0) := by
    obtain ⟨K, _, hK⟩ := besselJ_integer_exact_asymptotic (-k)
    apply squeeze_zero_norm' (a := fun z : ℝ ↦ K / z)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hreflect : besselJ k (-z) = besselJ (-k) z := by
        simpa only [neg_neg] using besselJ_neg_order_neg (-k) z
      rw [hreflect]
      simpa only [q, Real.norm_eq_abs, Int.cast_neg, neg_mul, sub_neg_eq_add, ← add_sub_assoc] using
        (hK z hz).1
    · simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul K
  have h := (hclose.add hBessel).const_mul 2
  rw [add_zero, mul_zero] at h
  exact h.congr (fun z ↦ by ring)

/-- In the cosine-forced equation, a sine derivative profile for the signed
gap yields exactly one transverse coincidence in each sufficiently late cell. -/
theorem cosineForcing_unique_adjacencies_of_deriv_profile {μ : ℝ} (hμ : 0 < μ) (k : ℤ)
    (hderiv :
      let q := (k : ℝ) * (π / 2) - π / 4
      let D := fun z : ℝ ↦ phaseBias (μ * z) μ k π - phaseBias (μ * z) μ k 0
      Tendsto (fun z ↦ √z * deriv D z + 2 * √(2 / π) * sin (z + q)) atTop (𝓝 0)) :
    let q := (k : ℝ) * (π / 2) - π / 4
    let V := fun (x z : ℝ) ↦ phaseBias (μ * z) μ k x
    ∃ T > 0,
      (∀ z ≥ T, V 0 z = V π z → deriv (fun w ↦ V π w - V 0 w) z ≠ 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
        z ∈ Icc ((n : ℝ) * π - q) ((↑(n + 1) : ℝ) * π - q) ∧ V 0 z = V π z := by
  intro q V
  let D (z : ℝ) := V π z - V 0 z
  have hV (x z : ℝ) : DifferentiableAt ℝ (V x) z :=
    (analyticAt_phaseBias hμ k x (μ * z)).differentiableAt.comp z
      ((hasDerivAt_id z).const_mul μ).differentiableAt
  have hD : Differentiable ℝ D := fun z ↦ (hV π z).sub (hV 0 z)
  have hc : 0 < √(2 / π) := by positivity
  have h :=
    unique_simple_zeros_of_cosine_profile (p := 1) (q := q) (A := fun _ ↦ √(2 / π))
      one_pos hc (fun _ ↦ le_rfl) hD
      (by simpa only [mul_one] using cosineForcing_signed_gap_asymptotic hμ k)
      (by simpa only [mul_one] using hderiv)
  have hzero (z : ℝ) : D z = 0 ↔ V 0 z = V π z := sub_eq_zero.trans eq_comm
  simpa only [div_one, hzero] using h

/-- The original cosine-forced equation has exactly one coincidence per
late phase cell, and the two boundary branches cross at every late coincidence. -/
theorem cosineForcing_unique_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let q := (k : ℝ) * (π / 2) - π / 4
    let V := fun (x z : ℝ) ↦ phaseBias (μ * z) μ k x
    ∃ T > 0,
      (∀ z ≥ T, V 0 z = V π z → deriv (fun w ↦ V π w - V 0 w) z ≠ 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
        z ∈ Icc ((n : ℝ) * π - q) ((↑(n + 1) : ℝ) * π - q) ∧ V 0 z = V π z :=
  cosineForcing_unique_adjacencies_of_deriv_profile hμ k (cosineForcing_signed_gap_deriv_asymptotic hμ k)

end Josephson

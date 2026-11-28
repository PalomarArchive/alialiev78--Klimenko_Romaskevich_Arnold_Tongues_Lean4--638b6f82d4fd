module

public import Josephson.SlowForcingAdjacencyDiscreteness
import Josephson.PhaseGridTransversality
import Josephson.SlowForcingGapDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Transverse boundary coincidences in the late phase cells. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

/-- A signed-gap derivative asymptotic forces a transverse coincidence in
each sufficiently late phase cell and makes every late coincidence simple. -/
theorem slowOscillatingForcing_unique_adjacencies_of_deriv_profile {μ : ℝ}
    (hμ : 0 < μ) (k : ℤ)
    (hderiv :
      let p := responsePrimitive slowOscillatingForcing (π / 2)
      let q := (k : ℝ) * (π / 2) - π / 4
      let D := fun z : ℝ ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k π -
        forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0
      Tendsto (fun z ↦ √z * deriv D z + 2 * p * slowOscillatingEnvelope z * sin (z * p + q))
        atTop (𝓝 0)) :
    let p := responsePrimitive slowOscillatingForcing (π / 2)
    let q := (k : ℝ) * (π / 2) - π / 4
    let V := fun (x z : ℝ) ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
    ∃ T > 0,
      (∀ z ≥ T, V 0 z = V π z → deriv (fun w ↦ V π w - V 0 w) z ≠ 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
        z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
          V 0 z = V π z := by
  intro p q V
  let D (z : ℝ) := V π z - V 0 z
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  have hc : 0 < √(1 / π) := sqrt_pos.mpr (one_div_pos.mpr pi_pos)
  have hVdiff (x z : ℝ) : DifferentiableAt ℝ (V x) z :=
    (analyticAt_slowOscillatingForcing_phaseBias hμ k x (μ * z)).differentiableAt.comp z
      ((hasDerivAt_id z).const_mul μ).differentiableAt
  have hDd : Differentiable ℝ D := fun z ↦ (hVdiff π z).sub (hVdiff 0 z)
  have hvalue : Tendsto (fun z ↦ √z * D z - 2 * slowOscillatingEnvelope z * cos (z * p + q))
      atTop (𝓝 0) := by
    simpa only [D, V, p, q, ← add_sub_assoc, mul_assoc] using
      slowOscillatingForcing_modulated_signed_gap hμ k
  have hzero (z : ℝ) : D z = 0 ↔ V 0 z = V π z := sub_eq_zero.trans eq_comm
  simpa only [hzero] using
    unique_simple_zeros_of_cosine_profile hp hc slowOscillatingEnvelope_lower hDd hvalue hderiv

/-- At a simple coincidence the physical width divided by the distance to
the coincidence tends to the positive difference of the two slopes in modulus. -/
theorem slowOscillatingForcing_width_cusp_of_scaled_deriv_ne {μ : ℝ}
    (hμ : 0 < μ) (k : ℤ) (b : ℝ)
    (hzero : forcedPhaseBias slowOscillatingForcing b μ k 0 =
      forcedPhaseBias slowOscillatingForcing b μ k π)
    (hsimple : deriv (fun z : ℝ ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k π -
      forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0) (b / μ) ≠ 0) :
    let V := fun (x u : ℝ) ↦ forcedPhaseBias slowOscillatingForcing u μ k x
    let D := fun u : ℝ ↦ V π u - V 0 u
    0 < |deriv D b| ∧
      Tendsto (fun u ↦ (max (V 0 u) (V π u) - min (V 0 u) (V π u)) / |u - b|)
        (𝓝[≠] b) (𝓝 |deriv D b|) := by
  intro V D
  have hDzero : D b = 0 := sub_eq_zero.mpr hzero.symm
  have hDd : DifferentiableAt ℝ D b :=
    (analyticAt_slowOscillatingForcing_phaseBias hμ k π b).differentiableAt.sub
      (analyticAt_slowOscillatingForcing_phaseBias hμ k 0 b).differentiableAt
  have hscale : μ * (b / μ) = b := by rw [mul_comm, div_mul_cancel₀ _ hμ.ne']
  have hc : HasDerivAt D (deriv D b) (μ * (b / μ)) := by rw [hscale]; exact hDd.hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ ↦ μ * u) μ (b / μ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (b / μ)).const_mul μ
  have hs : HasDerivAt (fun u ↦ D (μ * u)) (deriv D b * μ) (b / μ) :=
    hc.comp (b / μ) hlin
  have hDb : deriv D b ≠ 0 := by
    intro h
    apply hsimple
    change deriv (fun u ↦ D (μ * u)) (b / μ) = 0
    rw [hs.deriv, h, zero_mul]
  refine ⟨abs_pos.mpr hDb, hDd.hasDerivAt.tendsto_slope.abs.congr fun u ↦ ?_⟩
  rw [slope_def_field, hDzero, sub_zero, abs_div, max_sub_min_eq_abs]

/-- For fixed positive damping and integer winding there is exactly one
coincidence in every sufficiently late phase cell. All late coincidences
are transverse. -/
theorem slowOscillatingForcing_unique_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let p := responsePrimitive slowOscillatingForcing (π / 2)
    let q := (k : ℝ) * (π / 2) - π / 4
    let V := fun (x z : ℝ) ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
    ∃ T > 0,
      (∀ z ≥ T, V 0 z = V π z → deriv (fun w ↦ V π w - V 0 w) z ≠ 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
        z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
          V 0 z = V π z :=
  slowOscillatingForcing_unique_adjacencies_of_deriv_profile hμ k
    (slowOscillatingForcing_signed_gap_deriv_asymptotic hμ k)

/-- The width opens linearly in physical amplitude on either side of
every sufficiently late coincidence. -/
theorem slowOscillatingForcing_width_cusp_at_late_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let V := fun (x u : ℝ) ↦ forcedPhaseBias slowOscillatingForcing u μ k x
    let D := fun u : ℝ ↦ V π u - V 0 u
    ∃ B > 0, ∀ b ≥ B, V 0 b = V π b →
      0 < |deriv D b| ∧
        Tendsto (fun u ↦ (max (V 0 u) (V π u) - min (V 0 u) (V π u)) / |u - b|)
          (𝓝[≠] b) (𝓝 |deriv D b|) := by
  intro V D
  obtain ⟨T, hT, hsimple, _⟩ := slowOscillatingForcing_unique_adjacencies hμ k
  refine ⟨μ * T, mul_pos hμ hT, fun b hb hzero ↦ ?_⟩
  have hz : T ≤ b / μ := (le_div_iff₀ hμ).mpr (by rwa [mul_comm])
  have hscale : μ * (b / μ) = b := by rw [mul_comm, div_mul_cancel₀ _ hμ.ne']
  have heq : V 0 (μ * (b / μ)) = V π (μ * (b / μ)) := by rwa [hscale]
  exact slowOscillatingForcing_width_cusp_of_scaled_deriv_ne hμ k b hzero (hsimple _ hz heq)

end Josephson

module

public import Josephson.SlowForcingGlobalAsymptotic
public import Josephson.ForcingSharpness
import Mathlib.Tactic

/-! Modulated asymptotics for the two return biases, the width and the midpoint. -/

@[expose] public section

open Filter Real
open scoped Topology

namespace Josephson

/-- At fixed positive damping the two return biases have opposite modulated
profiles around the center of the integer rotation section. -/
theorem slowOscillatingForcing_modulated_boundary_profiles {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
      cos (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4)
    Tendsto (fun z : ℝ ↦ √z * (forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0 / μ -
      (k : ℝ)) + (1 / μ) * P z) atTop (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ √z * (forcedPhaseBias slowOscillatingForcing (μ * z) μ k π / μ -
      (k : ℝ)) - (1 / μ) * P z) atTop (𝓝 0) := by
  let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
    cos (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4)
  have hbound (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
    (slowOscillatingForcing_bound t).trans (by norm_num)
  obtain ⟨hzero, hpi⟩ := forcedPhaseBias_profiles_of_forcedBesselJ
    (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic
    slowOscillatingForcing_even hbound slowOscillatingForcing_mean_zero
    slowOscillatingForcing_sublevel hμ k P
    (slowOscillatingForcing_modulated_bessel_asymptotic k)
  have hz : Tendsto (fun z : ℝ ↦ μ * z) atTop atTop := tendsto_id.const_mul_atTop hμ
  have hrescale (z : ℝ) : μ * z / μ = z := mul_div_cancel_left₀ _ hμ.ne'
  exact ⟨by simpa only [Function.comp_def, hrescale] using hzero.comp hz,
    by simpa only [Function.comp_def, hrescale] using hpi.comp hz⟩

/-- The signed bias gap is twice the leading modulated Bessel term, at the
inverse-square-root scale. -/
theorem slowOscillatingForcing_modulated_signed_gap {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let V := fun (x z : ℝ) ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
    let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
      cos (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4)
    Tendsto (fun z ↦ √z * (V π z - V 0 z) - 2 * P z) atTop (𝓝 0) := by
  obtain ⟨hzero, hpi⟩ := slowOscillatingForcing_modulated_boundary_profiles hμ k
  have h := (hpi.sub hzero).const_mul μ
  rw [sub_zero, mul_zero] at h
  refine h.congr fun z ↦ ?_
  field_simp [hμ.ne']
  ring

/-- The normalized tongue width has the absolute modulated profile. The
centered normalized midpoint is little-o of the inverse square-root scale. -/
theorem slowOscillatingForcing_modulated_width_midpoint {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let V := fun (x z : ℝ) ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
    let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
      cos (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4)
    Tendsto (fun z : ℝ ↦ √z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) -
      (2 / μ) * |P z|) atTop (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ √z * ((V 0 z + V π z) / (2 * μ) - (k : ℝ)))
      atTop (𝓝 0) := by
  let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
  let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
    cos (z * responsePrimitive slowOscillatingForcing (π / 2) + (k : ℝ) * (π / 2) - π / 4)
  let B (x z : ℝ) := √z * (V x z / μ - (k : ℝ))
  let Q (z : ℝ) := (1 / μ) * P z
  have hprofiles : Tendsto (fun z ↦ B 0 z + Q z) atTop (𝓝 0) ∧
      Tendsto (fun z ↦ B π z - Q z) atTop (𝓝 0) :=
    slowOscillatingForcing_modulated_boundary_profiles hμ k
  obtain ⟨hzero, hpi⟩ := hprofiles
  constructor
  · have hgap : Tendsto (fun z ↦ (B π z - B 0 z) - 2 * Q z) atTop (𝓝 0) := by
      have h := hpi.sub hzero
      rw [sub_zero] at h
      exact h.congr (fun _ ↦ by ring)
    have habs : Tendsto (fun z ↦ |B π z - B 0 z| - |2 * Q z|) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun z ↦ |(B π z - B 0 z) - 2 * Q z|)
      · exact Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_abs_sub_abs_le_abs_sub _ _
      · simpa only [abs_zero] using hgap.abs
    refine habs.congr fun z ↦ ?_
    change |B π z - B 0 z| - |2 * Q z| =
      √z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) -
        (2 / μ) * |P z|
    have hgap_eq : B π z - B 0 z = √z * ((V π z - V 0 z) / μ) := by
      dsimp only [B]
      ring
    have hQ_eq : 2 * Q z = (2 / μ) * P z := by
      dsimp only [Q]
      ring
    rw [hgap_eq, hQ_eq, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_div,
      abs_of_pos hμ, abs_mul, abs_of_pos (div_pos (by norm_num) hμ), max_sub_min_eq_abs,
      abs_sub_comm (V π z) (V 0 z)]
  · have h := (hzero.add hpi).div_const 2
    rw [add_zero, zero_div] at h
    refine h.congr fun z ↦ ?_
    change ((B 0 z + Q z) + (B π z - Q z)) / 2 =
      √z * ((V 0 z + V π z) / (2 * μ) - (k : ℝ))
    dsimp only [B]
    ring

end Josephson

module

public import Josephson.SlowForcingModulatedLimit
import Josephson.StationaryFrequencySequences
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! The exact subsequential interval at any prescribed phase and winding. -/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace Josephson

private theorem slow_modulation_amplitude_bounds {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    √(2 / (π * (5 / 4))) ≤ √(2 / (π * (1 + c / 4))) ∧
      √(2 / (π * (1 + c / 4))) ≤ √(2 / (π * (3 / 4))) := by
  have h₁ : (π * (3 / 4) : ℝ) ≤ π * (1 + c / 4) :=
    mul_le_mul_of_nonneg_left (by linarith only [hc.1]) pi_pos.le
  have h₂ : π * (1 + c / 4) ≤ π * (5 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith only [hc.2]) pi_pos.le
  have hpos : 0 < π * (1 + c / 4) := mul_pos pi_pos (by linarith only [hc.1])
  exact ⟨sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hpos h₂),
    sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by positivity) h₁)⟩

private theorem mul_mem_interval {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) (C : ℝ) :
    x * C ∈ Icc (min (a * C) (b * C)) (max (a * C) (b * C)) := by
  rcases le_total 0 C with hC | hC
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hC),
      (mul_le_mul_of_nonneg_right hb hC).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hC),
      (mul_le_mul_of_nonpos_right ha hC).trans (le_max_left _ _)⟩

/-- At any fixed winding and prescribed limiting central phase, the scaled
Bessel integral has exactly the closed interval of limits displayed below. -/
theorem slowOscillatingForcing_bessel_phase_cluster_iff (k : ℤ) (θ l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) ∧
      Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing k (-(z n))) atTop (𝓝 l)) ↔
      l ∈ Icc
        (min (√(2 / (π * (5 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))
          (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4)))
        (max (√(2 / (π * (5 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))
          (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))) := by
  let C := cos (θ + (k : ℝ) * (π / 2) - π / 4)
  constructor
  · rintro ⟨z, hz, hzTop, hphase, hlim⟩
    let v (n : ℕ) := slowOscillatingModulation (z n)
    obtain ⟨c, hc, φ, hφ, hv⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).tendsto_subseq
      (show ∀ n, v n ∈ Icc (-1 : ℝ) 1 from fun n ↦ sin_mem_Icc _)
    have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hlim' := slowOscillatingForcing_bessel_limit_of_modulation_and_angle k (z := z ∘ φ)
      (θ := θ) (fun n ↦ hz (φ n)) (hzTop.comp hφTop) hv (hphase.comp hφTop)
    have hl : l = √(2 / (π * (1 + c / 4))) * C := tendsto_nhds_unique (hlim.comp hφTop) hlim'
    obtain ⟨h₁, h₂⟩ := slow_modulation_amplitude_bounds hc
    rw [hl]
    exact mul_mem_interval h₁ h₂ C
  · intro hl
    let f (q : ℝ) := √(2 / (π * (1 + sin q / 4))) * C
    have hf : Continuous f := by
      have hc : Continuous (fun q : ℝ ↦ π * (1 + sin q / 4)) :=
        continuous_const.mul (continuous_const.add (continuous_sin.div_const _))
      have hquot : Continuous (fun q : ℝ ↦ 2 / (π * (1 + sin q / 4))) :=
        continuous_const.div hc fun q ↦ (mul_pos pi_pos (by linarith only [neg_one_le_sin q])).ne'
      exact (continuous_sqrt.comp hquot).mul continuous_const
    have hlow : f (π / 2) = √(2 / (π * (5 / 4))) * C := by
      dsimp [f]
      rw [sin_pi_div_two, show (1 + (1 : ℝ) / 4) = 5 / 4 by norm_num]
    have hhigh : f (3 * π / 2) = √(2 / (π * (3 / 4))) * C := by
      dsimp [f]
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two,
        show (1 + (-1 : ℝ) / 4) = 3 / 4 by norm_num]
    have hinterval : l ∈ uIcc (f (π / 2)) (f (3 * π / 2)) := by
      simpa only [uIcc, hlow, hhigh] using hl
    obtain ⟨q, hq, hqeq⟩ := intermediate_value_uIcc (f := f) hf.continuousOn hinterval
    have hq' : q ∈ Icc (π / 2) (3 * π / 2) := by
      simpa only [uIcc_of_le (show π / 2 ≤ 3 * π / 2 by linarith only [pi_pos])] using hq
    have hp : 0 < responsePrimitive slowOscillatingForcing (π / 2) :=
      (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower
    obtain ⟨z, hz, hzTop, _, hθ, hslow⟩ :=
      exists_stationary_frequency_sequence_with_phase hp (pi_div_two_pos.le.trans hq'.1) θ
    have hphase : Tendsto (fun n ↦ Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) :=
      tendsto_const_nhds.congr (fun n ↦ (hθ n).symm)
    have hlim := slowOscillatingForcing_bessel_limit_of_modulation_and_angle k
      (θ := θ) hz hzTop hslow hphase
    exact ⟨z, hz, hzTop, hphase, hqeq ▸ hlim⟩

end Josephson

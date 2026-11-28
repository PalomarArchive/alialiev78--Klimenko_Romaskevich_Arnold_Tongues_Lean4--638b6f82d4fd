module

public import Josephson.SlowForcingBesselLimits
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! The exact interval of aligned subsequential amplitudes for the slow forcing. -/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace Josephson

/-- Every value in the displayed interval occurs along a sequence with central
phase equal to `1`, and these are all possible limits along such sequences. -/
theorem slowOscillatingForcing_aligned_bessel_cluster_iff (l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      (∀ n, Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) = 1) ∧
      Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing 0 (-(z n))) atTop (𝓝 l))
    ↔ l ∈ Icc (1 / √(π * (5 / 4))) (1 / √(π * (3 / 4))) := by
  constructor
  · rintro ⟨z, hz, hzTop, hphase, hlim⟩
    let v (n : ℕ) := sin (log (1 + |log ((√(z n))⁻¹)|))
    obtain ⟨c, hc, φ, hφ, hv⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).tendsto_subseq
      (show ∀ n, v n ∈ Icc (-1 : ℝ) 1 from fun n ↦ sin_mem_Icc _)
    have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hmodel := slowOscillatingForcing_aligned_bessel_limit_of_modulation
      (z := z ∘ φ) (fun n ↦ hz (φ n)) (hzTop.comp hφTop) (fun n ↦ hphase (φ n)) hv
    have hl : l = 1 / √(π * (1 + c / 4)) := tendsto_nhds_unique (hlim.comp hφTop) hmodel
    have h₁ : (π * (3 / 4) : ℝ) ≤ π * (1 + c / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc.1]) pi_pos.le
    have h₂ : π * (1 + c / 4) ≤ π * (5 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc.2]) pi_pos.le
    have hpos : 0 < π * (1 + c / 4) := mul_pos pi_pos (by linarith only [hc.1])
    rw [hl]
    exact ⟨one_div_le_one_div_of_le (sqrt_pos.2 hpos) (sqrt_le_sqrt h₂),
      one_div_le_one_div_of_le (sqrt_pos.2 (by positivity)) (sqrt_le_sqrt h₁)⟩
  · intro hl
    let f (q : ℝ) := 1 / √(π * (1 + sin q / 4))
    have hf : Continuous f := by
      have hc : Continuous (fun q : ℝ ↦ π * (1 + sin q / 4)) :=
        continuous_const.mul (continuous_const.add (continuous_sin.div_const _))
      apply continuous_const.div (continuous_sqrt.comp hc)
      intro q
      exact (sqrt_pos.2 (mul_pos pi_pos (by linarith only [neg_one_le_sin q]))).ne'
    have hlow : f (π / 2) = 1 / √(π * (5 / 4)) := by
      dsimp [f]
      rw [sin_pi_div_two]
      norm_num
    have hhigh : f (3 * π / 2) = 1 / √(π * (3 / 4)) := by
      dsimp [f]
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
      norm_num
    have hinterval : l ∈ Icc (f (π / 2)) (f (3 * π / 2)) := by
      simpa only [hlow, hhigh] using hl
    obtain ⟨q, hq, hqeq⟩ := intermediate_value_Icc (f := f)
      (show π / 2 ≤ 3 * π / 2 by linarith only [pi_pos]) hf.continuousOn hinterval
    obtain ⟨z, hz, hzTop, hphase, hlim⟩ :=
      slowOscillatingForcing_aligned_bessel_limit q (pi_div_two_pos.le.trans hq.1)
    exact ⟨z, hz, hzTop, hphase, hqeq ▸ hlim⟩

end Josephson

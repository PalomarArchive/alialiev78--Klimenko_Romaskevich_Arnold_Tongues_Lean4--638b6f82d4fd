module

public import Josephson.SlowForcingBesselLimits
import Josephson.SlowForcingGlobalAsymptotic
import Josephson.StationaryFrequencySequences
import Mathlib.Tactic

/-! The full interval of subsequential amplitudes for the slow forcing. -/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace Josephson

private theorem cosine_envelope_cluster_iff {f A : ℝ → ℝ} {p δ B : ℝ} (hB : 0 < B)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ B)
    (hrem : Tendsto (fun x ↦ f x - A x * cos (x * p + δ)) atTop (𝓝 0))
    (hmax : ∀ θ : ℝ, ∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      (∀ n, cos (z n * p + δ) = cos θ) ∧ Tendsto (A ∘ z) atTop (𝓝 B)) (l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (f ∘ z) atTop (𝓝 l)) ↔ l ∈ Icc (-B) B := by
  constructor
  · rintro ⟨z, _, hzTop, hlim⟩
    have h := hlim.sub (hrem.comp hzTop)
    rw [sub_zero] at h
    have hmodel : Tendsto (fun n ↦ A (z n) * cos (z n * p + δ)) atTop (𝓝 l) :=
      h.congr (fun n ↦ by dsimp only [Function.comp_apply]; ring)
    have hb : |l| ≤ B := by
      apply le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hmodel)
      intro n
      simp only [Function.comp_apply, abs_mul, abs_of_nonneg (hA (z n)).1]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (hA (z n)).1).trans
        (by rw [mul_one]; exact (hA (z n)).2)
    exact abs_le.mp hb
  · intro hl
    have hx : l / B ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hB).2 (by simpa only [neg_one_mul] using hl.1),
        (div_le_iff₀ hB).2 (by simpa only [one_mul] using hl.2)⟩
    obtain ⟨θ, _, hθ⟩ := surjOn_cos hx
    obtain ⟨z, hz, hzTop, hphase, hlim⟩ := hmax θ
    have h := (hrem.comp hzTop).add (hlim.mul_const (cos θ))
    have hBθ : B * cos θ = l := by rw [hθ, mul_comm B, div_mul_cancel₀ _ hB.ne']
    rw [zero_add, hBθ] at h
    refine ⟨z, hz, hzTop, h.congr (fun n ↦ ?_)⟩
    dsimp only [Function.comp_apply]
    rw [hphase n, sub_add_cancel]

private theorem cos_add_eq_of_phase {x y δ : ℝ}
    (h : Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (y : ℂ))) :
    cos (x + δ) = cos (y + δ) := by
  have hr := congrArg (fun w : ℂ ↦ (w * Complex.exp (Complex.I * (δ : ℂ))).re) h
  have he (r : ℝ) :
      (Complex.exp (Complex.I * (r : ℂ)) * Complex.exp (Complex.I * (δ : ℂ))).re =
        cos (r + δ) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  simpa only [he] using hr

private theorem tendsto_envelope_at_min_modulation {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 (-1))) :
    Tendsto (fun n ↦ √(2 / (π * (1 + v n / 4)))) atTop (𝓝 (√(2 / (π * (3 / 4))))) := by
  have hden := ((hv.div_const 4).const_add 1).const_mul π
  have hconst : (1 + (-1 : ℝ) / 4) = 3 / 4 := by norm_num
  rw [hconst] at hden
  exact ((tendsto_const_nhds (x := (2 : ℝ))).div hden (by positivity)).sqrt

/-- For every integer order, the scaled Bessel integral has precisely the
symmetric cluster interval given by the maximum of its oscillating envelope. -/
theorem slowOscillatingForcing_bessel_cluster_iff (k : ℤ) (l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ √(z n) * forcedBesselJ slowOscillatingForcing k (-(z n))) atTop (𝓝 l))
      ↔ l ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4)))) := by
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  let δ := (k : ℝ) * (π / 2) - π / 4
  let B := √(2 / (π * (3 / 4)))
  have hB : 0 < B := by dsimp [B]; positivity
  refine cosine_envelope_cluster_iff (f := fun z ↦ √z * forcedBesselJ slowOscillatingForcing k (-z))
    (A := slowOscillatingEnvelope) (p := p) (δ := δ)
    hB ?_ ?_ ?_ l
  · intro x
    have hm : -1 ≤ slowOscillatingModulation x := neg_one_le_sin _
    simp only [slowOscillatingEnvelope, Nat.cast_ofNat]
    refine ⟨sqrt_nonneg _, sqrt_le_sqrt ?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos pi_pos (by norm_num))
      (mul_le_mul_of_nonneg_left (by linarith only [hm]) pi_pos.le)
  · simpa only [p, δ, add_sub_assoc] using slowOscillatingForcing_modulated_bessel_asymptotic k
  · intro θ
    have hp : 0 < p :=
      (by norm_num : (0 : ℝ) < 3 / 4).trans_le slowOscillatingForcing_primitive_center_lower
    obtain ⟨z, hz, hzTop, _, hphase, hslow⟩ := exists_stationary_frequency_sequence_with_phase
      hp (show 0 ≤ 3 * π / 2 by positivity) (θ - δ)
    have hsin : sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    rw [hsin] at hslow
    refine ⟨z, hz, hzTop, fun n ↦ ?_, ?_⟩
    · simpa only [sub_add_cancel] using cos_add_eq_of_phase (δ := δ) (hphase n)
    · simpa only [Function.comp_def, slowOscillatingEnvelope, slowOscillatingModulation, B,
        Nat.cast_ofNat]
        using tendsto_envelope_at_min_modulation hslow

end Josephson

module

public import Josephson.AsymmetricMean
public import Josephson.ForcedReturn
public import Josephson.ForcingSecondOrder
public import Josephson.Theorem4Obstruction
import Mathlib.Tactic

/-!
# A counterexample to the uniform remainder of arXiv:1305.6746v3, Theorem 4

The forcing satisfies the four fixed quantitative Section 5 bounds. Its
unequal one-sided slopes produce a nonzero signed logarithmic term. At
each fixed inverse damping, that term contributes with a quadratic
coefficient and precludes the asserted uniform coefficient.
-/

@[expose] public section

open Real Filter Set intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- The signed residue in the phase-zero, zero-turn approximation. -/
noncomputable def asymmetricZeroError (q z : ℝ) : ℝ :=
  forcedZeroReturnBias asymmetricForcing (z / q) (1 / q) / (1 / q) +
    q / period * (∫ t in (0 : ℝ)..period, cos (z * responsePrimitive asymmetricForcing t))

/-- The normalized uniform remainder fails already at the zero-turn bias. -/
theorem asymmetricZeroError_no_section5_bound :
    ¬ Section5LogRemainderBound asymmetricZeroError := by
  apply no_section5_bound_of_signed_mean_residue (c := (8 / 15 : ℝ)) (T := period)
    (by norm_num) period_pos asymmetricForcing_signed_mean_limit
  intro q hq
  let μ := 1 / q
  have hμ : 0 < μ := one_div_pos.mpr hq
  have hqμ : 1 / μ = q := by dsimp [μ]; simp
  obtain ⟨C, _, hC⟩ := forcing_second_order_zero asymmetricForcing_lipschitz
    (by norm_num : (0 : ℝ) ≤ 2) asymmetricForcing_bound asymmetricForcing_mean_zero
    (by norm_num) (by norm_num) asymmetricForcing_sublevel hμ
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max (4 : ℝ) (q ^ 2))] with z hz
  let b := z / q
  let a := forcedZeroReturnBias asymmetricForcing b μ
  have hz₄ : 4 ≤ z := (le_max_left _ _).trans hz
  have hz₀ : 0 < z := by linarith only [hz₄]
  have hza : b / μ = z := by dsimp [b, μ]; field_simp
  have hqz : q ≤ √z := by
    rw [← Real.sqrt_sq hq.le]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hz)
  obtain ⟨x, hx, hx₀, hxT⟩ := exists_forcedTrajectory_zeroReturn hμ
    asymmetricForcing_lipschitz.continuous asymmetricForcing_bound asymmetricForcing_mean_zero b
  have hb₀ : 4 ≤ b / μ := by rwa [hza]
  have hq₀ : 1 / μ ≤ √(b / μ) := by rwa [hza, hqμ]
  have h := hC a b x hb₀ hq₀ hx hx₀ hxT
  rw [hza, hqμ] at h
  have hk (t : ℝ) : rationalWeight z (z * asymmetricForcing t) =
      signedSlopeKernel z (asymmetricForcing t) := by
    unfold rationalWeight
    exact signedSlopeKernel_rescale hz₀ _
  simp_rw [hk] at h
  exact h

/-- For one admissible even forcing, the physical-parameter bound in
Theorem 4 of arXiv:1305.6746v3 fails at the phase-zero branch with rotation
zero. The hypotheses of Section 5 for this explicit forcing are certified
by `asymmetricForcing_hypotheses`. -/
theorem asymmetricForcing_violates_section5_bound :
    ¬ ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ b μ : ℝ, 0 < μ → 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
        |forcedZeroReturnBias asymmetricForcing b μ / μ + (1 / μ) / period *
          (∫ t in (0 : ℝ)..period, cos ((b / μ) * responsePrimitive asymmetricForcing t))| ≤
          (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  rintro ⟨C₁, C₂, K₁, K₂, K₃, hC₁, hC₂, hK₁, hK₂, hK₃, hBound⟩
  apply asymmetricZeroError_no_section5_bound
  refine ⟨C₁, C₂, K₁, K₂, K₃, hC₁, hC₂, hK₁, hK₂, hK₃, ?_⟩
  intro q z hq hsmall hlarge
  let μ := 1 / q
  let b := z / q
  have hμ : 0 < μ := one_div_pos.mpr hq
  have hz : 0 < z := hC₂.trans_le hlarge
  have hb : 0 < b := div_pos hz hq
  have hqμ : 1 / μ = q := by dsimp [μ]; simp
  have hza : b / μ = z := by dsimp [b, μ]; field_simp
  have hroot : √(b * μ) = √z / q := by
    rw [show b * μ = z / q ^ 2 by dsimp [b, μ]; ring, sqrt_div hz.le, sqrt_sq hq.le]
  have hsmall' : 1 ≤ C₁ * √(b * μ) := by
    rwa [hroot, ← mul_div_assoc]
  have hlarge' : C₂ * μ ≤ b := by
    dsimp [μ, b]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hlarge hq.le
  have h := hBound b μ hμ hsmall' hlarge'
  have hCoeff : 1 / b = q / z := by dsimp [b]; field_simp
  have hPow : K₂ / μ ^ 3 = K₂ * q ^ 3 := by dsimp [μ]; field_simp
  rw [hqμ, hza, hCoeff, hPow] at h
  exact h

end Josephson

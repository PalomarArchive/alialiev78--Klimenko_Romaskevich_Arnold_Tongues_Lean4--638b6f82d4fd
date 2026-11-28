module

public import Josephson.ForcedBiasCenteredDifference
public import Josephson.ForcedBesselCenteredDifference
import Josephson.ForcedBiasAnalytic
import Mathlib.Tactic

/-! Uniform cubic error for centered differences of the Bessel gap residual. -/

@[expose] public section

open Real
open scoped Interval NNReal

namespace Josephson

/-- The signed physical boundary gap minus twice the generalized Bessel
integral has a frequency-uniform cubic centered-difference remainder. -/
theorem forcedBessel_gap_residual_centered_difference_cubic
    {g : ℝ → ℝ} {N : ℝ≥0} {μ : ℝ} (hμ : 0 < μ) (hg : Continuous g)
    (hgN : ∀ t, |g t| ≤ N) (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (k : ℤ) :
    let R (z : ℝ) := (forcedPhaseBias g (μ * z) μ k π - forcedPhaseBias g (μ * z) μ k 0) -
      2 * forcedBesselJ g k (-z)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z h : ℝ, |R (z + h) - R (z - h) - 2 * h * deriv R z| ≤ C * |h| ^ 3 := by
  intro R
  let A (x b : ℝ) := forcedPhaseBias g b μ k x
  let V (x z : ℝ) := A x (μ * z)
  let J (z : ℝ) := forcedBesselJ g k (-z)
  have hV (x z : ℝ) : HasDerivAt (V x) (deriv (A x) (μ * z) * μ) z := by
    have hA : DifferentiableAt ℝ (A x) (μ * z) :=
      (analyticAt_forcedPhaseBias hμ hg hgN hgzero k x (μ * z)).differentiableAt
    have hscale : HasDerivAt (fun u : ℝ ↦ μ * u) μ z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul μ
    exact hA.hasDerivAt.comp z hscale
  have hVbound (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z h : ℝ,
      |V x (z + h) - V x (z - h) - 2 * h * deriv (V x) z| ≤ C * |h| ^ 3 := by
    obtain ⟨C, hC, hA⟩ := forcedPhaseBias_centered_difference_cubic hμ hg hgN hgzero k x
    refine ⟨C * μ ^ 3, by positivity, fun z h ↦ ?_⟩
    have hcoeff : 2 * h * deriv (V x) z = 2 * (μ * h) * deriv (A x) (μ * z) := by
      rw [(hV x z).deriv]
      ring
    rw [hcoeff]
    unfold V
    rw [mul_add, mul_sub]
    exact (hA (μ * z) (μ * h)).trans_eq (by rw [abs_mul, abs_of_pos hμ, mul_pow]; ring)
  obtain ⟨C₀, hC₀, h₀⟩ := hVbound 0
  obtain ⟨Cπ, hCπ, hπ⟩ := hVbound π
  obtain ⟨CJ, hCJ, hJ⟩ := forcedBesselJ_neg_centeredDifference_cubic hg k
  refine ⟨Cπ + C₀ + 2 * CJ, by positivity, fun z h ↦ ?_⟩
  have hJderiv : HasDerivAt J (deriv J z) z :=
    (hasDerivAt_forcedBesselJ_neg hg k z).differentiableAt.hasDerivAt
  have hR : deriv R z = deriv (V π) z - deriv (V 0) z - 2 * deriv J z :=
    ((((hV π z).differentiableAt.hasDerivAt).sub
      ((hV 0 z).differentiableAt.hasDerivAt)).sub (hJderiv.const_mul 2)).deriv
  let E (F : ℝ → ℝ) := F (z + h) - F (z - h) - 2 * h * deriv F z
  have hE : E R = E (V π) - E (V 0) - 2 * E J := by
    unfold E
    rw [hR]
    unfold R
    ring
  change |E R| ≤ _
  rw [hE]
  have htri₁ : |E (V π) - E (V 0) - 2 * E J| ≤ |E (V π) - E (V 0)| + |2 * E J| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E (V π) - E (V 0)) (-(2 * E J))
  have htri₂ : |E (V π) - E (V 0)| ≤ |E (V π)| + |E (V 0)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (E (V π)) (-(E (V 0)))
  calc
    _ ≤ |E (V π)| + |E (V 0)| + 2 * |E J| := by
      have hTwo : |2 * E J| = 2 * |E J| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [← hTwo]
      exact htri₁.trans (add_le_add htri₂ le_rfl)
    _ ≤ Cπ * |h| ^ 3 + C₀ * |h| ^ 3 + 2 * (CJ * |h| ^ 3) :=
      add_le_add (add_le_add (hπ z h) (h₀ z h)) (mul_le_mul_of_nonneg_left (hJ z h) (by norm_num))
    _ = _ := by ring

end Josephson

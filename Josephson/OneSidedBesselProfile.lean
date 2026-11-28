module

public import Josephson.StationaryBesselProfile
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Real stationary-phase coefficients for possibly unequal one-sided slopes. -/

@[expose] public section

open Filter Function Real Set
open scoped BigOperators Interval NNReal Pointwise Topology

namespace Josephson

/-- The leading complex coefficient on one side of a stationary point
with slope \(d\) of the phase derivative. -/
noncomputable def stationarySideCoefficient (A : ℝ → ℂ) (t d : ℝ) : ℂ :=
  A t * (√(π / (2 * |d|)) : ℂ) *
    Complex.exp (Complex.I * ((Real.sign d * (π / 4) : ℝ) : ℂ))

/-- The period-normalized real contribution of one side of a stationary point. -/
noncomputable def stationarySideBesselTerm (g : ℝ → ℝ) (k : ℤ) (z t d : ℝ) : ℝ :=
  cos (z * responsePrimitive g t + (k : ℝ) * t + (π / ((4 : ℕ) : ℝ)) * Real.sign d) /
    (((2 : ℕ) : ℝ) * √(period * |d|))

/-- The leading real sum when the left and right slopes of the forcing
are allowed to differ. -/
noncomputable def oneSidedBesselProfile (g : ℝ → ℝ) (k : ℤ) (s : Finset ℝ) (z : ℝ) : ℝ :=
  ∑ t ∈ s, (stationarySideBesselTerm g k z t (derivWithin g (Iic t) t) +
    stationarySideBesselTerm g k z t (derivWithin g (Ici t) t))

theorem stationaryBesselAmplitude_lipschitz (k : ℤ) :
    LipschitzWith ‖(k : ℝ)‖₊ (stationaryBesselAmplitude k) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  let θ := (k : ℝ) * (x - y)
  have hexp : stationaryBesselAmplitude k x - stationaryBesselAmplitude k y =
      stationaryBesselAmplitude k y * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    unfold stationaryBesselAmplitude
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    · simp only [θ, mul_sub, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
  rw [hexp, norm_mul, stationaryBesselAmplitude, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := θ / 2)) (by norm_num : 0 ≤ (2 : ℝ))
  have hhalf : 2 * |θ / 2| = |θ| := by
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    ring
  rw [hhalf] at hs
  simpa only [θ, Real.norm_eq_abs, abs_mul, coe_nnnorm] using hs

private theorem side_norm_factor (d : ℝ) :
    √(π / (2 * |d|)) / period = 1 / (((2 : ℕ) : ℝ) * √(period * |d|)) := by
  by_cases hd : d = 0
  · simp [hd]
  have hd₀ : 0 < |d| := abs_pos.mpr hd
  have hdenom : 0 ≤ period * |d| := mul_nonneg period_pos.le hd₀.le
  apply (sq_eq_sq₀ (div_nonneg (sqrt_nonneg _) period_pos.le) (by positivity)).mp
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ π / (2 * |d|)), div_pow, mul_pow,
    Real.sq_sqrt hdenom]
  unfold period
  field_simp [hd₀.ne', pi_pos.ne']
  norm_num

private theorem stationarySideTerm_re (g : ℝ → ℝ) (k : ℤ) (z t d : ℝ) :
    (Complex.exp (Complex.I * ((z * responsePrimitive g t : ℝ) : ℂ)) *
      stationarySideCoefficient (stationaryBesselAmplitude k) t d).re / period =
      stationarySideBesselTerm g k z t d := by
  unfold stationarySideCoefficient stationaryBesselAmplitude stationarySideBesselTerm
  have he :
      Complex.exp (Complex.I * ((z * responsePrimitive g t : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) *
          (√(π / (2 * |d|)) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign d * (π / 4) : ℝ) : ℂ))) =
      (√(π / (2 * |d|)) : ℂ) *
        Complex.exp (Complex.I * ((z * responsePrimitive g t + (k : ℝ) * t +
          (π / ((4 : ℕ) : ℝ)) * Real.sign d : ℝ) : ℂ)) := by
    rw [mul_comm (Real.sign d) (π / 4)]
    simp only [Nat.cast_ofNat]
    push_cast
    simp only [mul_add, Complex.exp_add]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [mul_comm (√_), mul_div_assoc, side_norm_factor]
  ring

/-- Take the real part and normalize the expansion with two one-sided coefficients. -/
theorem oneSidedBesselProfile_of_complex {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) (s : Finset ℝ)
    (h : Tendsto (fun z : ℝ ↦ scaledPhaseIntegral (responsePrimitive g)
      (stationaryBesselAmplitude k) a b z -
      ∑ t ∈ s, Complex.exp (Complex.I * ((z * responsePrimitive g t : ℝ) : ℂ)) *
        (stationarySideCoefficient (stationaryBesselAmplitude k) t (derivWithin g (Iic t) t) +
          stationarySideCoefficient (stationaryBesselAmplitude k) t (derivWithin g (Ici t) t)))
      atTop (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ √z * ((∫ t in a..b, cos (z * responsePrimitive g t + (k : ℝ) * t)) /
      period) - oneSidedBesselProfile g k s z) atTop (𝓝 0) := by
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  have hdiv := hr.div_const period
  simp only [Function.comp_def, Complex.zero_re, zero_div] at hdiv
  refine hdiv.congr' (Eventually.of_forall fun z ↦ ?_)
  rw [Complex.sub_re, sub_div, scaledPhaseIntegral_re hg hab, mul_div_assoc]
  congr 1
  rw [← Complex.reCLM_apply, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_add, Complex.reCLM_apply, Complex.add_re, add_div, stationarySideTerm_re,
    stationarySideTerm_re]

/-- The derivative within the left half-line respects integer turns. -/
theorem periodic_derivWithin_Iic {g : ℝ → ℝ} (hgper : Periodic g period) :
    Periodic (fun t ↦ derivWithin g (Iic t) t) period := by
  intro t
  change derivWithin g (Iic (t + period)) (t + period) = derivWithin g (Iic t) t
  have hs : period +ᵥ Iic t = Iic (t + period) := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [← hs, ← derivWithin_comp_add_const, show (fun y ↦ g (y + period)) = g from funext hgper]

/-- The derivative within the right half-line respects integer turns. -/
theorem periodic_derivWithin_Ici {g : ℝ → ℝ} (hgper : Periodic g period) :
    Periodic (fun t ↦ derivWithin g (Ici t) t) period := by
  intro t
  change derivWithin g (Ici (t + period)) (t + period) = derivWithin g (Ici t) t
  have hs : period +ᵥ Ici t = Ici (t + period) := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_Ici]
    constructor <;> intro h <;> linarith
  rw [← hs, ← derivWithin_comp_add_const, show (fun y ↦ g (y + period)) = g from funext hgper]

/-- The sum of the two contributions at one point only depends on its position on the circle. -/
theorem periodic_oneSidedBessel_summand {g : ℝ → ℝ} (hg : Continuous g)
    (hgper : Periodic g period) (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (k : ℤ) (z : ℝ) :
    Periodic (fun t ↦ stationarySideBesselTerm g k z t (derivWithin g (Iic t) t) +
      stationarySideBesselTerm g k z t (derivWithin g (Ici t) t)) period := by
  intro t
  have hL : derivWithin g (Iic (t + period)) (t + period) = derivWithin g (Iic t) t :=
    periodic_derivWithin_Iic hgper t
  have hR : derivWithin g (Ici (t + period)) (t + period) = derivWithin g (Ici t) t :=
    periodic_derivWithin_Ici hgper t
  simp only [stationarySideBesselTerm, hL, hR, responsePrimitive_periodic hg hgper hgzero t]
  have hcos (d : ℝ) :
      cos (z * responsePrimitive g t + (k : ℝ) * (t + period) +
          (π / ((4 : ℕ) : ℝ)) * Real.sign d) =
      cos (z * responsePrimitive g t + (k : ℝ) * t +
          (π / ((4 : ℕ) : ℝ)) * Real.sign d) := by
    rw [show z * responsePrimitive g t + (k : ℝ) * (t + period) +
          (π / ((4 : ℕ) : ℝ)) * Real.sign d =
        z * responsePrimitive g t + (k : ℝ) * t + (π / ((4 : ℕ) : ℝ)) * Real.sign d +
          (k : ℝ) * (2 * π) by unfold period; ring,
      cos_add_int_mul_two_pi]
  rw [hcos, hcos]

/-- At differentiable zeros the equal one-sided contributions recover the classical profile. -/
theorem oneSidedBesselProfile_eq_of_differentiable {g : ℝ → ℝ} {s : Finset ℝ}
    (hg : ∀ t ∈ s, DifferentiableAt ℝ g t) (k : ℤ) (z : ℝ) :
    oneSidedBesselProfile g k s z = stationaryBesselProfile g k s z := by
  unfold oneSidedBesselProfile stationaryBesselProfile
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hg t ht).derivWithin (uniqueDiffWithinAt_Iic t), (hg t ht).derivWithin (uniqueDiffWithinAt_Ici t)]
  unfold stationarySideBesselTerm
  rw [← add_div, ← two_mul]
  norm_cast
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

end Josephson

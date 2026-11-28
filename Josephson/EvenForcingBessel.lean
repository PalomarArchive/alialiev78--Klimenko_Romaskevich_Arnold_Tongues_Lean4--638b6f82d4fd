module

public import Josephson.StationaryZeros
import Mathlib.Tactic

/-! Reduction of the Bessel integral for even periodic forcing to a half period. -/

@[expose] public section

open Function Real intervalIntegral
open scoped Interval Topology

namespace Josephson

/-- The primitive of an even forcing, based at zero, is odd. -/
theorem responsePrimitive_odd_of_even {g : ℝ → ℝ} (heven : ∀ t, g (-t) = g t)
    (t : ℝ) : responsePrimitive g (-t) = -responsePrimitive g t := by
  have h := integral_comp_neg (a := (0 : ℝ)) (b := t) g
  simp only [heven, neg_zero, integral_symm (0 : ℝ) (-t)] at h
  unfold responsePrimitive
  linarith

/-- The generalized Bessel integral of an even periodic mean-zero forcing
equals the average over a half period at every integer winding. -/
theorem forcedBesselJ_even_half_period {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Periodic g period) (hzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (heven : ∀ t, g (-t) = g t) (k : ℤ) (z : ℝ) :
    forcedBesselJ g k (-z) =
      (∫ t in (0 : ℝ)..π, cos (z * responsePrimitive g t + (k : ℝ) * t)) / π := by
  let f := fun t : ℝ ↦ cos (z * responsePrimitive g t + (k : ℝ) * t)
  have hP : Continuous (responsePrimitive g) := continuous_iff_continuousAt.mpr
    fun t ↦ (responsePrimitive_deriv hg t).continuousAt
  have hf : Continuous f := by fun_prop
  have hprim := responsePrimitive_periodic hg hper hzero
  have hreflect (t : ℝ) : f (period - t) = f t := by
    have h := hprim (-t)
    rw [show -t + period = period - t by ring, responsePrimitive_odd_of_even heven] at h
    unfold f
    rw [h, show z * -responsePrimitive g t + (k : ℝ) * (period - t) =
      -(z * responsePrimitive g t + (k : ℝ) * t) + (k : ℝ) * (2 * π) by unfold period; ring,
      cos_add_int_mul_two_pi, cos_neg]
  have hfold := integral_comp_sub_left (a := (0 : ℝ)) (b := π) f period
  simp only [hreflect, sub_zero, show period - π = π by unfold period; ring] at hfold
  rw [forcedBesselJ_eq_shifted_integral hg hper hzero k z 0, zero_add]
  change (∫ t in (0 : ℝ)..period, f t) / period = (∫ t in (0 : ℝ)..π, f t) / π
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π period), ← hfold]
  unfold period
  ring

end Josephson

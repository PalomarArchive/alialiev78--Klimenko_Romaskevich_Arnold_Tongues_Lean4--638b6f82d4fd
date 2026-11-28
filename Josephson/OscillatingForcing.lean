module

public import Josephson.AsymmetricForcing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# An admissible forcing without a right derivative at a zero

Multiplying the cosine by a bounded logarithmically oscillating factor
preserves the sublevel estimate. Two geometric sequences approaching the
zero give different limits for its right difference quotients.
-/

@[expose] public section

open Filter Function Real Set intervalIntegral
open scoped Interval Topology

namespace Josephson

private noncomputable def oscillatingResponse (x : ℝ) : ℝ :=
  x * (1 + (1 / 4) * sin (log |x|))

/-- A Lipschitz forcing whose right difference quotients oscillate at a zero. -/
noncomputable def oscillatingForcing (t : ℝ) : ℝ :=
  cos t * (1 + (1 / 4) * sin (log |cos t|))

private theorem oscillatingForcing_apply (t : ℝ) :
    oscillatingForcing t = oscillatingResponse (cos t) := rfl

private theorem oscillatingResponse_odd (x : ℝ) :
    oscillatingResponse (-x) = -oscillatingResponse x := by
  simp [oscillatingResponse]

private theorem oscillatingResponse_bounds (x : ℝ) :
    (3 / 4 : ℝ) * |x| ≤ |oscillatingResponse x| ∧
      |oscillatingResponse x| ≤ (5 / 4 : ℝ) * |x| := by
  have hl : (3 / 4 : ℝ) ≤ 1 + (1 / 4) * sin (log |x|) := by
    linarith only [neg_one_le_sin (log |x|)]
  have hu : 1 + (1 / 4) * sin (log |x|) ≤ (5 / 4 : ℝ) := by
    linarith only [sin_le_one (log |x|)]
  rw [oscillatingResponse, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans hl)]
  constructor
  · rw [mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg x)
  · rw [mul_comm (5 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg x)

private theorem oscillatingResponse_pos_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt oscillatingResponse
      (1 + (1 / 4) * sin (log x) + (1 / 4) * cos (log x)) x := by
  have hSin := ((hasDerivAt_log hx.ne').sin).const_mul (1 / 4 : ℝ)
  have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).add hSin)
  have heq : oscillatingResponse =ᶠ[𝓝 x] (fun y ↦ y * (1 + (1 / 4) * sin (log y))) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      simp only [oscillatingResponse, abs_of_pos (mem_Ioi.mp hy)]
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.add_apply, zero_add, one_mul]
    field_simp [hx.ne']

private theorem oscillatingResponse_lipschitz : LipschitzWith 2 oscillatingResponse := by
  have hPos : LipschitzOnWith 2 oscillatingResponse (Ioi (0 : ℝ)) := by
    apply (convex_Ioi (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx ↦ (oscillatingResponse_pos_deriv (mem_Ioi.mp hx)).hasDerivWithinAt)
    intro x _
    change |1 + (1 / 4 : ℝ) * sin (log x) + (1 / 4 : ℝ) * cos (log x)| ≤ 2
    exact abs_le.mpr ⟨by linarith only [neg_one_le_sin (log x), neg_one_le_cos (log x)],
      by linarith only [sin_le_one (log x), cos_le_one (log x)]⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (oscillatingResponse x), abs_sub_comm x]
    exact this y x (le_of_not_ge hxy)
  by_cases hx : 0 < x
  · simpa only [Real.dist_eq, NNReal.coe_ofNat] using hPos.dist_le_mul x hx y (hx.trans_le hxy)
  by_cases hy : y < 0
  · have h := hPos.dist_le_mul (-x) (neg_pos.mpr (hxy.trans_lt hy)) (-y) (neg_pos.mpr hy)
    simpa only [Real.dist_eq, NNReal.coe_ofNat, oscillatingResponse_odd,
      neg_sub_neg, abs_sub_comm] using h
  have hx₀ := le_of_not_gt hx
  have hy₀ := le_of_not_gt hy
  have h := (oscillatingResponse_bounds x).2
  have h' := (oscillatingResponse_bounds y).2
  have htri : |oscillatingResponse x - oscillatingResponse y| ≤
      |oscillatingResponse x| + |oscillatingResponse y| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (oscillatingResponse x) (-oscillatingResponse y)
  rw [abs_of_nonpos hx₀] at h
  rw [abs_of_nonneg hy₀] at h'
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith only [h, h', htri, hx₀, hy₀]

theorem oscillatingForcing_even (t : ℝ) : oscillatingForcing (-t) = oscillatingForcing t := by
  simp only [oscillatingForcing, cos_neg]

theorem oscillatingForcing_periodic : Periodic oscillatingForcing period := by
  intro t
  simp [oscillatingForcing, period]

theorem oscillatingForcing_lipschitz : LipschitzWith 2 oscillatingForcing := by
  simpa only [mul_one, Function.comp_def, ← oscillatingForcing_apply] using
    oscillatingResponse_lipschitz.comp Real.lipschitzWith_cos

theorem oscillatingForcing_bound (t : ℝ) : |oscillatingForcing t| ≤ 5 / 4 := by
  rw [oscillatingForcing_apply]
  exact (oscillatingResponse_bounds (cos t)).2.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one t)
      (by norm_num : (0 : ℝ) ≤ 5 / 4))

theorem oscillatingForcing_sublevel : ForcingSublevelBound oscillatingForcing 4 12 := by
  apply forcingSublevelBound_of_cosine_lower
  intro t
  rw [oscillatingForcing_apply]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2 / 3 : ℝ) ≤ 3 / 4) (abs_nonneg _)).trans
    (oscillatingResponse_bounds (cos t)).1

theorem oscillatingForcing_mean_zero :
    (∫ t in (0 : ℝ)..period, oscillatingForcing t) = 0 := by
  have hc := oscillatingForcing_lipschitz.continuous
  have hshift : (fun t ↦ oscillatingForcing (t + π)) = fun t ↦ -oscillatingForcing t := by
    funext t
    simp only [oscillatingForcing_apply, cos_add_pi, oscillatingResponse_odd]
  have hi := integral_comp_add_right (a := (0 : ℝ)) (b := π) oscillatingForcing π
  rw [hshift, zero_add, show π + π = period by unfold period; ring, integral_neg] at hi
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π period), ← hi, add_neg_cancel]

theorem oscillatingForcing_zero : oscillatingForcing (π / 2) = 0 := by
  simp only [oscillatingForcing_apply, cos_pi_div_two, oscillatingResponse, zero_mul]

private noncomputable def slopeSequence (c : ℝ) (n : ℕ) : ℝ :=
  exp (-c - (n : ℝ) * (2 * π))

private theorem slopeSequence_mem {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    slopeSequence c n ∈ Ioc 0 1 := by
  refine ⟨exp_pos _, exp_le_one_iff.mpr ?_⟩
  have hn : 0 ≤ (n : ℝ) * (2 * π) := by positivity
  linarith only [hc, hn]

private theorem slopeSequence_tendsto {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (slopeSequence c) atTop (𝓝[Ioc (0 : ℝ) 1] 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hphase : Tendsto (fun n : ℕ ↦ -c - (n : ℝ) * (2 * π)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hn)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot.comp hphase, ?_⟩
  exact Eventually.of_forall (slopeSequence_mem hc)

private theorem slopeSequence_eval (c : ℝ) (n : ℕ) :
    slope (fun u ↦ -oscillatingResponse u) 0 (slopeSequence c n) =
      -(1 + (1 / 4) * sin (-c)) := by
  have hpos : 0 < slopeSequence c n := exp_pos _
  rw [slope_def_field]
  simp only [oscillatingResponse, zero_mul, neg_zero, sub_zero, abs_of_pos hpos]
  have hsin : sin (log (slopeSequence c n)) = sin (-c) := by
    rw [slopeSequence, log_exp]
    exact sin_sub_int_mul_two_pi (-c) (n : ℤ)
  rw [hsin]
  field_simp [hpos.ne']

private theorem oscillatingResponse_no_right_slope (d : ℝ) :
    ¬HasDerivWithinAt (fun u ↦ -oscillatingResponse u) d (Ioc 0 1) 0 := by
  intro hd
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioc 0 1)).mp hd
  have hc (c : ℝ) (hc : 0 ≤ c) : -(1 + (1 / 4) * sin (-c)) = d := by
    apply tendsto_nhds_unique
      (tendsto_const_nhds (f := atTop) (α := ℕ))
    apply (hlim.comp (slopeSequence_tendsto hc)).congr
    exact slopeSequence_eval c
  have h1 := hc (π / 2) pi_div_two_pos.le
  have h2 := hc (3 * π / 2) (by positivity)
  rw [sin_neg, sin_pi_div_two] at h1
  have hs : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  rw [sin_neg, hs] at h2
  linarith only [h1, h2]

/-- The forcing has no finite right derivative at its first zero. -/
theorem oscillatingForcing_no_right_derivative (d : ℝ) :
    ¬HasDerivWithinAt oscillatingForcing d (Ioi (π / 2)) (π / 2) := by
  intro hd
  let φ : ℝ → ℝ := fun x ↦ π / 2 + arcsin x
  have hφ₀ : φ 0 = π / 2 := by simp [φ]
  have hφ' : HasDerivAt φ 1 0 := by
    simpa only [φ, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, sqrt_one, div_one] using
      (hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).const_add (π / 2)
  have hmap : MapsTo φ (Ioc 0 1) (Ioi (π / 2)) := by
    intro x hx
    exact lt_add_of_pos_right _ (arcsin_pos.mpr hx.1)
  have hcomp : HasDerivWithinAt (oscillatingForcing ∘ φ) d (Ioc 0 1) 0 := by
    simpa only [mul_one] using hd.comp_of_eq 0 hφ'.hasDerivWithinAt hmap hφ₀.symm
  apply oscillatingResponse_no_right_slope d
  apply hcomp.congr
  · intro x hx
    simp only [Function.comp_apply, oscillatingForcing_apply, φ, add_comm (π / 2), cos_add_pi_div_two,
      sin_arcsin (by linarith only [hx.1] : -1 ≤ x) hx.2, oscillatingResponse_odd]
  · simp only [Function.comp_apply, hφ₀, oscillatingForcing_zero, oscillatingResponse, zero_mul,
      neg_zero]

/-- Right differentiability at the zero fails in the closed-half-line convention as well. -/
theorem oscillatingForcing_not_differentiableWithin_right :
    ¬DifferentiableWithinAt ℝ oscillatingForcing (Ici (π / 2)) (π / 2) := by
  intro h
  exact oscillatingForcing_no_right_derivative _ (h.hasDerivWithinAt.mono Ioi_subset_Ici_self)

/-- The Section 5 hypotheses do not imply the existence of a right slope at each zero. -/
theorem oscillatingForcing_hypotheses :
    Periodic oscillatingForcing period ∧
    (∀ t, oscillatingForcing (-t) = oscillatingForcing t) ∧
    (∫ t in (0 : ℝ)..period, oscillatingForcing t) = 0 ∧
    (∀ t, |oscillatingForcing t| ≤ 5 / 4) ∧ LipschitzWith 2 oscillatingForcing ∧
    ForcingSublevelBound oscillatingForcing 4 12 ∧
    oscillatingForcing (π / 2) = 0 ∧
    ¬DifferentiableWithinAt ℝ oscillatingForcing (Ici (π / 2)) (π / 2) :=
  ⟨oscillatingForcing_periodic, oscillatingForcing_even, oscillatingForcing_mean_zero,
    oscillatingForcing_bound, oscillatingForcing_lipschitz, oscillatingForcing_sublevel,
    oscillatingForcing_zero, oscillatingForcing_not_differentiableWithin_right⟩

/-- A forcing with the Section 5 bounds can fail to have a right derivative at a zero. -/
theorem exists_admissible_forcing_without_right_derivative :
    ∃ g : ℝ → ℝ, Periodic g period ∧
      (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧
      (∀ t, |g t| ≤ 2) ∧ LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      g (π / 2) = 0 ∧ ¬DifferentiableWithinAt ℝ g (Ici (π / 2)) (π / 2) := by
  obtain ⟨hper, heven, hmean, hbound, hlip, hsub, hzero, hside⟩ := oscillatingForcing_hypotheses
  exact ⟨oscillatingForcing, hper, heven, hmean,
    fun t ↦ (hbound t).trans (by norm_num), hlip, hsub, hzero, hside⟩

end Josephson

module

public import Josephson.AlignedBesselPhase
import Josephson.SubsequenceQuadraticBlowup
import Josephson.SubsequenceStationaryPhase
import Mathlib.Tactic

/-! The zero-order Bessel limit from a subsequential blowup at the central zero. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval NNReal Topology

namespace Josephson

/-- A linear rescaled forcing limit gives the centered Fresnel limit on
either side, for any Lipschitz complex amplitude. -/
theorem tendsto_centered_half_of_linear_blowup {g : ℝ → ℝ} {A : ℝ → ℂ} {L LA : ℝ≥0}
    {m₀ d : ℝ} (hg : LipschitzWith L g) (hA : LipschitzWith LA A)
    (hg₀ : g (π / 2) = 0) (hm₀ : 0 < m₀)
    (hlower : ∀ u : ℝ, |u| ≤ π / 2 → m₀ * |u| ≤ |g (π / 2 + u)|)
    (hd : 0 < d) {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hblowup : ∀ y : ℝ, Tendsto (fun n ↦ √(z n) * g (π / 2 + y / √(z n)))
      atTop (𝓝 (-d * y))) {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun n ↦ (√(z n) : ℂ) * ∫ u in (0 : ℝ)..π / 2, A (π / 2 + s * u) *
      Complex.exp (Complex.I *
        ((z n * (responsePrimitive g (π / 2 + s * u) - responsePrimitive g (π / 2)) : ℝ) : ℂ)))
      atTop (𝓝 (stationarySideCoefficient A (π / 2) (-d))) := by
  let c : ℝ := π / 2
  have hc : 0 < c := half_pos pi_pos
  have hP := responsePrimitive_deriv hg.continuous
  let P : ℝ → ℝ := fun u ↦ responsePrimitive g (c + s * u)
  let F : ℝ → ℝ := fun u ↦ s * g (c + s * u)
  have hP' (u : ℝ) : HasDerivAt P (F u) u := by
    have hshift := ((hasDerivAt_id u).const_mul s).const_add c
    have h := (hP (c + s * u)).comp u hshift
    convert h using 1
    · rfl
    · simp [F, mul_comm]
  have hF : LipschitzWith L F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hg.dist_le_mul (c + s * x) (c + s * y)
    simp only [Real.dist_eq] at h
    rw [show c + s * x - (c + s * y) = s * (x - y) by ring,
      abs_mul, hs, one_mul] at h
    rw [Real.dist_eq, Real.dist_eq]
    change |s * g (c + s * x) - s * g (c + s * y)| ≤ _
    rw [← mul_sub, abs_mul, hs, one_mul]
    exact h
  have hl (u : ℝ) (hu : u ∈ Icc 0 c) : m₀ * u ≤ |F u| := by
    change m₀ * u ≤ |s * g (c + s * u)|
    rw [abs_mul, hs, one_mul]
    have hu' : |s * u| = u := by rw [abs_mul, hs, one_mul, abs_of_nonneg hu.1]
    have hub : |s * u| ≤ π / 2 := by rw [hu']; exact hu.2
    simpa only [hu'] using hlower (s * u) hub
  have hs₂ : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hquad (y : ℝ) (_ : 0 ≤ y) :
      Tendsto (fun n ↦ z n * (P (y / √(z n)) - P 0)) atTop (𝓝 (-d * y ^ 2 / 2)) := by
    have h := tendsto_subsequence_quadratic_blowup hz hP hg hg₀ hblowup (s * y)
    have he : -d * (s * y) ^ 2 / 2 = -d * y ^ 2 / 2 := by rw [mul_pow, hs₂, one_mul]
    rw [he] at h
    simpa only [P, mul_zero, add_zero, ← mul_div_assoc] using h
  have harg : LipschitzWith 1 (fun x : ℝ ↦ c + s * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show c + s * x - (c + s * y) = s * (x - y) by ring, abs_mul, hs, one_mul]
  have hA' : LipschitzWith LA (fun x ↦ A (c + s * x)) := by
    simpa only [Function.comp_def, mul_one] using hA.comp harg
  have h := subsequence_stationary_phase_right hc hm₀ hP' hF.lipschitzOnWith
    hA'.lipschitzOnWith hl hzTop (neg_ne_zero.mpr hd.ne') hquad
  simpa only [P, stationarySideCoefficient, mul_zero, add_zero, c] using h

/-- A rescaled linear forcing limit at the central zero gives a Fresnel
limit for the real Bessel integral along phase-aligned frequencies. -/
theorem tendsto_aligned_bessel_of_linear_blowup {g : ℝ → ℝ} {L : ℝ≥0} {m₀ d : ℝ}
    (hg : LipschitzWith L g) (hper : Periodic g period)
    (hzero : (∫ t in (0 : ℝ)..period, g t) = 0) (heven : ∀ t, g (-t) = g t)
    (hg₀ : g (π / 2) = 0) (hm₀ : 0 < m₀)
    (hlower : ∀ u : ℝ, |u| ≤ π / 2 → m₀ * |u| ≤ |g (π / 2 + u)|)
    (hd : 0 < d) {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (halign : ∀ n, Complex.exp (Complex.I *
      ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ)) = 1)
    (hblowup : ∀ y : ℝ, Tendsto (fun n ↦ √(z n) * g (π / 2 + y / √(z n)))
      atTop (𝓝 (-d * y))) :
    Tendsto (fun n ↦ √(z n) * forcedBesselJ g 0 (-(z n))) atTop (𝓝 (1 / √(π * d))) := by
  let A : ℝ → ℂ := fun _ ↦ 1
  have hside (s : ℝ) (hs : |s| = 1) :
      Tendsto (fun n ↦ centeredBesselHalf g s (z n)) atTop (𝓝 (stationarySideCoefficient A 0 (-d))) := by
    have ht := tendsto_centered_half_of_linear_blowup hg (LipschitzWith.const (1 : ℂ))
      hg₀ hm₀ hlower hd hz hzTop hblowup hs
    simpa only [centeredBesselHalf, A, stationarySideCoefficient, one_mul] using ht
  have hsum := (hside (-1) (by norm_num)).add (hside 1 (by norm_num))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hsum
  have hscaled := hre.div_const π
  rw [show _ = 1 / √(π * d) from aligned_stationary_coefficient hd] at hscaled
  refine hscaled.congr' (Eventually.of_forall fun n ↦ ?_)
  simpa only [Function.comp_apply] using
    (sqrt_mul_forcedBesselJ_eq_centered_halves hg.continuous hper hzero heven (z n) (halign n)).symm

end Josephson

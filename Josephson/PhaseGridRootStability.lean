module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Localization of zeros under a uniform perturbation of a function with slope bounded away from zero. -/

@[expose] public section

open Set

namespace Josephson

/-- A uniform perturbation of an increasing function with slope at least `a`
has a zero within distance `E / a` of its zero whenever the full search interval
extends farther on both sides. Every perturbed zero in the search interval obeys
the same distance bound. -/
theorem root_stability_of_derivative_ge {H B B' : ℝ → ℝ} {y d a E : ℝ}
    (hH : ContinuousOn H (Icc (y - d) (y + d))) (ha : 0 < a)
    (hE : 0 ≤ E) (hEd : E < a * d) (hB₀ : B y = 0)
    (hB : ∀ x ∈ Icc (y - d) (y + d), HasDerivAt B (B' x) x)
    (hslope : ∀ x ∈ Icc (y - d) (y + d), a ≤ B' x)
    (herr : ∀ x ∈ Icc (y - d) (y + d), |H x - B x| ≤ E) :
    (∃ z ∈ Icc (y - E / a) (y + E / a), H z = 0) ∧
      ∀ z ∈ Icc (y - d) (y + d), H z = 0 → |z - y| ≤ E / a := by
  let s := Icc (y - d) (y + d)
  have hlinear (x : ℝ) (hx : x ∈ s) (w : ℝ) (hw : w ∈ s) (hxw : x ≤ w) :
      a * (w - x) ≤ B w - B x :=
    (convex_Icc (y - d) (y + d)).mul_sub_le_image_sub_of_le_deriv
      (HasDerivAt.continuousOn hB)
      (fun t ht ↦ (hB t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hB t (interior_subset ht)).deriv ▸ hslope t (interior_subset ht))
      x hx w hw hxw
  have hrad : 0 ≤ E / a := div_nonneg hE ha.le
  have hrad_lt : E / a < d := (div_lt_iff₀ ha).2 (by linarith only [hEd])
  have hd : 0 ≤ d := hrad.trans hrad_lt.le
  have hy : y ∈ s := ⟨by linarith only [hd], by linarith only [hd]⟩
  let l := y - E / a
  let r := y + E / a
  have hly : l ≤ y := sub_le_self _ hrad
  have hyr : y ≤ r := le_add_of_nonneg_right hrad
  have hl : l ∈ s := ⟨by dsimp only [l]; linarith only [hrad_lt],
    hly.trans hy.2⟩
  have hr : r ∈ s := ⟨hy.1.trans hyr, by dsimp only [r]; linarith only [hrad_lt]⟩
  have hscale : a * (E / a) = E := mul_div_cancel₀ _ ha.ne'
  constructor
  · have hsmall : Icc l r ⊆ s := Icc_subset_Icc hl.1 hr.2
    have hBl : B l ≤ -E := by
      have h := hlinear l hl y hy hly
      change a * (y - (y - E / a)) ≤ B y - B l at h
      rw [sub_sub_cancel, hscale, hB₀] at h
      linarith only [h]
    have hBr : E ≤ B r := by
      have h := hlinear y hy r hr hyr
      change a * (y + E / a - y) ≤ B r - B y at h
      rwa [add_sub_cancel_left, hscale, hB₀, sub_zero] at h
    have hl₀ : H l ≤ 0 := by linarith only [(abs_le.mp (herr l hl)).2, hBl]
    have hr₀ : 0 ≤ H r := by linarith only [(abs_le.mp (herr r hr)).1, hBr]
    exact intermediate_value_Icc (hly.trans hyr) (hH.mono hsmall)
      (show (0 : ℝ) ∈ Icc (H l) (H r) from ⟨hl₀, hr₀⟩)
  · intro z hz hz₀
    have hBz : |B z| ≤ E := by simpa only [hz₀, zero_sub, abs_neg] using herr z hz
    rcases le_total y z with hyz | hzy
    · rw [abs_of_nonneg (sub_nonneg.2 hyz)]
      apply (le_div_iff₀ ha).2
      linarith only [hlinear y hy z hz hyz, hB₀, (abs_le.mp hBz).2]
    · rw [abs_of_nonpos (sub_nonpos.2 hzy)]
      apply (le_div_iff₀ ha).2
      linarith only [hlinear z hz y hy hzy, hB₀, (abs_le.mp hBz).1]

/-- A uniform perturbation of a function with a uniformly positive or uniformly
negative derivative has a nearby zero and no zeros farther than `E / a` within
the search interval. -/
theorem root_stability_of_derivative_bound {H B B' : ℝ → ℝ} {y d a E : ℝ}
    (hH : ContinuousOn H (Icc (y - d) (y + d))) (ha : 0 < a)
    (hE : 0 ≤ E) (hEd : E < a * d) (hB₀ : B y = 0)
    (hB : ∀ x ∈ Icc (y - d) (y + d), HasDerivAt B (B' x) x)
    (hslope : (∀ x ∈ Icc (y - d) (y + d), a ≤ B' x) ∨
      (∀ x ∈ Icc (y - d) (y + d), B' x ≤ -a))
    (herr : ∀ x ∈ Icc (y - d) (y + d), |H x - B x| ≤ E) :
    (∃ z ∈ Icc (y - E / a) (y + E / a), H z = 0) ∧
      ∀ z ∈ Icc (y - d) (y + d), H z = 0 → |z - y| ≤ E / a := by
  rcases hslope with hinc | hdec
  · exact root_stability_of_derivative_ge hH ha hE hEd hB₀ hB hinc herr
  · have hBneg (x : ℝ) (hx : x ∈ Icc (y - d) (y + d)) :
        HasDerivAt (fun t ↦ -B t) (-B' x) x := (hB x hx).neg
    have hinc (x : ℝ) (hx : x ∈ Icc (y - d) (y + d)) : a ≤ -B' x := by
      linarith only [hdec x hx]
    have hnegerr (x : ℝ) (hx : x ∈ Icc (y - d) (y + d)) : |-H x - -B x| ≤ E := by
      rw [show -H x - -B x = -(H x - B x) by ring, abs_neg]
      exact herr x hx
    simpa only [neg_eq_zero] using
      root_stability_of_derivative_ge (H := fun t ↦ -H t) (B := fun t ↦ -B t)
        hH.neg ha hE hEd (neg_eq_zero.2 hB₀) hBneg hinc hnegerr

end Josephson

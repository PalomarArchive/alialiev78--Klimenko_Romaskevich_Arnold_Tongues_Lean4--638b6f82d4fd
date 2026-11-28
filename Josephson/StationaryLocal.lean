module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Josephson.QuadraticStationaryPhase
import Josephson.StationaryMorse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! One-sided stationary phase at a nondegenerate endpoint. -/

@[expose] public section

open Filter Set
open scoped Interval Topology

namespace Josephson

private theorem stationary_coefficient {d : ℝ} (hd : d ≠ 0) :
    (√(|d| / 2))⁻¹ * (√Real.pi / 2) = √(Real.pi / (2 * |d|)) := by
  have h : 0 < |d| := abs_pos.mpr hd
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, inv_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ |d| / 2),
    Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / (2 * |d|))]
  field_simp

private theorem stationary_phase_right_of_chart {P : ℝ → ℝ} {A : ℝ → ℂ} {t : ℝ}
    (hP : Continuous P) (hA : ContDiff ℝ 1 A) (hnon : deriv (deriv P) t ≠ 0)
    (chart : OpenPartialHomeomorph ℝ ℝ) (hzero : 0 ∈ chart.source) (hc0 : chart 0 = 0)
    (hcderiv : HasDerivAt chart (√(|deriv (deriv P) t| / 2)) 0)
    (hinv : ContDiffOn ℝ 2 chart.symm chart.target)
    (hmono : StrictMonoOn chart chart.source)
    (hphase : ∀ u ∈ chart.source,
      P (t + u) = P t + Real.sign (deriv (deriv P) t) * (chart u)^2) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
          Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          ∫ s in t..t + ε, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) atTop
        (𝓝 (A t * (↑(√(Real.pi / (2 * |deriv (deriv P) t|))) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign (deriv (deriv P) t) * (Real.pi / 4) : ℝ) : ℂ)))) := by
  let σ := Real.sign (deriv (deriv P) t)
  have ht0 : 0 ∈ chart.target := hc0 ▸ chart.map_source hzero
  have hi0 : chart.symm 0 = 0 := by simpa only [hc0] using chart.left_inv hzero
  have hjac : deriv chart.symm 0 = (√(|deriv (deriv P) t| / 2))⁻¹ := by
    apply HasDerivAt.deriv
    apply chart.hasDerivAt_symm ht0
    · positivity
    · simpa only [hi0] using hcderiv
  obtain ⟨l, r, ⟨hl, hr⟩, hrng⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (chart.open_target.mem_nhds ht0)
  have hall : chart.source ∩ chart ⁻¹' Ioo l r ∈ 𝓝 (0 : ℝ) := by
    refine inter_mem (chart.open_source.mem_nhds hzero) ?_
    apply (chart.continuousAt hzero).preimage_mem_nhds
    simpa only [hc0] using Ioo_mem_nhds hl hr
  obtain ⟨l', δ, ⟨hl', hδ⟩, hdom⟩ := mem_nhds_iff_exists_Ioo_subset.mp hall
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  have hε' := hdom (show ε ∈ Ioo l' δ from ⟨hl'.trans hε.1, hε.2⟩)
  let R := chart ε
  have hR : 0 < R := hc0 ▸ hmono hzero hε'.1 hε.1
  have hinc : Icc 0 R ⊆ chart.target :=
    fun u hu ↦ hrng ⟨hl.trans_le hu.1, hu.2.trans_lt hε'.2.2⟩
  have huIcc : [[(0 : ℝ), R]] ⊆ chart.target := by
    rwa [uIcc_of_le hR.le]
  let ψ : ℝ → ℝ := fun u ↦ t + chart.symm u
  let B : ℝ → ℂ := fun u ↦ (↑(deriv chart.symm u) : ℂ) * A (ψ u)
  have hψ0 : ψ 0 = t := by simp [ψ, hi0]
  have hψR : ψ R = t + ε := by simp [ψ, R, chart.left_inv hε'.1]
  have hdInv : ContDiffOn ℝ 1 (deriv chart.symm) chart.target :=
    hinv.deriv_of_isOpen chart.open_target (by decide)
  have hψ : ContDiffOn ℝ 1 ψ chart.target := contDiffOn_const.add (hinv.of_le (by decide))
  have hB : ContDiffOn ℝ 1 B (Icc 0 R) := by
    apply ContDiffOn.mono _ hinc
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hdInv).mul (hA.comp_contDiffOn hψ)
  have hphase' (u : ℝ) (hu : u ∈ [[(0 : ℝ), R]]) : P (ψ u) = P t + σ * u^2 := by
    simpa only [ψ, σ, chart.right_inv (huIcc hu)] using
      hphase (chart.symm u) (chart.map_target (huIcc hu))
  have hi (z : ℝ) :
      (∫ s in t..t + ε, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) *
        ∫ u in (0 : ℝ)..R, B u * Complex.exp
          (Complex.I * ((z * (σ * u^2) : ℝ) : ℂ)) := by
    let g : ℝ → ℂ := fun s ↦ A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))
    have hg : Continuous g :=
      hA.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hP))))
    have hsubst :=
      intervalIntegral.integral_deriv_smul_comp
        (f := ψ) (f' := deriv chart.symm) (a := (0 : ℝ)) (b := R)
        (fun u hu ↦ ((hinv.differentiableOn (by decide) u (huIcc hu)).differentiableAt
          (chart.open_target.mem_nhds (huIcc hu))).hasDerivAt.const_add t)
        (hdInv.continuousOn.mono huIcc) hg
    rw [hψ0, hψR] at hsubst
    rw [← hsubst, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only [Function.comp_def, g, B]
    rw [hphase' u hu, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.real_smul]
    ring
  have hnorm (z : ℝ) :
      (↑(√z) : ℂ) * Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          (∫ s in t..t + ε, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) =
      (↑(√z) : ℂ) * ∫ u in (0 : ℝ)..R, B u * Complex.exp
        (Complex.I * ((z * (σ * u^2) : ℝ) : ℂ)) := by
    rw [hi, mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
    rw [neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  have hcoeff :
      B 0 * (↑(√Real.pi / 2) : ℂ) =
        A t * (↑(√(Real.pi / (2 * |deriv (deriv P) t|))) : ℂ) := by
    dsimp only [B]
    rw [hψ0, hjac, ← stationary_coefficient hnon, Complex.ofReal_mul]
    ring
  simp_rw [hnorm]
  by_cases hp : 0 < deriv (deriv P) t
  · have hσ : σ = 1 := Real.sign_of_pos hp
    simp only [← show σ = Real.sign (deriv (deriv P) t) from rfl, hσ, one_mul]
    have hp' := quadratic_stationary_phase_pos hR hB
    rw [← mul_assoc, hcoeff, mul_comm (↑(Real.pi / 4) : ℂ)] at hp'
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc] using hp'
  · have hn : deriv (deriv P) t < 0 := lt_of_le_of_ne (le_of_not_gt hp) hnon
    have hσ : σ = -1 := Real.sign_of_neg hn
    simp only [← show σ = Real.sign (deriv (deriv P) t) from rfl, hσ, neg_one_mul]
    have hn' := quadratic_stationary_phase_neg hR hB
    rw [← mul_assoc, hcoeff, mul_comm (↑(-(Real.pi / 4)) : ℂ)] at hn'
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, mul_assoc,
      neg_mul, mul_neg] using hn'

private theorem stationary_deriv_reflect (P : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun s ↦ P (-s))) (-t) = deriv (deriv P) t := by
  have hderiv : deriv (fun s ↦ P (-s)) = -(fun s ↦ deriv P (-s)) :=
    funext (fun s ↦ deriv_comp_neg P s)
  simp only [hderiv, deriv.neg, deriv_comp_neg, neg_neg]

/-- One-sided stationary phase on the right of a nondegenerate critical point.
The theorem applies to every sufficiently short interval with the critical point as left endpoint. -/
theorem stationary_phase_right {P : ℝ → ℝ} {A : ℝ → ℂ} {t : ℝ}
    (hP : ContDiff ℝ 4 P) (hA : ContDiff ℝ 1 A)
    (hcrit : deriv P t = 0) (hnon : deriv (deriv P) t ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
          Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          ∫ s in t..t + ε, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) atTop
        (𝓝 (A t * (↑(√(Real.pi / (2 * |deriv (deriv P) t|))) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign (deriv (deriv P) t) * (Real.pi / 4) : ℝ) : ℂ)))) := by
  obtain ⟨chart, hzero, hc0, hcderiv, _, hinv, hmono, _, hphase⟩ :=
    exists_stationary_morse_chart hP hcrit hnon
  refine stationary_phase_right_of_chart hP.continuous hA hnon chart hzero hc0 hcderiv hinv hmono
    (fun u hu ↦ ?_)
  have hσ : (if 0 < deriv (deriv P) t then (1 : ℝ) else -1) = Real.sign (deriv (deriv P) t) := by
    rcases lt_or_gt_of_ne hnon with h | h
    · rw [ite_eq_right h.not_gt, Real.sign_of_neg h]
    · rw [ite_eq_left h, Real.sign_of_pos h]
  simpa only [hσ] using hphase u hu

/-- One-sided stationary phase on the left of a nondegenerate critical point.
The integration interval is oriented from left to right. -/
theorem stationary_phase_left {P : ℝ → ℝ} {A : ℝ → ℂ} {t : ℝ}
    (hP : ContDiff ℝ 4 P) (hA : ContDiff ℝ 1 A)
    (hcrit : deriv P t = 0) (hnon : deriv (deriv P) t ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
          Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          ∫ s in t - ε..t, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) atTop
        (𝓝 (A t * (↑(√(Real.pi / (2 * |deriv (deriv P) t|))) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign (deriv (deriv P) t) * (Real.pi / 4) : ℝ) : ℂ)))) := by
  have hP' : ContDiff ℝ 4 (fun s ↦ P (-s)) := hP.comp contDiff_id.neg
  have hA' : ContDiff ℝ 1 (fun s ↦ A (-s)) := hA.comp contDiff_id.neg
  have hcrit' : deriv (fun s ↦ P (-s)) (-t) = 0 := by
    simp only [deriv_comp_neg, neg_neg, hcrit, neg_zero]
  have hnon' : deriv (deriv (fun s ↦ P (-s))) (-t) ≠ 0 := by
    simpa only [stationary_deriv_reflect] using hnon
  obtain ⟨δ, hδ, h⟩ := stationary_phase_right hP' hA' hcrit' hnon'
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  have hi (z : ℝ) :
      (∫ s in -t..-t + ε, A (-s) * Complex.exp (Complex.I * ((z * P (-s) : ℝ) : ℂ))) =
        ∫ s in t - ε..t, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ)) := by
    simpa only [neg_neg, neg_add, sub_eq_add_neg] using
      intervalIntegral.integral_comp_neg (a := -t) (b := -t + ε)
        (fun s ↦ A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ)))
  simpa only [neg_neg, hi, stationary_deriv_reflect] using h ε hε

end Josephson

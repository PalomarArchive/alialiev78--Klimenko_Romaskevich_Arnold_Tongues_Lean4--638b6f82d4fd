module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Josephson.Fresnel
import Josephson.StationaryInnerScale
import Josephson.StationaryLinearTail
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! One-sided stationary phase with Lipschitz derivative and amplitude. -/

@[expose] public section

open Filter Real Set
open scoped Interval NNReal Topology

namespace Josephson

private theorem stationaryLinearLowerBound {F : ℝ → ℝ} {m : ℝ}
    (hcrit : F 0 = 0) (hslope : HasDerivWithinAt F m (Ici 0) 0) (hm : m ≠ 0) :
    ∃ δ > 0, ∀ x ∈ Ico 0 δ, (|m| / 2) * x ≤ |F x| := by
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hslope
  rw [Ici_sdiff_left] at hlim
  have hm' : 0 < |m| / 2 := half_pos (abs_pos.mpr hm)
  have he := (Metric.tendsto_nhds.mp hlim) (|m| / 2) hm'
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with h | h
  · simp [← h]
  have hclose : |F x / x - m| < |m| / 2 := by
    simpa only [Set.mem_ofPred_eq, Real.dist_eq, slope_def_field, hcrit, sub_zero] using hsub ⟨h, hx.2⟩
  have hlo : |m| / 2 ≤ |F x / x| := by
    have hdist : |m| - |F x / x| ≤ |m - F x / x| := by
      simpa only [Real.norm_eq_abs] using norm_sub_norm_le m (F x / x)
    rw [abs_sub_comm] at hdist
    linarith only [hdist, hclose]
  rwa [abs_div, abs_of_pos h, le_div_iff₀ h] at hlo

private theorem stationaryFresnelScale {m : ℝ} (hm : m ≠ 0) :
    (√(|m| / 2))⁻¹ * (√π / 2) = √(π / (2 * |m|)) := by
  have h : 0 < |m| := abs_pos.mpr hm
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [mul_pow, inv_pow, div_pow, sq_sqrt (by positivity : 0 ≤ |m| / 2),
    sq_sqrt pi_pos.le, sq_sqrt (by positivity : 0 ≤ π / (2 * |m|))]
  field_simp

/-- The Fresnel limit for a quadratic coefficient of either sign. -/
theorem tendsto_stationaryQuadraticIntegral {m : ℝ} (hm : m ≠ 0) (a : ℂ) :
    Tendsto (fun R : ℝ ↦ a * ∫ y in (0 : ℝ)..R,
      Complex.exp (Complex.I * ((m * y^2 / 2 : ℝ) : ℂ))) atTop
      (𝓝 (a * (↑(√(π / (2 * |m|))) : ℂ) *
        Complex.exp (Complex.I * ((Real.sign m * (π / 4) : ℝ) : ℂ)))) := by
  let k := √(|m| / 2)
  let σ := Real.sign m
  let f : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * ((σ * y^2 : ℝ) : ℂ))
  have hk : 0 < k := sqrt_pos.mpr (half_pos (abs_pos.mpr hm))
  have hmk : σ * k^2 = m / 2 := by
    dsimp only [k, σ]
    rw [sq_sqrt (by positivity)]
    rcases lt_or_gt_of_ne hm with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]
      ring
    · rw [Real.sign_of_pos h, abs_of_pos h]
      ring
  have hphase (y : ℝ) : Complex.exp (Complex.I * ((m * y^2 / 2 : ℝ) : ℂ)) =
      f (k * y) := by
    have h : m * y^2 / 2 = σ * (k * y)^2 := by
      rw [mul_pow, ← mul_assoc, hmk]
      ring
    simp only [f, h]
  have hFresnel : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..R, f y) atTop
      (𝓝 ((↑(√π / 2) : ℂ) * Complex.exp (Complex.I * ((σ * (π / 4) : ℝ) : ℂ)))) := by
    rcases lt_or_gt_of_ne hm with h | h
    · have hs : σ = -1 := Real.sign_of_neg h
      simpa only [f, hs, neg_one_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_pow, mul_neg,
        neg_mul, mul_comm (Complex.I) (↑(π / 4) : ℂ)] using tendsto_fresnel_neg
    · have hs : σ = 1 := Real.sign_of_pos h
      simpa only [f, hs, one_mul, Complex.ofReal_pow, mul_comm (Complex.I) (↑(π / 4) : ℂ)] using
        tendsto_fresnel_pos
  have hscale : Tendsto (fun R : ℝ ↦ k * R) atTop atTop :=
    tendsto_id.const_mul_atTop hk
  have h := ((hFresnel.comp hscale).const_mul ((k⁻¹ : ℝ) : ℂ)).const_mul a
  simp_rw [hphase, intervalIntegral.integral_comp_mul_left f hk.ne', mul_zero, Complex.real_smul]
  have hconstant : ((k⁻¹ : ℝ) : ℂ) * (↑(√π / 2) : ℂ) = (↑(√(π / (2 * |m|))) : ℂ) := by
    exact_mod_cast stationaryFresnelScale hm
  simpa only [Function.comp_apply, ← mul_assoc, hconstant] using h


/-- Combine convergence on each rescaled finite interval with a tail bound
that is uniform in the frequency and the location of the cutoff. -/
theorem tendsto_of_stationaryCutoff {ι : Type*} {l : Filter ι} {freq : ι → ℝ}
    {G : ℝ → ℝ → ℂ} {M : ℝ → ℂ}
    (hfreq : Tendsto freq l atTop)
    {d C : ℝ} {L : ℂ} (hd : 0 < d) (hG : ∀ z, ContinuousOn (G z) (Icc 0 d))
    (hTail : ∀ u ∈ Ioc 0 d, ∀ z > 0, ‖∫ x in u..d, G z x‖ ≤ C / (z * u))
    (hInner : ∀ R > 0, Tendsto (fun i ↦ (↑(√(freq i)) : ℂ) *
      ∫ x in (0 : ℝ)..R / √(freq i), G (freq i) x) l (𝓝 (M R)))
    (hM : Tendsto M atTop (𝓝 L)) :
    Tendsto (fun i ↦ (↑(√(freq i)) : ℂ) * ∫ x in (0 : ℝ)..d, G (freq i) x) l (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he' : 0 < e / 3 := by positivity
  have hC : Tendsto (fun R : ℝ ↦ C / R) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C
  have hCR : ∀ᶠ R : ℝ in atTop, C / R < e / 3 := by
    exact hC.eventually_lt_const he'
  obtain ⟨R, hR, hCR, hRM⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hCR.and (Metric.tendsto_nhds.mp hM _ he'))).exists
  have hZ := ((Real.tendsto_sqrt_atTop.const_mul_atTop hd).comp hfreq).eventually_ge_atTop R
  have hI := Metric.tendsto_nhds.mp (hInner R hR) _ he'
  filter_upwards [hfreq.eventually (eventually_gt_atTop (0 : ℝ)), hZ, hI] with i hz hZ hI
  let z := freq i
  have hs : 0 < √z := sqrt_pos.mpr hz
  let u := R / √z
  have hu : 0 < u := div_pos hR hs
  have hud : u ≤ d := (div_le_iff₀ hs).mpr (by simpa only [Function.comp_apply, z, mul_comm] using hZ)
  have hfirst := (hG z).mono (Icc_subset_Icc_right hud)
  have hlast := (hG z).mono (Icc_subset_Icc_left hu.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hfirst.intervalIntegrable_of_Icc hu.le) (hlast.intervalIntegrable_of_Icc hud)
  have hdist : dist ((↑(√z) : ℂ) * ∫ x in (0 : ℝ)..d, G z x)
      ((↑(√z) : ℂ) * ∫ x in (0 : ℝ)..u, G z x) ≤ C / R := by
    rw [dist_eq_norm, ← hsplit, mul_add, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (hTail u ⟨hu, hud⟩ z hz) hs.le).trans_eq ?_
    have heq : z * u = √z * R := by
      dsimp only [u]
      nth_rw 1 [show z = √z ^ 2 from (sq_sqrt hz.le).symm]
      field_simp
    rw [heq]
    field_simp
  calc
    _ ≤ dist ((↑(√z) : ℂ) * ∫ x in (0 : ℝ)..d, G z x)
          ((↑(√z) : ℂ) * ∫ x in (0 : ℝ)..u, G z x) +
        (dist ((↑(√z) : ℂ) * ∫ x in (0 : ℝ)..u, G z x) (M R) + dist (M R) L) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    _ < e := by linarith only [hdist, hCR, hI, hRM]


private theorem tendsto_stationaryCentered {P F : ℝ → ℝ} {A : ℝ → ℂ} {m d C : ℝ}
    (hd : 0 < d) (hP : ∀ x, HasDerivAt P (F x) x)
    (hF : ContinuousOn F (Icc 0 d)) (hA : ContinuousOn A (Icc 0 d))
    (hcrit : F 0 = 0) (hslope : HasDerivWithinAt F m (Ici 0) 0) (hm : m ≠ 0)
    (hTail : ∀ u ∈ Ioc 0 d, ∀ z > 0,
      ‖∫ x in u..d, A x * Complex.exp (Complex.I * ((z * (P x - P 0) : ℝ) : ℂ))‖ ≤ C / (z * u)) :
    Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) * ∫ x in (0 : ℝ)..d,
      A x * Complex.exp (Complex.I * ((z * (P x - P 0) : ℝ) : ℂ))) atTop
      (𝓝 (A 0 * (↑(√(π / (2 * |m|))) : ℂ) *
        Complex.exp (Complex.I * ((Real.sign m * (π / 4) : ℝ) : ℂ)))) := by
  let G (z x : ℝ) := A x * Complex.exp (Complex.I * ((z * (P x - P 0) : ℝ) : ℂ))
  let M (R : ℝ) := A 0 * ∫ y in (0 : ℝ)..R,
    Complex.exp (Complex.I * ((m * y^2 / 2 : ℝ) : ℂ))
  have hG (z : ℝ) : ContinuousOn (G z) (Icc 0 d) := by
    have hc : Continuous P := continuous_iff_continuousAt.mpr (fun x ↦ (hP x).continuousAt)
    exact hA.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (hc.continuousOn.sub continuousOn_const)))))
  refine tendsto_of_stationaryCutoff (G := G) (M := M) (freq := id) tendsto_id hd hG hTail ?_
    (tendsto_stationaryQuadraticIntegral hm (A 0))
  intro R hR
  have h := tendsto_stationary_inner_scale hd hR.le (fun x _ ↦ hP x) hF hcrit hslope hA
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  simpa only [G, id_eq, Complex.real_smul, zero_div] using
    intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := R) (G z) (sqrt_pos.mpr hz).ne'

private theorem integral_center_phase (z p : ℝ) (P : ℝ → ℝ) (A : ℝ → ℂ) (a b : ℝ) :
    (∫ x in a..b, A x * Complex.exp (Complex.I * ((z * (P x - p) : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((z * p : ℝ) : ℂ)) *
        ∫ x in a..b, A x * Complex.exp (Complex.I * ((z * P x : ℝ) : ℂ)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [mul_sub, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, neg_mul]
  ring

/-- Right-sided stationary phase at a critical point with a nonzero one-sided
derivative of the phase derivative. The phase derivative and amplitude are
Lipschitz on a fixed right-hand interval. -/
theorem lipschitz_stationary_phase_right {P F : ℝ → ℝ} {A : ℝ → ℂ} {t r m : ℝ}
    {LF LA : ℝ≥0} (hr : 0 < r) (hP : ∀ x, HasDerivAt P (F x) x)
    (hF : LipschitzOnWith LF F (Icc t (t + r))) (hA : LipschitzOnWith LA A (Icc t (t + r)))
    (hcrit : F t = 0) (hslope : HasDerivWithinAt F m (Ici t) t) (hm : m ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
          Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          ∫ s in t..t + ε, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) atTop
        (𝓝 (A t * (↑(√(π / (2 * |m|))) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign m * (π / 4) : ℝ) : ℂ)))) := by
  let P₀ := fun u : ℝ ↦ P (t + u)
  let F₀ := fun u : ℝ ↦ F (t + u)
  let A₀ := fun u : ℝ ↦ A (t + u)
  have hMap : MapsTo (fun u : ℝ ↦ t + u) (Icc 0 r) (Icc t (t + r)) :=
    fun u hu ↦ ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hshift : LipschitzOnWith 1 (fun u : ℝ ↦ t + u) (Icc 0 r) :=
    (isometry_add_left t).lipschitzWith.lipschitzOnWith
  have hF₀ : LipschitzOnWith LF F₀ (Icc 0 r) := by
    simpa only [mul_one, Function.comp_def, F₀] using hF.comp hshift hMap
  have hA₀ : LipschitzOnWith LA A₀ (Icc 0 r) := by
    simpa only [mul_one, Function.comp_def, A₀] using hA.comp hshift hMap
  have hP₀ (u : ℝ) : HasDerivAt P₀ (F₀ u) u := (hP (t + u)).comp_const_add t u
  have hcrit₀ : F₀ 0 = 0 := by simpa only [F₀, add_zero] using hcrit
  have hslope₀ : HasDerivWithinAt F₀ m (Ici 0) 0 := by
    have hmap : MapsTo (fun u : ℝ ↦ t + u) (Ici 0) (Ici t) :=
      fun u hu ↦ by exact le_add_of_nonneg_right hu
    simpa only [Function.comp_def, id_eq, F₀, one_smul] using
      hslope.scomp_of_eq (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_add t).hasDerivWithinAt)
        hmap (add_zero t).symm
  obtain ⟨δ, hδ, hlow⟩ := stationaryLinearLowerBound hcrit₀ hslope₀ hm
  refine ⟨min δ r, lt_min hδ hr, fun ε hε ↦ ?_⟩
  have hεδ := hε.2.trans_le (min_le_left δ r)
  have hεr := hε.2.trans_le (min_le_right δ r)
  have hsub : Icc 0 ε ⊆ Icc 0 r := Icc_subset_Icc_right hεr.le
  have hP' (x : ℝ) : HasDerivAt (fun x ↦ P₀ x - P₀ 0) (F₀ x) x :=
    (hP₀ x).sub_const (P₀ 0)
  obtain ⟨C, _, hTail⟩ := exists_stationaryLinearTail_bound hε.1
    (half_pos (abs_pos.mpr hm)) hP' (hF₀.mono hsub) (hA₀.mono hsub)
    (fun x hx ↦ hlow x ⟨hx.1, hx.2.trans_lt hεδ⟩)
  have h := tendsto_stationaryCentered hε.1 hP₀ (hF₀.continuousOn.mono hsub)
    (hA₀.continuousOn.mono hsub) hcrit₀ hslope₀ hm hTail
  simp only [A₀, add_zero] at h
  refine h.congr (fun z ↦ ?_)
  rw [integral_center_phase, mul_assoc]
  simp only [P₀, add_zero]
  congr 1
  have hshiftIntegral := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := ε)
    (fun s ↦ A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) t
  rw [add_zero] at hshiftIntegral
  rw [hshiftIntegral]

/-- Left-sided stationary phase with a Lipschitz phase derivative and
amplitude. Reflection preserves the one-sided second derivative's sign and the
interval integral's left-to-right orientation. -/
theorem lipschitz_stationary_phase_left {P F : ℝ → ℝ} {A : ℝ → ℂ} {t r m : ℝ}
    {LF LA : ℝ≥0} (hr : 0 < r) (hP : ∀ x, HasDerivAt P (F x) x)
    (hF : LipschitzOnWith LF F (Icc (t - r) t)) (hA : LipschitzOnWith LA A (Icc (t - r) t))
    (hcrit : F t = 0) (hslope : HasDerivWithinAt F m (Iic t) t) (hm : m ≠ 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
          Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          ∫ s in t - ε..t, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ))) atTop
        (𝓝 (A t * (↑(√(π / (2 * |m|))) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign m * (π / 4) : ℝ) : ℂ)))) := by
  let P₀ := fun u : ℝ ↦ P (-u)
  let F₀ := fun u : ℝ ↦ -F (-u)
  let A₀ := fun u : ℝ ↦ A (-u)
  have hMap : MapsTo (fun u : ℝ ↦ -u) (Icc (-t) (-t + r)) (Icc (t - r) t) :=
    fun u hu ↦ ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
  have hreflect : LipschitzOnWith 1 (fun u : ℝ ↦ -u) (Icc (-t) (-t + r)) :=
    isometry_neg.lipschitzWith.lipschitzOnWith
  have hF₀ : LipschitzOnWith LF F₀ (Icc (-t) (-t + r)) := by
    simpa only [mul_one, Function.comp_def, F₀, Pi.neg_apply] using hF.neg.comp hreflect hMap
  have hA₀ : LipschitzOnWith LA A₀ (Icc (-t) (-t + r)) := by
    simpa only [mul_one, Function.comp_def, A₀] using hA.comp hreflect hMap
  have hP₀ (u : ℝ) : HasDerivAt P₀ (F₀ u) u := by
    simpa only [P₀, F₀, zero_sub] using (hP (0 - u)).comp_const_sub 0 u
  have hcrit₀ : F₀ (-t) = 0 := by simp only [F₀, neg_neg, hcrit, neg_zero]
  have hslope₀ : HasDerivWithinAt F₀ m (Ici (-t)) (-t) := by
    have hmap : MapsTo (fun u : ℝ ↦ -u) (Ici (-t)) (Iic t) :=
      fun u hu ↦ by
        change -t ≤ u at hu
        change -u ≤ t
        linarith only [hu]
    simpa only [Function.comp_def, F₀, neg_smul, one_smul, neg_neg] using
      (hslope.scomp_of_eq (-t)
        ((hasDerivAt_neg (-t)).hasDerivWithinAt) hmap (neg_neg t).symm).fun_neg
  obtain ⟨δ, hδ, h⟩ := lipschitz_stationary_phase_right hr hP₀ hF₀ hA₀ hcrit₀ hslope₀ hm
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  have hi (z : ℝ) :
      (∫ s in -t..-t + ε, A (-s) * Complex.exp (Complex.I * ((z * P (-s) : ℝ) : ℂ))) =
        ∫ s in t - ε..t, A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ)) := by
    simpa only [neg_neg, neg_add, sub_eq_add_neg] using
      intervalIntegral.integral_comp_neg (a := -t) (b := -t + ε)
        (fun s ↦ A s * Complex.exp (Complex.I * ((z * P s : ℝ) : ℂ)))
  simpa only [P₀, A₀, neg_neg, hi] using h ε hε

end Josephson

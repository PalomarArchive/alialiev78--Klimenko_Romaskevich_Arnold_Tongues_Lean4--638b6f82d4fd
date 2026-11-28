module

public import Josephson.SlowForcingBesselDerivative
public import Josephson.ForcedBesselGapRate
import Josephson.ForcedBesselParameterDerivative
import Josephson.PhaseGridRootStability
import Josephson.SlowForcingGridLocalization
import Josephson.SlowForcingAdjacencies
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Quantitative comparison of tongue coincidences with the Bessel zeros. -/

@[expose] public section

open Filter Function Real Set
open scoped Interval Topology

namespace Josephson

private noncomputable def scaledBessel (k : ℤ) : ℝ → ℝ :=
  fun z ↦ √z * forcedBesselJ slowOscillatingForcing k (-z)

private theorem continuous_scaledBessel (k : ℤ) : Continuous (scaledBessel k) :=
  continuous_sqrt.mul (continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_forcedBesselJ_neg slowOscillatingForcing_lipschitz.continuous k z).continuousAt)

private theorem differentiableAt_scaledBessel (k : ℤ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (scaledBessel k) z :=
  ((hasDerivAt_sqrt hz.ne').mul
    (hasDerivAt_forcedBesselJ_neg slowOscillatingForcing_lipschitz.continuous k z)).differentiableAt

/-- The derivative of the scaled Bessel function has the same positive
envelope, with the sine profile and the central phase velocity. -/
theorem slowOscillatingForcing_scaled_bessel_deriv_asymptotic (k : ℤ) :
    let p := responsePrimitive slowOscillatingForcing (π / 2)
    Tendsto (fun z : ℝ ↦ deriv (fun u : ℝ ↦ √u * forcedBesselJ slowOscillatingForcing k (-u)) z +
      p * slowOscillatingEnvelope z * sin (z * p + (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0) := by
  let J (z : ℝ) := forcedBesselJ slowOscillatingForcing k (-z)
  let G := responsePrimitive slowOscillatingForcing
  let Q (z : ℝ) := (∫ t in (0 : ℝ)..period, G t * sin (z * G t + (k : ℝ) * t)) / period
  let P (z : ℝ) := G (π / 2) * slowOscillatingEnvelope z *
    sin (z * G (π / 2) + (k : ℝ) * (π / 2) - π / 4)
  have hcorrection : Tendsto (fun z : ℝ ↦ (1 / (2 * √z)) * J z) atTop (𝓝 0) := by
    have hinv : Tendsto (fun z : ℝ ↦ (√z)⁻¹ / 2) atTop (𝓝 0) := by
      simpa only [comp_apply, zero_div] using
        (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).div_const 2
    refine squeeze_zero_norm' (a := fun z : ℝ ↦ (√z)⁻¹ / 2) ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * √z))]
    exact (mul_le_of_le_one_right (by positivity)
      (abs_forcedBesselJ_le_one slowOscillatingForcing k (-z))).trans_eq (by ring)
  have hsine : Tendsto (fun z : ℝ ↦ √z * Q z - P z) atTop (𝓝 0) :=
    slowOscillatingForcing_weighted_sine_asymptotic k
  have h := hcorrection.sub hsine
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hJ : HasDerivAt J (-Q z) z := by
    simpa only [J, Q, G, add_comm (z * responsePrimitive slowOscillatingForcing _)] using
      hasDerivAt_forcedBesselJ_neg slowOscillatingForcing_lipschitz.continuous k z
  change (1 / (2 * √z)) * J z - (√z * Q z - P z) = deriv (scaledBessel k) z + P z
  rw [show deriv (scaledBessel k) z = (1 / (2 * √z)) * J z + √z * (-Q z) from
    ((hasDerivAt_sqrt hz.ne').mul hJ).deriv]
  ring

/-- On a π/3 phase window around a cosine zero, the sine has fixed sign
and magnitude at least a half. -/
theorem signed_sin_ge_half_of_phase_near {θ : ℝ} (n : ℕ)
    (hn : |θ - ((n : ℝ) * π + π / 2)| ≤ π / 3) :
    (1 : ℝ) / 2 ≤ (-1) ^ n * sin θ := by
  let u := θ - ((n : ℝ) * π + π / 2)
  have hcos : (1 : ℝ) / 2 ≤ cos u := by
    rw [← cos_pi_div_three, ← cos_abs u]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos]) hn
  have hσ : |(-1 : ℝ) ^ n| = 1 := by simp [abs_pow]
  have hsquare : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← pow_two, ← sq_abs, hσ, one_pow]
  rwa [show θ = (u + π / 2) + (n : ℝ) * π by unfold u; ring,
    sin_add_nat_mul_pi, sin_add_pi_div_two, ← mul_assoc, hsquare, one_mul]

/-- For the slowly oscillating forcing, the late coincidence frequencies
and the late Bessel zeros are within the corrected error scale of each other. -/
theorem slowOscillatingForcing_bessel_adjacency_comparison {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let Adj := fun z : ℝ ↦ forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0 =
      forcedPhaseBias slowOscillatingForcing (μ * z) μ k π
    let J := fun z : ℝ ↦ forcedBesselJ slowOscillatingForcing k (-z)
    ∃ C Z : ℝ, 0 < C ∧ 0 < Z ∧
      (∀ z ≥ Z, Adj z → ∃ y > 0, J y = 0 ∧ |y - z| ≤ C * ((1 + log z) / √z)) ∧
      (∀ y ≥ Z, J y = 0 → ∃ z > 0, Adj z ∧ |z - y| ≤ C * ((1 + log y) / √y)) := by
  let p := responsePrimitive slowOscillatingForcing (π / 2)
  let q := (k : ℝ) * (π / 2) - π / 4
  let θ (z : ℝ) := z * p + q
  let J (z : ℝ) := forcedBesselJ slowOscillatingForcing k (-z)
  let V (x z : ℝ) := forcedPhaseBias slowOscillatingForcing (μ * z) μ k x
  let H (z : ℝ) := √z * (V π z - V 0 z) / 2
  let B := scaledBessel k
  let c := √(1 / π)
  let a := p * c / 4
  let d := min 1 (π / (6 * p))
  let e (z : ℝ) := (1 + log z) / √z
  have hp : 0 < p := (by norm_num : (0 : ℝ) < 3 / 4).trans_le
    slowOscillatingForcing_primitive_center_lower
  have hc : 0 < c := by dsimp only [c]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdp : d * p ≤ π / 6 := by
    have h := (le_div_iff₀ (show 0 < 6 * p by positivity)).mp (min_le_right (1 : ℝ) (π / (6 * p)))
    linarith only [show 6 * (d * p) ≤ π by convert h using 1; ring]
  have hθTop : Tendsto θ atTop atTop :=
    tendsto_atTop_add_const_right _ q (tendsto_id.atTop_mul_const hp)
  have hH : Continuous H :=
    (continuous_sqrt.mul ((slowOscillatingForcing_continuous_phaseBias_scaled hμ k π).sub
      (slowOscillatingForcing_continuous_phaseBias_scaled hμ k 0))).div_const 2
  have hB : Continuous B := continuous_scaledBessel k
  have hBprofile : Tendsto (fun z : ℝ ↦ B z - slowOscillatingEnvelope z * cos (θ z)) atTop (𝓝 0) := by
    simpa only [B, θ, q, scaledBessel, ← add_sub_assoc] using
      slowOscillatingForcing_modulated_bessel_asymptotic k
  have hDprofile : Tendsto (fun z : ℝ ↦ deriv B z + p * slowOscillatingEnvelope z * sin (θ z))
      atTop (𝓝 0) := by
    rw [show B = (fun u : ℝ ↦ √u * forcedBesselJ slowOscillatingForcing k (-u)) from rfl]
    simpa only [θ, p, q, ← add_sub_assoc] using
      slowOscillatingForcing_scaled_bessel_deriv_asymptotic k
  obtain ⟨C, Z₀, hC, hZ₀, hclose⟩ := slowOscillatingForcing_bessel_gap_rate hμ k
  let E (z : ℝ) := (4 * C) * e z
  have hEtop : Tendsto E atTop (𝓝 0) := by
    simpa only [E, e, mul_zero] using tendsto_forcedBessel_gap_rate_atTop.const_mul (4 * C)
  have hCtop : Tendsto (fun z : ℝ ↦ C * e z) atTop (𝓝 0) := by
    simpa only [e, mul_zero] using tendsto_forcedBessel_gap_rate_atTop.const_mul C
  have hest : ∀ᶠ z : ℝ in atTop, |B z - slowOscillatingEnvelope z * cos (θ z)| < c / 6 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hBprofile _ (by positivity)
  have hsmall : ∀ᶠ z : ℝ in atTop, C * e z < c / 6 := hCtop.eventually_lt_const (by positivity)
  have hrad : ∀ᶠ z : ℝ in atTop, E z < a * d := hEtop.eventually_lt_const (mul_pos ha hd)
  have hslope : ∀ᶠ z : ℝ in atTop,
      |deriv B z + p * slowOscillatingEnvelope z * sin (θ z)| < a := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hDprofile _ ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hest.and (hsmall.and (hrad.and (hslope.and (hθTop.eventually_ge_atTop 0)))))
  let Z := max 2 (max Z₀ T) + d
  have hZ : 0 < Z := by
    have h := le_max_left (2 : ℝ) (max Z₀ T)
    dsimp only [Z]
    linarith only [h, hd]
  have hwindow {x t : ℝ} (hx : Z ≤ x) (ht : t ∈ Icc (x - d) (x + d)) :
      2 ≤ t ∧ Z₀ ≤ t ∧ T ≤ t := by
    have h : max 2 (max Z₀ T) ≤ t := by
      have ht' := ht.1
      dsimp only [Z] at hx
      linarith only [hx, ht']
    have hmax := (le_max_right (2 : ℝ) (max Z₀ T)).trans h
    exact ⟨(le_max_left _ _).trans h, (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩
  have hmem (x : ℝ) : x ∈ Icc (x - d) (x + d) := ⟨by linarith only [hd], by linarith only [hd]⟩
  have hcenter {x : ℝ} (hx : Z ≤ x) (hzero : H x = 0 ∨ B x = 0) :
      ∃ n : ℕ, |θ x - ((n : ℝ) * π + π / 2)| ≤ π / 6 := by
    obtain ⟨_, hZx, hTx⟩ := hwindow hx (hmem x)
    obtain ⟨hb, he, _, _, hθ⟩ := hT x hTx
    have hBx : |B x| ≤ C * e x := by
      rcases hzero with hz | hz
      · have h : |H x - B x| ≤ C * e x := (hclose x hZx).2
        simpa only [hz, zero_sub, abs_neg] using h
      · rw [hz, abs_zero]
        exact mul_nonneg hC.le (div_nonneg (by linarith only [log_nonneg (hZ₀.trans hZx)])
          (sqrt_nonneg _))
    have hcos : |cos (θ x)| ≤ (1 : ℝ) / 3 := by
      have h := abs_sub_le (slowOscillatingEnvelope x * cos (θ x)) (B x) 0
      rw [sub_zero, sub_zero, abs_sub_comm (slowOscillatingEnvelope x * cos (θ x)) (B x), abs_mul,
        abs_of_nonneg (hc.le.trans (slowOscillatingEnvelope_lower x))] at h
      have hmul := mul_le_mul_of_nonneg_right (slowOscillatingEnvelope_lower x) (abs_nonneg (cos (θ x)))
      apply (mul_le_mul_iff_right₀ hc).mp
      linarith only [h, hmul, hBx, he, hb]
    obtain ⟨n, hn⟩ := exists_nat_cosine_zero_near hθ
    exact ⟨n, hn.trans ((mul_le_mul_of_nonneg_left hcos pi_div_two_pos.le).trans_eq (by ring))⟩
  have hlocal {x : ℝ} (hx : Z ≤ x) (hz : H x = 0 ∨ B x = 0) :
      (∀ t ∈ Icc (x - d) (x + d), a ≤ deriv B t) ∨
      (∀ t ∈ Icc (x - d) (x + d), deriv B t ≤ -a) := by
    obtain ⟨n, hn⟩ := hcenter hx hz
    let σ : ℝ := (-1) ^ n
    have hsig : |σ| = 1 := by simp [σ, abs_pow]
    have hdir (t : ℝ) (ht : t ∈ Icc (x - d) (x + d)) : a ≤ -σ * deriv B t := by
      have ht' : |t - x| ≤ d := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hdiff : |θ t - θ x| ≤ π / 6 := by
        rw [show θ t - θ x = (t - x) * p by unfold θ; ring, abs_mul, abs_of_pos hp]
        exact (mul_le_mul_of_nonneg_right ht' hp.le).trans hdp
      have hφ : |θ t - ((n : ℝ) * π + π / 2)| ≤ π / 3 :=
        (abs_sub_le ..).trans ((add_le_add hdiff hn).trans_eq (by ring))
      have hsin : (1 : ℝ) / 2 ≤ σ * sin (θ t) := signed_sin_ge_half_of_phase_near n hφ
      have hl := mul_le_mul_of_nonneg_left hsin
        (show 0 ≤ p * slowOscillatingEnvelope t by unfold slowOscillatingEnvelope; positivity)
      have hA := mul_le_mul_of_nonneg_left (slowOscillatingEnvelope_lower t) hp.le
      have herr : |σ * (deriv B t + p * slowOscillatingEnvelope t * sin (θ t))| < a := by
        rw [abs_mul, hsig, one_mul]
        exact (hT t (hwindow hx ht).2.2).2.2.2.1
      have he := (abs_lt.mp herr).2
      rw [show p * slowOscillatingEnvelope t * (σ * sin (θ t)) =
        σ * (p * slowOscillatingEnvelope t * sin (θ t)) by ring] at hl
      unfold a
      linarith only [hl, hA, he, show a = p * c / 4 from rfl]
    rcases abs_cases σ with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have hσ : σ = 1 := hpos.symm.trans hsig
      exact Or.inr (fun t ht ↦ by have h := hdir t ht; rw [hσ, neg_one_mul] at h; linarith)
    · have hσ : σ = -1 := by linarith only [hneg, hsig]
      exact Or.inl (fun t ht ↦ by simpa only [hσ, neg_neg, one_mul] using hdir t ht)
  have hperturb (x : ℝ) (hx : Z ≤ x) (t : ℝ) (ht : t ∈ Icc (x - d) (x + d)) :
      |H t - B t| ≤ E x := by
    have ht' : |t - x| ≤ 1 := (abs_le.mpr
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ : |t - x| ≤ d).trans hd1
    have hshift := forcedBessel_gap_rate_shift_le (hwindow hx (hmem x)).1 ht'
    rw [add_sub_cancel] at hshift
    exact (show |H t - B t| ≤ C * e t from (hclose t (hwindow hx ht).2.1).2).trans
      ((mul_le_mul_of_nonneg_left hshift hC.le).trans_eq (by unfold E e; ring))
  have nearby {x : ℝ} (hx : Z ≤ x) (hx₀ : H x = 0 ∨ B x = 0) {F G : ℝ → ℝ}
      (hF : Continuous F) (hG₀ : G x = 0)
      (hG : ∀ t ∈ Icc (x - d) (x + d), HasDerivAt G (deriv B t) t)
      (herr : ∀ t ∈ Icc (x - d) (x + d), |F t - G t| ≤ E x) :
      ∃ y > 0, F y = 0 ∧ |y - x| ≤ (4 * C / a) * e x := by
    obtain ⟨hx₂, _, hxT⟩ := hwindow hx (hmem x)
    have hEpos : 0 ≤ E x := by
      have := log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans hx₂)
      unfold E e
      positivity
    have hEd : E x < a * d := (hT x hxT).2.2.1
    obtain ⟨y, hy, hy₀⟩ := (root_stability_of_derivative_bound hF.continuousOn ha hEpos hEd hG₀
      hG (hlocal hx hx₀) herr).1
    have h := (div_lt_iff₀ ha).mpr (by linarith only [hEd] : E x < d * a)
    have hy' : y ∈ Icc (x - d) (x + d) := ⟨by linarith only [hy.1, h], by linarith only [hy.2, h]⟩
    refine ⟨y, zero_lt_two.trans_le (hwindow hx hy').1, hy₀, ?_⟩
    have hdist : |y - x| ≤ E x / a := abs_le.mpr
      ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    exact hdist.trans_eq (by unfold E e; ring)
  refine ⟨4 * C / a, Z, by positivity, hZ, ?_, ?_⟩
  · intro x hx hadj
    change V 0 x = V π x at hadj
    have hHx : H x = 0 := by unfold H; rw [← hadj, sub_self, mul_zero, zero_div]
    have hs' (t : ℝ) (ht : t ∈ Icc (x - d) (x + d)) :
        HasDerivAt (fun u ↦ B u - B x) (deriv B t) t :=
      ((differentiableAt_scaledBessel k (zero_lt_two.trans_le (hwindow hx ht).1)).hasDerivAt).sub_const _
    have herr (t : ℝ) (_ : t ∈ Icc (x - d) (x + d)) : |B t - (B t - B x)| ≤ E x := by
      simpa only [sub_sub_cancel, hHx, zero_sub, abs_neg] using hperturb x hx x (hmem x)
    obtain ⟨y, hypos, hy₀, hy⟩ := nearby hx (Or.inl hHx) hB
      (show B x - B x = 0 from sub_self (B x)) hs' herr
    have hyJ : J y = 0 := (mul_eq_zero.mp hy₀).resolve_left (sqrt_pos.mpr hypos).ne'
    exact ⟨y, hypos, hyJ, hy⟩
  · intro x hx hJx
    change J x = 0 at hJx
    have hBx : B x = 0 := by change √x * J x = 0; rw [hJx, mul_zero]
    have hs' (t : ℝ) (ht : t ∈ Icc (x - d) (x + d)) :
        HasDerivAt B (deriv B t) t :=
      (differentiableAt_scaledBessel k (zero_lt_two.trans_le (hwindow hx ht).1)).hasDerivAt
    obtain ⟨y, hypos, hy₀, hy⟩ := nearby hx (Or.inr hBx) hH hBx hs' (hperturb x hx)
    have hyAdj : V 0 y = V π y :=
      (sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hy₀).resolve_right two_ne_zero)).resolve_left
        (sqrt_pos.mpr hypos).ne')).symm
    exact ⟨y, hypos, hyAdj, hy⟩

end Josephson

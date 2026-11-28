module

public import Josephson.CorrectedBesselEstimate
public import Josephson.Theorem4Counterexample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Fixed damping and sharpness of the logarithmic remainder

The corrected estimate has a remainder below the inverse square-root
scale at fixed damping. An explicit admissible forcing nevertheless has
a nonzero remainder on the logarithmic-over-linear scale.
-/

@[expose] public section

open Real Filter Function Set intervalIntegral
open scoped Interval Topology

namespace Josephson

private theorem tendsto_sqrt_mul_of_eventually_log_bound {e : ℝ → ℝ} {C D μ : ℝ}
    (hμ : 0 < μ) (he : ∀ᶠ b in atTop, |e b| ≤ (1 / b) * (C + D * log (b / μ))) :
    Tendsto (fun b ↦ √b * e b) atTop (𝓝 0) := by
  have hi : Tendsto (fun b : ℝ ↦ (√b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have hl : Tendsto (fun b : ℝ ↦ log b / √b) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).tendsto_div_nhds_zero
    simpa only [sqrt_eq_rpow] using h
  have hcomp : Tendsto (fun b : ℝ ↦ log (b / μ) / √b) atTop (𝓝 0) := by
    have h := hl.sub (hi.const_mul (log μ))
    have hs : Tendsto (fun b : ℝ ↦ log b / √b - log μ / √b) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero, div_eq_mul_inv] using h
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [log_div hb.ne' hμ.ne', sub_div]
  apply squeeze_zero_norm' (a := fun b : ℝ ↦ C / √b + D * (log (b / μ) / √b))
  · filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with b h hb
    have hs := sqrt_pos.mpr hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left h hs.le).trans_eq ?_
    have hscale : √b * (1 / b) = 1 / √b := by
      field_simp [hb.ne', hs.ne']
      nlinarith only [sq_sqrt hb.le]
    rw [← mul_assoc, hscale]
    ring
  · have h := (hi.const_mul C).add (hcomp.const_mul D)
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using h

/-- At fixed damping the errors in both boundary profiles are little-o of
the inverse square-root scale, for every admissible even periodic forcing. -/
theorem section5_bessel_fixed_damping {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) :
    Tendsto (fun b ↦ √b * (forcedPhaseBias g b μ k 0 / μ - (k : ℝ) +
      (1 / μ) * forcedBesselJ g k (-(b / μ)))) atTop (𝓝 0) ∧
    Tendsto (fun b ↦ √b * (forcedPhaseBias g b μ k π / μ - (k : ℝ) -
      (1 / μ) * forcedBesselJ g k (-(b / μ)))) atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, K₁, K₂, K₃, hC₁, _, _, _, _, hB⟩ :=
    section5_bessel_estimate_corrected h₀ h₁ h₂ h₃
  let R := (|(k : ℝ) * μ| + 1) / C₁
  have hR : 0 ≤ R := by unfold R; positivity
  have hlarge : ∀ᶠ b : ℝ in atTop, |(k : ℝ) * μ| + 1 ≤ C₁ * √(b * μ) ∧ C₂ * μ ≤ b := by
    filter_upwards [eventually_ge_atTop (max (R ^ 2 / μ) (C₂ * μ))] with b hb
    refine ⟨?_, (le_max_right _ _).trans hb⟩
    have hR₂ : R ^ 2 ≤ b * μ := (div_le_iff₀ hμ).mp ((le_max_left _ _).trans hb)
    have hs := (sqrt_sq hR) ▸ sqrt_le_sqrt hR₂
    unfold R at hs
    exact (div_le_iff₀' hC₁).mp hs
  constructor
  · apply tendsto_sqrt_mul_of_eventually_log_bound hμ
    filter_upwards [hlarge] with b hb
    exact (hB g hg hgper hgeven hgN hgzero hsub b μ k hμ hb.1 hb.2).1
  · apply tendsto_sqrt_mul_of_eventually_log_bound hμ
    filter_upwards [hlarge] with b hb
    exact (hB g hg hgper hgeven hgN hgzero hsub b μ k hμ hb.1 hb.2).2

/-- The unit-damping signed error for the explicit asymmetric forcing has
an exact nonzero logarithmic coefficient. -/
theorem asymmetricForcing_zeroBias_log_limit :
    Tendsto (fun b : ℝ ↦
      (forcedPhaseBias asymmetricForcing b 1 0 0 + forcedBesselJ asymmetricForcing 0 (-b)) *
        (b / log b)) atTop (𝓝 (-(4 / (15 * period)))) := by
  let E : ℝ → ℝ := fun b ↦ forcedPhaseBias asymmetricForcing b 1 0 0 +
    forcedBesselJ asymmetricForcing 0 (-b)
  let M : ℝ → ℝ := fun b ↦ ∫ t in (0 : ℝ)..period, signedSlopeKernel b (asymmetricForcing t)
  let A : ℝ := 1 / (2 * period)
  obtain ⟨C, _, hC⟩ := forcing_second_order_zero asymmetricForcing_lipschitz
    (by norm_num : (0 : ℝ) ≤ 2) asymmetricForcing_bound asymmetricForcing_mean_zero
    (by norm_num) (by norm_num) asymmetricForcing_sublevel (by norm_num : (0 : ℝ) < 1)
  have hsecond : ∀ᶠ b : ℝ in atTop, |E b - A * M b| ≤ C / b := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with b hb
    have hb₀ : 0 < b := by linarith
    obtain ⟨x, hx, hx₀, hxT⟩ := exists_forcedTrajectory_zeroReturn (by norm_num : (0 : ℝ) < 1)
      asymmetricForcing_lipschitz.continuous asymmetricForcing_bound asymmetricForcing_mean_zero b
    have h₄ : 4 ≤ b / (1 : ℝ) := by rwa [div_one]
    have hqz : 1 / (1 : ℝ) ≤ √(b / 1) := by
      simp only [div_one]
      have hs := sqrt_le_sqrt (show 1 ≤ b by linarith)
      rwa [sqrt_one] at hs
    have h := hC (forcedZeroReturnBias asymmetricForcing b 1) b x h₄ hqz hx hx₀ hxT
    simp only [div_one, one_pow] at h
    have hk (t : ℝ) : rationalWeight b (b * asymmetricForcing t) =
        signedSlopeKernel b (asymmetricForcing t) := signedSlopeKernel_rescale hb₀ _
    simp_rw [hk] at h
    convert h using 1
    simp only [E, A, M, forcedBesselJ, forcedPhaseBias_zero_zero, Int.cast_zero, zero_mul,
      neg_mul, zero_sub, neg_neg]
    ring_nf
  have hzero : Tendsto (fun b ↦ (E b - A * M b) * (b / log b)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun b : ℝ ↦ C / log b)
    · filter_upwards [hsecond, eventually_ge_atTop (2 : ℝ)] with b hb hb₂
      have hb₀ : 0 < b := by linarith only [hb₂]
      have hl : 0 < log b := log_pos (by linarith only [hb₂])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hb₀.le hl.le)]
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ b / log b)).trans_eq
        (by field_simp [hb₀.ne', hl.ne'])
    · simpa only [Function.comp_apply, mul_zero, ← div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
  have hm : Tendsto (fun b ↦ M b * (b / log b)) atTop (𝓝 (-(8 / 15 : ℝ))) :=
    asymmetricForcing_signed_mean_limit
  have hs := hzero.add (hm.const_mul A)
  rw [show 0 + A * -(8 / 15) = -(4 / (15 * period)) by unfold A; ring] at hs
  apply hs.congr
  intro b
  change (E b - A * M b) * (b / log b) + A * (M b * (b / log b)) = E b * (b / log b)
  ring

/-- Explicit two-sided bounds show that the logarithmic loss cannot be
removed, even at unit damping and rotation zero. -/
theorem asymmetricForcing_zeroBias_log_bounds :
    ∀ᶠ b : ℝ in atTop,
      (2 / (15 * period)) * (log b / b) ≤
        |forcedPhaseBias asymmetricForcing b 1 0 0 + forcedBesselJ asymmetricForcing 0 (-b)| ∧
      |forcedPhaseBias asymmetricForcing b 1 0 0 + forcedBesselJ asymmetricForcing 0 (-b)| ≤
        (8 / (15 * period)) * (log b / b) := by
  let E : ℝ → ℝ := fun b ↦ forcedPhaseBias asymmetricForcing b 1 0 0 +
    forcedBesselJ asymmetricForcing 0 (-b)
  let c : ℝ := 4 / (15 * period)
  have hc : 0 < c := by unfold c; have := period_pos; positivity
  have hs : Tendsto (fun b : ℝ ↦ |E b| * (b / log b)) atTop (𝓝 c) := by
    have h := continuous_abs.continuousAt.tendsto.comp asymmetricForcing_zeroBias_log_limit
    have heq : |-(4 / (15 * period))| = c := abs_neg c ▸ abs_of_pos hc
    rw [heq] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with b hb
    have hl := log_pos hb
    rw [Function.comp_apply, abs_mul, abs_of_pos (div_pos (zero_lt_one.trans hb) hl)]
  have hsmall : c / 2 < c := by linarith
  have hlarge : c < 2 * c := by linarith
  filter_upwards [hs.eventually_const_lt hsmall, hs.eventually_lt_const hlarge,
    eventually_gt_atTop (1 : ℝ)] with b h₁ h₂ hb
  have hb₀ := zero_lt_one.trans hb
  have hl := log_pos hb
  have hpos : 0 < log b / b := div_pos hl hb₀
  have hscale : (b / log b) * (log b / b) = 1 := by field_simp [hb₀.ne', hl.ne']
  have h₁' := mul_le_mul_of_nonneg_right h₁.le hpos.le
  have h₂' := mul_le_mul_of_nonneg_right h₂.le hpos.le
  rw [mul_assoc, hscale, mul_one] at h₁'
  rw [mul_assoc, hscale, mul_one] at h₂'
  have he₁ : c / 2 = 2 / (15 * period) := by unfold c; ring
  have he₂ : 2 * c = 8 / (15 * period) := by unfold c; ring
  rw [he₁] at h₁'
  rw [he₂] at h₂'
  exact ⟨h₁', h₂'⟩

/-- Transfer any leading profile of the generalized Bessel integral to
the two boundary biases at fixed positive damping. -/
theorem forcedPhaseBias_profiles_of_forcedBesselJ {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ)
    (profile : ℝ → ℝ)
    (hJ : Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - profile z) atTop (𝓝 0)) :
    Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k 0 / μ - (k : ℝ)) +
      (1 / μ) * profile (b / μ)) atTop (𝓝 0) ∧
    Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k π / μ - (k : ℝ)) -
      (1 / μ) * profile (b / μ)) atTop (𝓝 0) := by
  obtain ⟨hL, hR⟩ := section5_bessel_fixed_damping h₀ h₁ h₂ h₃ hg hgper hgeven hgN hgzero hsub hμ k
  have hz : Tendsto (fun b : ℝ ↦ b / μ) atTop atTop := tendsto_id.atTop_div_const hμ
  have hscale := (hJ.comp hz).const_mul (1 / μ)
  rw [mul_zero] at hscale
  have hL' := hL.div_const √μ
  have hR' := hR.div_const √μ
  rw [zero_div] at hL' hR'
  constructor
  · have htotal := hL'.sub hscale
    rw [sub_zero] at htotal
    refine htotal.congr' (Eventually.of_forall fun b ↦ ?_)
    simp only [Function.comp_apply, sqrt_div' b hμ.le]
    ring
  · have htotal := hR'.add hscale
    rw [add_zero] at htotal
    refine htotal.congr' (Eventually.of_forall fun b ↦ ?_)
    simp only [Function.comp_apply, sqrt_div' b hμ.le]
    ring

end Josephson

module

public import Josephson.TransverseForcing
public import Josephson.ForcedReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
# The uniform Bessel approximation for transverse forcing

A logarithmic term proportional to the inverse damping is present in the
general estimate. The regularized integration by parts isolates that loss.
-/

@[expose] public section

open Real Set Function Filter intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

private theorem sine_correction_bound {g ψ d : ℝ → ℝ} {Lg : ℝ≥0} {z p c M Q : ℝ}
    (hg : LipschitzWith Lg g) (hz : 0 < z) (hp : |p| ≤ √z)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hψ : ∀ t ∈ Icc 0 period, HasDerivWithinAt ψ (d t) (Icc 0 period) t)
    (hdc : ContinuousOn d (Icc 0 period)) (hdb : ∀ t ∈ Icc 0 period, |d t| ≤ Q)
    (hψb : ∀ t ∈ Icc 0 period, |ψ t| ≤ M) (hψ₀ : ψ 0 = 0) (hψT : ψ period = 0)
    {N : ℝ} (hN : 0 ≤ N) (hgN : ∀ t, |g t| ≤ N) :
    |∫ t in (0 : ℝ)..period, sin (ψ t) * sin (c + p * t + z * responsePrimitive g t)| ≤
      (3 * M * (1 + (Lg : ℝ))) * (∫ t in (0 : ℝ)..period, forcingPeakKernel g z t) +
      (3 * Q) * (∫ t in (0 : ℝ)..period, forcingLogKernel g z t) := by
  let θ : ℝ → ℝ := fun t ↦ c + p * t + z * responsePrimitive g t
  let R : ℝ → ℝ := fun t ↦ rationalWeight z (p + z * g t)
  let K := forcingPeakKernel g z
  let H := forcingLogKernel g z
  let S : ℝ → ℝ := fun t ↦ sin (ψ t)
  let X : ℝ → ℝ := fun t ↦ -cos (θ t)
  let u : ℝ → ℝ := fun t ↦ cos (ψ t) * d t
  let V : ℝ → ℝ := fun t ↦ z / ((p + z * g t) ^ 2 + z)
  let E : ℝ → ℝ := fun t ↦ S t * V t * sin (θ t) + S t * deriv R t * cos (θ t) +
    R t * u t * cos (θ t)
  have hRac : AbsolutelyContinuousOnInterval R 0 period :=
    ((rationalWeight_lipschitz hz).comp (affine_lipschitz hg p hz.le)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hψac : AbsolutelyContinuousOnInterval ψ 0 period := by
    have hlip : LipschitzOnWith ⟨Q, hQ⟩ ψ (Icc 0 period) := by
      refine (convex_Icc 0 period).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hψ ?_
      intro t ht
      change ‖d t‖ ≤ Q
      rw [Real.norm_eq_abs]
      exact hdb t ht
    rw [← uIcc_of_le period_pos.le] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hθderiv (t : ℝ) : HasDerivAt θ (p + z * g t) t := by
    convert (((hasDerivAt_id t).const_mul p).const_add c).add
      ((responsePrimitive_deriv hg.continuous t).const_mul z) using 1
    · rfl
    · simp
  have hΘ : LipschitzWith ⟨|p| + z * N, by positivity⟩ θ := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hθderiv t).differentiableAt)
    intro t
    change ‖deriv θ t‖ ≤ |p| + z * N
    rw [(hθderiv t).deriv, Real.norm_eq_abs]
    exact (abs_add_le ..).trans (add_le_add_right
      (by rw [abs_mul, abs_of_pos hz]; exact mul_le_mul_of_nonneg_left (hgN t) hz.le) _)
  have hXac : AbsolutelyContinuousOnInterval X 0 period :=
    ((Real.lipschitzWith_cos.comp hΘ).lipschitzOnWith.absolutelyContinuousOnInterval).neg
  have hSac : AbsolutelyContinuousOnInterval S 0 period :=
    Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval hψac
  have hSRac : AbsolutelyContinuousOnInterval (fun t ↦ S t * R t) 0 period :=
    hSac.fun_mul hRac
  have hKc := continuous_forcingPeakKernel hg.continuous hz.le
  have hHc := continuous_forcingLogKernel hg.continuous hz
  have hΘcos := continuous_cos.comp hΘ.continuous
  have hΘsin := continuous_sin.comp hΘ.continuous
  have huv : ContinuousOn u (uIcc 0 period) := by
    rw [uIcc_of_le period_pos.le]
    have hc : ContinuousOn ψ (Icc 0 period) := fun t ht ↦ (hψ t ht).continuousWithinAt
    exact (continuous_cos.comp_continuousOn hc).mul hdc
  have hVc : Continuous V := by
    have hD : Continuous (fun t ↦ p + z * g t) :=
      continuous_const.add (continuous_const.mul hg.continuous)
    exact continuous_const.div ((hD.pow 2).add continuous_const) (fun _ ↦ by positivity)
  have hEi : IntervalIntegrable E MeasureTheory.volume 0 period :=
    (((hSac.continuousOn.mul hVc.continuousOn).mul hΘsin.continuousOn).intervalIntegrable.add
      ((hRac.intervalIntegrable_deriv.continuousOn_mul hSac.continuousOn).mul_continuousOn
        hΘcos.continuousOn)).add
        ((hRac.continuousOn.mul huv).mul hΘcos.continuousOn).intervalIntegrable
  have hFTC := hSRac.integral_deriv_mul_eq_sub hXac
  have hFTC₀ : (∫ t in (0 : ℝ)..period, deriv (fun t ↦ S t * R t) t * X t +
      (S t * R t) * deriv X t) = 0 := by simpa [S, hψ₀, hψT] using hFTC
  have hid : (∫ t in (0 : ℝ)..period, deriv (fun t ↦ S t * R t) t * X t +
      (S t * R t) * deriv X t) =
      ∫ t in (0 : ℝ)..period, S t * sin (θ t) - E t := by
    apply integral_congr_ae
    filter_upwards [hRac.ae_differentiableAt, (MeasureTheory.volume : MeasureTheory.Measure ℝ).ae_ne period]
      with t ht hne hti
    rw [uIoc_of_le period_pos.le] at hti
    have ht' : t ∈ Ioo 0 period := ⟨hti.1, lt_of_le_of_ne hti.2 hne⟩
    have hst : t ∈ uIcc 0 period := by
      rw [uIcc_of_le period_pos.le]
      exact Ioo_subset_Icc_self ht'
    have hψt := (hψ t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    have hS : HasDerivAt S (u t) t := by
      convert hψt.sin using 1
    have hSR : deriv (fun t ↦ S t * R t) t = u t * R t + S t * deriv R t :=
      (hS.mul (ht hst).hasDerivAt).deriv
    have hXt : deriv X t = (p + z * g t) * sin (θ t) := by
      have hh := ((hθderiv t).cos.neg).deriv
      change deriv X t = _ at hh
      rw [hh]
      ring
    have hRK : R t * (p + z * g t) = 1 - V t := by
      have hd : (p + z * g t) ^ 2 + z ≠ 0 := by positivity
      dsimp [R, rationalWeight, V]
      field_simp [hd]
      ring
    rw [hSR, hXt]
    unfold X E
    linear_combination (S t * sin (θ t)) * hRK
  have hi : IntervalIntegrable (fun t ↦ S t * sin (θ t)) MeasureTheory.volume 0 period :=
    (hSac.continuousOn.mul hΘsin.continuousOn).intervalIntegrable
  rw [hid, integral_sub hi hEi, sub_eq_zero] at hFTC₀
  change |∫ t in (0 : ℝ)..period, S t * sin (θ t)| ≤ _
  rw [hFTC₀]
  let A := 3 * M * (1 + (Lg : ℝ))
  let B := 3 * Q
  have hI : |∫ t in (0 : ℝ)..period, E t| ≤
      A * (∫ t in (0 : ℝ)..period, K t) + B * (∫ t in (0 : ℝ)..period, H t) := by
    have hKA : Continuous (fun t ↦ A * K t) := hKc.const_mul A
    have hHB : Continuous (fun t ↦ B * H t) := hHc.const_mul B
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hKA.intervalIntegrable _ _) (hHB.intervalIntegrable _ _), ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le period_pos.le _ ((hKA.add hHB).intervalIntegrable _ _)
    have hgac : AbsolutelyContinuousOnInterval g 0 period :=
      hg.lipschitzOnWith.absolutelyContinuousOnInterval
    filter_upwards [hgac.ae_differentiableAt] with t ht ht'
    have htt : t ∈ Icc 0 period := ⟨ht'.1.le, ht'.2⟩
    have hg' := ht (by rwa [uIcc_of_le period_pos.le])
    obtain ⟨_, hR, hV⟩ := rationalWeight_bounds g hz hp t
    have hnV : 0 ≤ V t := by dsimp [V]; positivity
    have hR' := deriv_rationalWeight_bound hg hz hp t hg'
    have hS : |S t| ≤ M := (Real.abs_sin_le_abs (x := ψ t)).trans (hψb t htt)
    have hnK : 0 ≤ K t := by dsimp [K, forcingPeakKernel]; positivity
    have hnH : 0 ≤ H t := by dsimp [H, forcingLogKernel]; positivity
    have hu : |u t| ≤ Q := by
      unfold u
      rw [abs_mul]
      exact (mul_le_mul (abs_cos_le_one _) (hdb t htt) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have h₁ : |S t * V t * sin (θ t)| ≤ M * (3 * K t) * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnV]
      exact mul_le_mul (mul_le_mul hS hV hnV hM) (abs_sin_le_one _)
        (abs_nonneg _) (by positivity)
    have h₂ : |S t * deriv R t * cos (θ t)| ≤ M * (3 * K t * Lg) * 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hS hR' (abs_nonneg _) hM) (abs_cos_le_one _)
        (abs_nonneg _) (by positivity)
    have h₃ : |R t * u t * cos (θ t)| ≤ 3 * H t * Q * 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hR hu (abs_nonneg _) (by positivity))
        (abs_cos_le_one _) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃).trans_eq (by
      dsimp only [A, B, Pi.add_apply, Pi.mul_apply]
      ring))
  exact hI

private theorem prefix_integral_le {T : ℝ} (hT : T ∈ Icc 0 period) {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t in (0 : ℝ)..period, f t := by
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T period)]
  exact le_add_of_nonneg_right (integral_nonneg hT.2 (fun t _ ↦ hn t))

private theorem sqrt_power_bounded {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : n ≤ 6) :
    (√q) ^ n ≤ 1 + q ^ 3 := by
  rcases le_total (√q) 1 with h | h
  · have hpow := pow_le_pow_left₀ (sqrt_nonneg q) h n
    rw [one_pow] at hpow
    linarith only [hpow, pow_nonneg hq 3]
  · have he : (√q) ^ 6 = q ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_sqrt hq]
    exact (pow_le_pow_right₀ h hn).trans (by rw [he]; linarith)

/-- The constants in the generalized Bessel bound are uniform over the response
phase, winding number, and admissible forcings with the same input bounds. -/
theorem forcedTrajectory_corrected_besselEstimate {L₀ L₁ L₃ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (h₃ : 0 < L₃) (Lg : ℝ≥0) :
    ∃ K₁ K₂ K₃ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (g : ℝ → ℝ), LipschitzWith Lg g → (∀ t, |g t| ≤ L₁) →
        (∫ t in (0 : ℝ)..period, g t) = 0 → ForcingSublevelBound g L₀ L₃ →
        ∀ (b μ : ℝ) (k : ℤ), 0 < μ →
          |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ) → 4 * μ ≤ b →
          ∀ (a x₀ : ℝ) (x : ℝ → ℝ), IsForcedTrajectory cos g a b μ x →
            x 0 = x₀ → x period = x₀ + period * (k : ℝ) →
            |a / μ - (k : ℝ) + (1 / μ) / period *
              (∫ t in (0 : ℝ)..period,
                cos (x₀ + (k : ℝ) * t + (b / μ) * responsePrimitive g t))| ≤
              (1 / b) * (K₁ + K₂ / μ ^ 3 + (K₃ / μ) * log (b / μ)) := by
  let A := 4 * (L₃ + period * L₀)
  let B := period + 2 * (L₃ + period * L₀)
  let P := 2 * period + 3 * (1 + period * (Lg : ℝ)) * A + 12 * B
  let C := (8 * P ^ 2 * period + 12 * P * (1 + (Lg : ℝ)) * A) / period
  let J := 6 * B / period
  have hT₀ := period_pos
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hP : 0 < P := by unfold P; positivity
  have hC : 0 < C := by unfold C; positivity
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨C, C, J, hC, hC, hJ, ?_⟩
  intro g hg hgN hgzero hsub b μ k hμ hsize hb a x₀ x hx hx₀ hxT
  let z := b / μ
  let s := √z
  let q := 1 / μ
  let u := √q
  let p := a / μ - (k : ℝ)
  let θ : ℝ → ℝ := fun t ↦ x₀ + (k : ℝ) * t + z * responsePrimitive g t
  let ψ : ℝ → ℝ := fun t ↦ x t - θ t
  let K := forcingPeakKernel g z
  let H := forcingLogKernel g z
  let M := 2 * P * q * (1 + u) / s
  have hb₀ : 0 < b := by linarith
  have hz₄ : 4 ≤ z := (le_div_iff₀ hμ).mpr hb
  have hz : 0 < z := lt_of_lt_of_le (by norm_num) hz₄
  have hs : 0 < s := sqrt_pos.mpr hz
  have hs2 : s ^ 2 = z := sq_sqrt hz.le
  have hq : 0 < q := one_div_pos.mpr hμ
  have hu : 0 < u := sqrt_pos.mpr hq
  have hu2 : u ^ 2 = q := sq_sqrt hq.le
  have hM : 0 ≤ M := by unfold M; positivity
  have hTF : period ∈ Icc 0 period := ⟨period_pos.le, le_rfl⟩
  have hψ₀ : ψ 0 = 0 := by simp [ψ, θ, responsePrimitive, hx₀]
  have hψT : ψ period = 0 := by
    simp only [ψ, θ, hxT, responsePrimitive, hgzero, mul_zero, add_zero]
    ring
  have hθ (t : ℝ) : HasDerivAt θ ((k : ℝ) + z * g t) t := by
    convert (((hasDerivAt_id t).const_mul (k : ℝ)).const_add x₀).add
      ((responsePrimitive_deriv hg.continuous t).const_mul z) using 1
    · rfl
    · simp
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt
  have hψ (t : ℝ) (ht : t ∈ Icc 0 period) :
      HasDerivWithinAt ψ (p + q * cos (x t)) (Icc 0 period) t := by
    convert (hx t ht).sub (hθ t).hasDerivWithinAt using 1
    dsimp [p, q, z]
    ring
  have hψc : ContinuousOn ψ (Icc 0 period) := fun t ht ↦ (hψ t ht).continuousWithinAt
  have hcx : ContinuousOn (fun t ↦ cos (x t)) (Icc 0 period) :=
    continuous_cos.comp_continuousOn hx.continuousOn
  have hψeq (t : ℝ) (ht : t ∈ Icc 0 period) :
      ψ t = p * t + q * (∫ r in (0 : ℝ)..t, cos (x r)) := by
    have hsubT : Icc 0 t ⊆ Icc 0 period := Icc_subset_Icc_right ht.2
    have hi : IntervalIntegrable (fun r ↦ cos (x r)) MeasureTheory.volume 0 t :=
      (hcx.mono hsubT).intervalIntegrable_of_Icc ht.1
    have hp : IntervalIntegrable (fun _ : ℝ ↦ p) MeasureTheory.volume 0 t :=
      continuous_const.intervalIntegrable _ _
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le ht.1 (hψc.mono hsubT)
      (f' := fun r ↦ p + q * cos (x r))
      (fun r hr ↦ (hψ r (hsubT (Ioo_subset_Icc_self hr))).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))) (hp.add (hi.const_mul q))
    rw [integral_add hp (hi.const_mul q), integral_const_mul, integral_const, sub_zero, smul_eq_mul,
      hψ₀, sub_zero, mul_comm t p] at hFTC
    exact hFTC.symm
  have hret : p * period = -(q * ∫ t in (0 : ℝ)..period, cos (x t)) := by
    have he := hψeq period hTF
    rw [hψT] at he
    linarith only [he]
  have hret_abs : |p| * period = q * |∫ t in (0 : ℝ)..period, cos (x t)| := by
    have he := congrArg abs hret
    rw [abs_mul, abs_of_pos period_pos, abs_neg, abs_mul, abs_of_pos hq] at he
    exact he
  have hCoarse : |∫ t in (0 : ℝ)..period, cos (x t)| ≤ period := by
    have he := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period)
      (f := fun t ↦ cos (x t)) (C := 1) (fun _ _ ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
    simpa only [Real.norm_eq_abs, one_mul, sub_zero, abs_of_pos period_pos] using he
  have hp₀ : |p| ≤ q := by
    have hi : |p| * period ≤ q * period := hret_abs.trans_le
      (mul_le_mul_of_nonneg_left hCoarse hq.le)
    exact le_of_mul_le_mul_right hi period_pos
  have hscale : s = √(b * μ) / μ := forcing_sqrt_general hb₀ hμ
  have hsize' : |(k : ℝ)| + q ≤ s / 2 := by
    rw [hscale]
    have he : |(k : ℝ)| + q = (|(k : ℝ) * μ| + 1) / μ := by
      have hk : |(k : ℝ) * μ| = |(k : ℝ)| * μ := by rw [abs_mul, abs_of_pos hμ]
      rw [hk]
      unfold q
      field_simp
    rw [he, show √(b * μ) / μ / 2 = (1 / 2 * √(b * μ)) / μ by ring]
    exact div_le_div_of_nonneg_right hsize hμ.le
  have hk : |(k : ℝ)| ≤ s := by linarith only [hsize', hq, hs]
  have hqs : q ≤ s := by linarith only [hsize', abs_nonneg (k : ℝ), hs]
  have hpz : |a / μ| ≤ s := by
    have he : a / μ = p + (k : ℝ) := by unfold p; ring
    rw [he]
    exact (abs_add_le ..).trans (by linarith only [hp₀, hsize', hs])
  obtain ⟨hPK, hLH⟩ := forcing_kernel_estimates hg.continuous h₀ h₃.le hsub hz₄
  change (∫ r in (0 : ℝ)..period, K r) ≤ A / s at hPK
  change (∫ r in (0 : ℝ)..period, H r) ≤ (B / z) * log z at hLH
  have hPK' (t : ℝ) (ht : t ∈ Icc 0 period) : (∫ r in (0 : ℝ)..t, K r) ≤ A / s :=
    (prefix_integral_le ht (continuous_forcingPeakKernel hg.continuous hz.le)
      (fun _ ↦ by unfold forcingPeakKernel; positivity)).trans hPK
  have hLH' (t : ℝ) (ht : t ∈ Icc 0 period) :
      (∫ r in (0 : ℝ)..t, H r) ≤ (B / z) * log z :=
    (prefix_integral_le ht (continuous_forcingLogKernel hg.continuous hz)
      (fun _ ↦ by unfold forcingLogKernel; positivity)).trans hLH
  have hsmallLog : q * log z ≤ 4 * u * s := by
    have hlogs : log z ≤ 4 * √s := by
      have h := log_le_two_sqrt hs
      change log √z ≤ 2 * √s at h
      rw [log_sqrt hz.le] at h
      linarith only [h]
    have hur : u ≤ √s := Real.sqrt_le_sqrt hqs
    have hsr : 0 < √s := sqrt_pos.2 hs
    have hsru : (√s) ^ 2 = s := sq_sqrt hs.le
    refine (mul_le_mul_of_nonneg_left hlogs hq.le).trans ?_
    have hh := mul_le_mul_of_nonneg_left hur (show 0 ≤ 4 * u * √s by positivity)
    calc
      _ = (4 * u * √s) * u := by rw [← hu2]; ring
      _ ≤ (4 * u * √s) * √s := hh
      _ = _ := by rw [← hsru]; ring_nf; rw [sqrt_sq hsr.le]
  have hOsc (t : ℝ) (ht : t ∈ Icc 0 period) :
      |∫ r in (0 : ℝ)..t, cos (x r)| ≤ P * (1 + u) / s := by
    have he := forcedTrajectory_weightedIntegral_prefix continuous_cos
      (show Periodic cos period from cos_periodic)
      (by rw [integral_cos, sin_zero, sub_zero]; exact sin_two_pi)
      zero_le_one h₁.le abs_cos_le_one hg hgN hμ hz hpz hx ht
    simp only [mul_one, one_pow] at he
    refine he.trans ?_
    have hlog : 3 / μ * ((B / z) * log z) ≤ 12 * B * u / s := by
      calc
        _ = (3 * B / z) * (q * log z) := by unfold q; ring
        _ ≤ (3 * B / z) * (4 * u * s) := mul_le_mul_of_nonneg_left hsmallLog (by positivity)
        _ = _ := by rw [← hs2]; field_simp [hs.ne']; ring
    calc
      _ ≤ 2 * period / s + 3 * (1 + period * (Lg : ℝ)) * (A / s) + 12 * B * u / s :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hPK' t ht) (by positivity)))
          ((mul_le_mul_of_nonneg_left (hLH' t ht) (by positivity)).trans hlog)
      _ ≤ _ := by
        apply (le_div_iff₀ hs).mpr
        field_simp [hs.ne']
        unfold P
        nlinarith only [show 0 ≤ u * (2 * period + 3 * (1 + period * (Lg : ℝ)) * A) by positivity,
          show 0 ≤ 12 * B by positivity, hs]
  have hRet : |p| * period ≤ q * (P * (1 + u) / s) := by
    rw [hret_abs]
    exact mul_le_mul_of_nonneg_left (hOsc period hTF) hq.le
  have hψM (t : ℝ) (ht : t ∈ Icc 0 period) : |ψ t| ≤ M := by
    rw [hψeq t ht]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hq]
    exact (add_le_add ((mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hRet)
      (mul_le_mul_of_nonneg_left (hOsc t ht) hq.le)).trans_eq (by unfold M; ring)
  have hψderiv (t : ℝ) (_ : t ∈ Icc 0 period) : |p + q * cos (x t)| ≤ 2 * q := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_pos hq, two_mul]
    exact add_le_add hp₀ (mul_le_of_le_one_right hq.le (abs_cos_le_one _))
  have hψdc : ContinuousOn (fun t ↦ p + q * cos (x t)) (Icc 0 period) :=
    continuousOn_const.add (continuousOn_const.mul hcx)
  have hSin := sine_correction_bound (c := x₀) hg hz hk hM (by positivity : 0 ≤ 2 * q)
    hψ hψdc hψderiv hψM hψ₀ hψT h₁.le hgN
  let S : ℝ → ℝ := fun t ↦ sin (ψ t) * sin (θ t)
  let E : ℝ → ℝ := fun t ↦ (cos (ψ t) - 1) * cos (θ t)
  have hS' : |∫ t in (0 : ℝ)..period, S t| ≤
      (12 * P * (1 + (Lg : ℝ)) * A) * (1 + q ^ 3) / z + (6 * q * B / z) * log z := by
    have hp2 := sqrt_power_bounded hq.le (n := 2) (by decide)
    have hp3 := sqrt_power_bounded hq.le (n := 3) (by decide)
    change u ^ 2 ≤ 1 + q ^ 3 at hp2
    change u ^ 3 ≤ 1 + q ^ 3 at hp3
    have hpU : q * (1 + u) ≤ 2 * (1 + q ^ 3) := by
      calc
        _ = u ^ 2 + u ^ 3 := by linear_combination -(1 + u) * hu2
        _ ≤ _ := by linarith only [hp2, hp3]
    have h := hSin.trans (add_le_add
      (mul_le_mul_of_nonneg_left hPK (by positivity)) (mul_le_mul_of_nonneg_left hLH (by positivity)))
    change |∫ t in (0 : ℝ)..period, S t| ≤ _ at h
    refine h.trans ?_
    have he₁ : (3 * M * (1 + (Lg : ℝ))) * (A / s) =
        (6 * P * (1 + (Lg : ℝ)) * A / z) * (q * (1 + u)) := by
      unfold M
      rw [← hs2]
      field_simp [hs.ne']
      ring
    have he₂ : (3 * (2 * q)) * (B / z * log z) = (6 * q * B / z) * log z := by ring
    rw [he₁, he₂]
    exact add_le_add_left
      ((mul_le_mul_of_nonneg_left hpU (by positivity : 0 ≤ 6 * P * (1 + (Lg : ℝ)) * A / z)).trans_eq
        (by ring)) _
  have hE' : |∫ t in (0 : ℝ)..period, E t| ≤ (8 * P ^ 2 * period) * (1 + q ^ 3) / z := by
    have hi := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period)
      (f := E) (C := M ^ 2 / 2) (fun t ht ↦ by
        rw [uIoc_of_le period_pos.le] at ht
        have hbψ := hψM t ⟨ht.1.le, ht.2⟩
        have hc : |cos (ψ t) - 1| ≤ M ^ 2 / 2 := by
          rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
          have he := pow_le_pow_left₀ (abs_nonneg _) hbψ 2
          rw [sq_abs] at he
          linarith only [one_sub_sq_div_two_le_cos (x := ψ t), he]
        dsimp [E]
        simp only [abs_mul]
        calc
          _ ≤ (M ^ 2 / 2) * 1 :=
            mul_le_mul hc (abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _)
    simp only [Real.norm_eq_abs, sub_zero, abs_of_pos period_pos] at hi
    have hp4 := sqrt_power_bounded hq.le (n := 4) (by decide)
    have hp5 := sqrt_power_bounded hq.le (n := 5) (by decide)
    have hp6 := sqrt_power_bounded hq.le (n := 6) (by decide)
    change u ^ 4 ≤ 1 + q ^ 3 at hp4
    change u ^ 5 ≤ 1 + q ^ 3 at hp5
    change u ^ 6 ≤ 1 + q ^ 3 at hp6
    have hpU : q ^ 2 * (1 + u) ^ 2 ≤ 4 * (1 + q ^ 3) := by
      calc
        _ = u ^ 4 + 2 * u ^ 5 + u ^ 6 := by
          linear_combination -(q + u ^ 2) * (1 + u) ^ 2 * hu2
        _ ≤ _ := by linarith only [hp4, hp5, hp6]
    refine hi.trans ?_
    have he : (M ^ 2 / 2) * period =
        (2 * P ^ 2 * period / z) * (q ^ 2 * (1 + u) ^ 2) := by
      unfold M
      rw [← hs2]
      field_simp [hs.ne']
    rw [he]
    exact (mul_le_mul_of_nonneg_left hpU (by positivity)).trans_eq (by ring)
  have hSc : ContinuousOn S (Icc 0 period) :=
    (continuous_sin.comp_continuousOn hψc).mul (continuous_sin.comp hθc).continuousOn
  have hEc : ContinuousOn E (Icc 0 period) :=
    ((continuous_cos.comp_continuousOn hψc).sub continuousOn_const).mul
      (continuous_cos.comp hθc).continuousOn
  have hi₁ := hSc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) period_pos.le
  have hi₂ := hEc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) period_pos.le
  have hthetaI : IntervalIntegrable (fun t ↦ cos (θ t)) MeasureTheory.volume 0 period :=
    (continuous_cos.comp hθc).intervalIntegrable _ _
  have hTrig : (∫ t in (0 : ℝ)..period, cos (θ t)) -
        (∫ t in (0 : ℝ)..period, cos (x t)) =
      (∫ t in (0 : ℝ)..period, S t) - (∫ t in (0 : ℝ)..period, E t) := by
    rw [← integral_sub hthetaI (hcx.intervalIntegrable_of_Icc period_pos.le), ← integral_sub hi₁ hi₂]
    apply integral_congr
    intro t _
    change cos (θ t) - cos (x t) = S t - E t
    have hxphase : x t = θ t + ψ t := by unfold ψ; ring
    have hcos := cos_add (θ t) (ψ t)
    rw [← hxphase] at hcos
    unfold S E
    linear_combination -hcos
  have heq : p + q / period * (∫ t in (0 : ℝ)..period, cos (θ t)) =
        q / period * ((∫ t in (0 : ℝ)..period, S t) - (∫ t in (0 : ℝ)..period, E t)) := by
    have hp' : p = -(q / period * (∫ t in (0 : ℝ)..period, cos (x t))) := by
      calc
        p = (p * period) / period := (mul_div_cancel_right₀ p period_pos.ne').symm
        _ = _ := by rw [hret]; ring
    rw [hp']
    linear_combination (q / period) * hTrig
  change |p + q / period * (∫ t in (0 : ℝ)..period, cos (θ t))| ≤ _
  rw [heq, abs_mul, abs_of_pos (div_pos hq period_pos)]
  have htri : |(∫ t in (0 : ℝ)..period, S t) - (∫ t in (0 : ℝ)..period, E t)| ≤
      |∫ t in (0 : ℝ)..period, S t| + |∫ t in (0 : ℝ)..period, E t| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (∫ t in (0 : ℝ)..period, S t) (-(∫ t in (0 : ℝ)..period, E t))
  refine (mul_le_mul_of_nonneg_left (htri.trans (add_le_add hS' hE')) (by positivity)).trans_eq ?_
  unfold C J q z
  field_simp [hμ.ne', hb₀.ne', period_pos.ne']
  ring

/-- The normalized Fourier integral in Section 5. -/
noncomputable def forcedBesselJ (g : ℝ → ℝ) (k : ℤ) (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, cos ((k : ℝ) * t - z * responsePrimitive g t)) / period

theorem forcedBesselJ_cos (k : ℤ) (z : ℝ) : forcedBesselJ cos k z = besselJ k z := by
  unfold forcedBesselJ besselJ
  congr 1
  apply integral_congr
  intro t _
  change cos ((k : ℝ) * t - z * responsePrimitive cos t) = cos ((k : ℝ) * t - z * sin t)
  rw [responsePrimitive, integral_cos, sin_zero, sub_zero]

/-- Corrected Section 5 estimate for the two phase return biases. For an even
periodic forcing, these are the two boundary biases of the integer tongue. -/
theorem section5_bessel_estimate_corrected {L₀ L₁ L₂ L₃ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (g : ℝ → ℝ), LipschitzWith ⟨L₂, h₂.le⟩ g → Periodic g period → (∀ t, g (-t) = g t) →
        (∀ t, |g t| ≤ L₁) → (∫ t in (0 : ℝ)..period, g t) = 0 →
        ForcingSublevelBound g L₀ L₃ →
        ∀ (b μ : ℝ) (k : ℤ), 0 < μ →
          |(k : ℝ) * μ| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
          |forcedPhaseBias g b μ k 0 / μ - (k : ℝ) + (1 / μ) * forcedBesselJ g k (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + (K₃ / μ) * log (b / μ)) ∧
          |forcedPhaseBias g b μ k π / μ - (k : ℝ) - (1 / μ) * forcedBesselJ g k (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + (K₃ / μ) * log (b / μ)) := by
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hEst⟩ :=
    forcedTrajectory_corrected_besselEstimate h₀ h₁ h₃ ⟨L₂, h₂.le⟩
  refine ⟨1 / 2, 4, K₁, K₂, K₃, by norm_num, by norm_num, hK₁, hK₂, hK₃, ?_⟩
  intro g hg _ _ hgN hgzero hsub b μ k hμ hsize hb
  obtain ⟨x, hx, hx₀, hxT⟩ :=
    exists_forcedTrajectory_phaseReturn hμ hg.continuous hgN hgzero b k 0
  obtain ⟨y, hy, hy₀, hyT⟩ :=
    exists_forcedTrajectory_phaseReturn hμ hg.continuous hgN hgzero b k π
  have hzero := hEst g hg hgN hgzero hsub b μ k hμ hsize hb _ 0 x hx hx₀ hxT
  have hpi := hEst g hg hgN hgzero hsub b μ k hμ hsize hb _ π y hy hy₀ hyT
  have hexp : (∫ t in (0 : ℝ)..period, cos (π + (k : ℝ) * t + (b / μ) * responsePrimitive g t)) =
      -(∫ t in (0 : ℝ)..period, cos ((k : ℝ) * t + (b / μ) * responsePrimitive g t)) := by
    rw [← integral_neg]
    apply integral_congr
    intro t _
    change cos (π + (k : ℝ) * t + (b / μ) * responsePrimitive g t) = _
    rw [add_assoc, add_comm π, cos_add_pi]
  have hcoeff : (1 / μ) / period * (∫ t in (0 : ℝ)..period,
      cos ((k : ℝ) * t + (b / μ) * responsePrimitive g t)) =
      (1 / μ) * forcedBesselJ g k (-(b / μ)) := by
    unfold forcedBesselJ
    simp only [neg_mul, sub_neg_eq_add]
    ring
  simp only [zero_add] at hzero
  rw [hcoeff] at hzero
  rw [hexp, mul_neg, ← sub_eq_add_neg, hcoeff] at hpi
  exact ⟨hzero, hpi⟩

end Josephson

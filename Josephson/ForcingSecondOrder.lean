module

public import Josephson.TransverseForcing
public import Josephson.ForcingDoubleAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
# The signed second-order term for zero winding

For a fixed inverse damping, the generalized oscillatory approximation has an
additional term proportional to the signed mean of the rational weight. Its
size depends on the asymmetry of the forcing near its zeroes.
-/

@[expose] public section

open Real Set Function Filter intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

private theorem abs_sub_triangle (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem correction_first_term {g ψ v : ℝ → ℝ} {Lg : ℝ≥0} {z q p M : ℝ}
    (hg : LipschitzWith Lg g) (hz : 0 < z) (hq : 0 < q) (hM : 0 ≤ M)
    (hψ : ∀ t ∈ Icc 0 period, HasDerivWithinAt ψ (p + q * cos (v t)) (Icc 0 period) t)
    (hv : ContinuousOn v (Icc 0 period))
    (hphase : ∀ t, v t = z * responsePrimitive g t + ψ t)
    (hψb : ∀ t ∈ Icc 0 period, |ψ t| ≤ M)
    (hpb : |p| ≤ M) (hψ₀ : ψ 0 = 0) (hψT : ψ period = 0)
    {N : ℝ} (hN : 0 ≤ N) (hgN : ∀ t, |g t| ≤ N) :
    |(∫ t in (0 : ℝ)..period, sin (ψ t) * sin (z * responsePrimitive g t)) -
      q * (∫ t in (0 : ℝ)..period, rationalWeight z (z * g t) *
        cos (z * responsePrimitive g t) ^ 2)| ≤
      M * (1 + 3 * (Lg : ℝ)) *
        (∫ t in (0 : ℝ)..period, forcingPeakKernel g z t) +
      (3 * M * (1 + 2*q)) * (∫ t in (0 : ℝ)..period, forcingLogKernel g z t) := by
  let θ : ℝ → ℝ := fun t ↦ z * responsePrimitive g t
  let R : ℝ → ℝ := fun t ↦ rationalWeight z (z * g t)
  let K := forcingPeakKernel g z
  let H := forcingLogKernel g z
  let S : ℝ → ℝ := fun t ↦ sin (ψ t)
  let X : ℝ → ℝ := fun t ↦ -cos (θ t)
  let u : ℝ → ℝ := fun t ↦ cos (ψ t) * (p + q * cos (v t))
  let δ : ℝ → ℝ := fun t ↦ u t - q * cos (θ t)
  let E : ℝ → ℝ := fun t ↦ S t * K t * sin (θ t) + S t * deriv R t * cos (θ t) +
    R t * δ t * cos (θ t)
  have hLp : LipschitzWith ⟨N, hN⟩ (responsePrimitive g) :=
    responsePrimitive_lipschitz hg.continuous hN hgN
  have hRac : AbsolutelyContinuousOnInterval R 0 period := by
    have hl := (rationalWeight_lipschitz hz).comp (affine_lipschitz hg 0 hz.le)
    change AbsolutelyContinuousOnInterval (rationalWeight z ∘ fun t ↦ z * g t) 0 period
    simpa only [zero_add] using hl.lipschitzOnWith.absolutelyContinuousOnInterval
  have hψac : AbsolutelyContinuousOnInterval ψ 0 period := by
    have hlip : LipschitzOnWith ⟨|p| + q, by positivity⟩ ψ (Icc 0 period) := by
      refine (convex_Icc 0 period).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hψ ?_
      intro t _
      change ‖p + q * cos (v t)‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (abs_add_le ..).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_of_pos hq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one (v t)) hq.le
    rw [← uIcc_of_le period_pos.le] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hΘ : LipschitzWith (⟨z, hz.le⟩ * ⟨N, hN⟩) θ := by
    have h := affine_lipschitz hLp 0 hz.le
    simpa only [zero_add] using h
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
  have huv : ContinuousOn u (Icc 0 period) := by
    have hc : ContinuousOn ψ (Icc 0 period) := fun t ht ↦ (hψ t ht).continuousWithinAt
    exact (continuous_cos.comp_continuousOn hc).mul
      (continuousOn_const.add (continuousOn_const.mul (continuous_cos.comp_continuousOn hv)))
  have hδc : ContinuousOn δ (Icc 0 period) :=
    huv.sub (continuousOn_const.mul hΘcos.continuousOn)
  rw [← uIcc_of_le period_pos.le] at hδc
  have hEi : IntervalIntegrable E MeasureTheory.volume 0 period :=
    (((hSac.continuousOn.mul hKc.continuousOn).mul hΘsin.continuousOn).intervalIntegrable.add
      ((hRac.intervalIntegrable_deriv.continuousOn_mul hSac.continuousOn).mul_continuousOn
        hΘcos.continuousOn)).add
        ((hRac.continuousOn.mul hδc).mul hΘcos.continuousOn).intervalIntegrable
  have hFTC := hSRac.integral_deriv_mul_eq_sub hXac
  have hFTC₀ : (∫ t in (0 : ℝ)..period, deriv (fun t ↦ S t * R t) t * X t +
      (S t * R t) * deriv X t) = 0 := by simpa [S, hψ₀, hψT] using hFTC
  have hid : (∫ t in (0 : ℝ)..period, deriv (fun t ↦ S t * R t) t * X t +
      (S t * R t) * deriv X t) =
      ∫ t in (0 : ℝ)..period, (S t * sin (θ t) - q * (R t * cos (θ t) ^ 2)) - E t := by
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
    have hθt : HasDerivAt θ (z * g t) t := (responsePrimitive_deriv hg.continuous t).const_mul z
    have hXt : deriv X t = z * g t * sin (θ t) := by
      have hh := (hθt.cos.neg).deriv
      change deriv X t = _ at hh
      rw [hh]
      ring
    have hRK : R t * (z * g t) = 1 - K t := by
      have hd : (z * g t) ^ 2 + z ≠ 0 := by positivity
      have he : 1 + z * g t ^ 2 ≠ 0 := by positivity
      dsimp [R, rationalWeight, K, forcingPeakKernel]
      field_simp [hd, he]
      ring
    rw [hSR, hXt]
    unfold X E δ
    linear_combination (S t * sin (θ t)) * hRK
  have hi₁ : IntervalIntegrable (fun t ↦ S t * sin (θ t)) MeasureTheory.volume 0 period :=
    (hSac.continuousOn.mul hΘsin.continuousOn).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun t ↦ q * (R t * cos (θ t) ^ 2)) MeasureTheory.volume 0 period :=
    (continuousOn_const.mul (hRac.continuousOn.mul (hΘcos.pow 2).continuousOn)).intervalIntegrable
  rw [hid, integral_sub (hi₁.sub hi₂) hEi, integral_sub hi₁ hi₂, integral_const_mul] at hFTC₀
  change |(∫ t in (0 : ℝ)..period, S t * sin (θ t)) -
      q * (∫ t in (0 : ℝ)..period, R t * cos (θ t) ^ 2)| ≤ _
  rw [sub_eq_iff_eq_add.mp hFTC₀, zero_add]
  let A := M * (1 + 3 * (Lg : ℝ))
  let B := 3 * M * (1 + 2*q)
  have hδb (t : ℝ) (ht : t ∈ Icc 0 period) : |δ t| ≤ M * (1 + 2*q) := by
    have hcx : |cos (v t) - cos (θ t)| ≤ M := by
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [hphase, show z * responsePrimitive g t + ψ t - θ t = ψ t by unfold θ; ring]
      exact hψb t ht
    have hcψ : |cos (ψ t) - 1| ≤ M := by
      simpa only [cos_zero, sub_zero] using (abs_cos_sub_cos_le (ψ t) 0).trans (by simp [hψb t ht])
    have decomp : δ t = cos (ψ t) * p + q * (cos (ψ t) * (cos (v t) - cos (θ t)) +
        (cos (ψ t) - 1) * cos (θ t)) := by unfold δ u; ring
    rw [decomp]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hq]
    have hb₁ := mul_le_mul (abs_cos_le_one (ψ t)) hpb (abs_nonneg _) zero_le_one
    have hb₂ := mul_le_mul (abs_cos_le_one (ψ t)) hcx (abs_nonneg _) zero_le_one
    have hb₃ := mul_le_mul hcψ (abs_cos_le_one (θ t)) (abs_nonneg _) hM
    have hb₄ : |cos (ψ t) * (cos (v t) - cos (θ t)) +
        (cos (ψ t) - 1) * cos (θ t)| ≤ 1 * M + M * 1 := by
      have hh := abs_add_le (cos (ψ t) * (cos (v t) - cos (θ t))) ((cos (ψ t) - 1) * cos (θ t))
      rw [abs_mul, abs_mul] at hh
      exact hh.trans (add_le_add hb₂ hb₃)
    exact (add_le_add hb₁ (mul_le_mul_of_nonneg_left hb₄ hq.le)).trans_eq (by ring)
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
    have hpz : |(0 : ℝ)| ≤ √z := by simp
    have hR' : |deriv R t| ≤ 3 * K t * Lg := by
      simpa only [zero_add] using deriv_rationalWeight_bound (p := 0) hg hz hpz t hg'
    have hR : |R t| ≤ 3 * H t := by
      simpa only [zero_add] using (rationalWeight_bounds (p := 0) g hz hpz t).2.1
    have hS : |S t| ≤ M := (Real.abs_sin_le_abs (x := ψ t)).trans (hψb t htt)
    have hnK : 0 ≤ K t := by dsimp [K, forcingPeakKernel]; positivity
    have hnH : 0 ≤ H t := by dsimp [H, forcingLogKernel]; positivity
    have h₁ : |S t * K t * sin (θ t)| ≤ M * K t * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnK]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hS hnK) (abs_sin_le_one _) (abs_nonneg _) (by positivity)
    have h₂ : |S t * deriv R t * cos (θ t)| ≤ M * (3 * K t * Lg) * 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hS hR' (abs_nonneg _) hM) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
    have h₃ : |R t * δ t * cos (θ t)| ≤ 3 * H t * (M * (1 + 2*q)) * 1 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hR (hδb t htt) (abs_nonneg _) (by positivity))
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

/-- After subtracting the signed second-order term, the zero-winding
Bessel-type estimate has an inverse-forcing remainder for each fixed damping. -/
theorem forcing_second_order_zero {g : ℝ → ℝ} {Lg : ℝ≥0} {N L₀ L₃ μ : ℝ}
    (hg : LipschitzWith Lg g) (hN : 0 ≤ N) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 ≤ L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) :
    ∃ C > 0, ∀ (a b : ℝ) (x : ℝ → ℝ),
      4 ≤ b / μ → 1 / μ ≤ √(b / μ) →
      IsForcedTrajectory cos g a b μ x → x 0 = 0 → x period = 0 →
      |a / μ + (1 / μ) / period * (∫ t in (0 : ℝ)..period,
          cos ((b / μ) * responsePrimitive g t)) -
        (1 / μ) ^ 2 / (2 * period) * (∫ t in (0 : ℝ)..period,
          rationalWeight (b / μ) ((b / μ) * g t))| ≤ C / (b / μ) := by
  let q := 1 / μ
  let A := 4 * (L₃ + period * L₀)
  let B := period + 2 * (L₃ + period * L₀)
  let U := 2 * period + 3 * (1 + period * (Lg : ℝ)) * A + 6 * q * B
  let W := 2 * q * U
  let C := q / period *
    (W * ((1 + 3 * (Lg : ℝ)) * A + 6 * (1 + 2 * q) * B) +
      q / 2 * ((1 + 3 * (Lg : ℝ)) * A) + W ^ 2 / 2 * period)
  have hq : 0 < q := by unfold q; positivity
  have hT₀ := period_pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hU : 0 < U := by unfold U; positivity
  have hW : 0 < W := by unfold W; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro a b x hz₄ hqs hx hx₀ hxT
  let z := b / μ
  let s := √z
  let p := a / μ
  let θ : ℝ → ℝ := fun t ↦ z * responsePrimitive g t
  let ψ : ℝ → ℝ := fun t ↦ x t - θ t
  let R : ℝ → ℝ := fun t ↦ rationalWeight z (z * g t)
  let K := forcingPeakKernel g z
  let H := forcingLogKernel g z
  let M := W / s
  have hz : 0 < z := lt_of_lt_of_le (by norm_num) hz₄
  have hs : 0 < s := sqrt_pos.mpr hz
  have hs2 : s ^ 2 = z := sq_sqrt hz.le
  have hM : 0 ≤ M := by unfold M; positivity
  have hψ₀ : ψ 0 = 0 := by simp [ψ, θ, responsePrimitive, hx₀]
  have hψT : ψ period = 0 := by simp [ψ, θ, responsePrimitive, hxT, hgzero]
  have hθ (t : ℝ) : HasDerivAt θ (z * g t) t :=
    (responsePrimitive_deriv hg.continuous t).const_mul z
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
  have hTF : period ∈ Icc 0 period := ⟨period_pos.le, le_rfl⟩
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
  have hpz : |p| ≤ s := hp₀.trans hqs
  obtain ⟨hPK, hLH⟩ := forcing_kernel_estimates hg.continuous h₀ h₃ hsub hz₄
  have hPK' (t : ℝ) (ht : t ∈ Icc 0 period) : (∫ r in (0 : ℝ)..t, K r) ≤ A / s :=
    (prefix_integral_le ht (continuous_forcingPeakKernel hg.continuous hz.le)
      (fun _ ↦ by unfold forcingPeakKernel; positivity)).trans hPK
  have hLH₀ : (∫ r in (0 : ℝ)..period, H r) ≤ 2 * B / s := by
    calc
      _ ≤ (B / z) * log z := hLH
      _ ≤ (B / z) * (2 * s) := mul_le_mul_of_nonneg_left (log_le_two_sqrt hz) (by positivity)
      _ = _ := by
        field_simp [hs.ne', hz.ne']
        linear_combination B * hs2
  have hLH' (t : ℝ) (ht : t ∈ Icc 0 period) : (∫ r in (0 : ℝ)..t, H r) ≤ 2 * B / s :=
    (prefix_integral_le ht (continuous_forcingLogKernel hg.continuous hz)
      (fun _ ↦ by unfold forcingLogKernel; positivity)).trans hLH₀
  have hOsc (t : ℝ) (ht : t ∈ Icc 0 period) :
      |∫ r in (0 : ℝ)..t, cos (x r)| ≤ U / s := by
    have he := forcedTrajectory_weightedIntegral_prefix continuous_cos
      (show Periodic cos period from cos_periodic)
      (by rw [integral_cos, sin_zero, sub_zero]; exact sin_two_pi)
      zero_le_one hN abs_cos_le_one hg hgN hμ hz hpz hx ht
    simp only [mul_one, one_pow] at he
    refine he.trans ?_
    calc
      _ ≤ 2 * period / s + 3 * (1 + period * (Lg : ℝ)) * (A / s) +
          3 / μ * (2 * B / s) := by
        exact add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hPK' t ht) (by positivity)))
          (mul_le_mul_of_nonneg_left (hLH' t ht) (by positivity))
      _ = _ := by unfold U q; ring

  have hRet : |p| * period ≤ q * (U / s) := by
    rw [hret_abs]
    exact mul_le_mul_of_nonneg_left (hOsc period hTF) hq.le
  have hpM : |p| ≤ M := by
    calc
      _ ≤ |p| * period := le_mul_of_one_le_right (abs_nonneg _) (by linarith [four_lt_period])
      _ ≤ q * (U / s) := hRet
      _ ≤ _ := by
        unfold M W
        exact (le_add_of_nonneg_right (show 0 ≤ q * (U / s) by positivity)).trans_eq (by ring)
  have hψM (t : ℝ) (ht : t ∈ Icc 0 period) : |ψ t| ≤ M := by
    rw [hψeq t ht]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hq]
    exact (add_le_add ((mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hRet)
      (mul_le_mul_of_nonneg_left (hOsc t ht) hq.le)).trans_eq (by unfold M W; ring)
  have hphase (t : ℝ) : x t = z * responsePrimitive g t + ψ t := by unfold ψ θ; ring
  have hSin := correction_first_term hg hz hq hM hψ hx.continuousOn hphase hψM hpM hψ₀ hψT hN hgN
  let S : ℝ → ℝ := fun t ↦ sin (ψ t) * sin (θ t)
  let D : ℝ → ℝ := fun t ↦ R t * cos (2 * θ t)
  let E : ℝ → ℝ := fun t ↦ (cos (ψ t) - 1) * cos (θ t)
  let Q : ℝ → ℝ := fun t ↦ R t * cos (θ t) ^ 2
  have hS : |(∫ t in (0 : ℝ)..period, S t) - q * (∫ t in (0 : ℝ)..period, Q t)| ≤
      W * ((1 + 3 * (Lg : ℝ)) * A + 6 * (1 + 2 * q) * B) / z := by
    refine hSin.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hPK (by positivity : 0 ≤ M * (1 + 3 * (Lg : ℝ))))
      (mul_le_mul_of_nonneg_left hLH₀ (by positivity : 0 ≤ 3 * M * (1 + 2 * q)))).trans_eq ?_)
    unfold M
    rw [← hs2]
    field_simp [hs.ne']
    ring
  have hD : |∫ t in (0 : ℝ)..period, D t| ≤ (1 + 3 * (Lg : ℝ)) * A / z := by
    refine (forcing_double_angle_bound hg hN hgN hz hgzero).trans
      ((mul_le_mul_of_nonneg_left hPK (by positivity : 0 ≤ (1 + 3 * (Lg : ℝ)) / s)).trans_eq ?_)
    change ((1 + 3 * (Lg : ℝ)) / s) * (A / s) = (1 + 3 * (Lg : ℝ)) * A / z
    rw [← hs2]
    field_simp [hs.ne']
  have hE : |∫ t in (0 : ℝ)..period, E t| ≤ (W ^ 2 / 2 * period) / z := by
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
    refine hi.trans_eq ?_
    unfold M
    rw [← hs2]
    field_simp [hs.ne']
  have hRc : Continuous R :=
    ((rationalWeight_lipschitz hz).continuous.comp
      (continuous_const.mul hg.continuous))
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
    rw [hphase t, show z * responsePrimitive g t = θ t from rfl, cos_add]
    unfold S E
    ring
  have hDc : Continuous D := hRc.mul (continuous_cos.comp (continuous_const.mul hθc))
  have hDint : IntervalIntegrable D MeasureTheory.volume 0 period := hDc.intervalIntegrable _ _
  have hQuad : (∫ t in (0 : ℝ)..period, Q t) =
      (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..period, R t) + (∫ t in (0 : ℝ)..period, D t)) := by
    rw [← integral_add (hRc.intervalIntegrable _ _) hDint, ← integral_const_mul]
    apply integral_congr
    intro t _
    change R t * cos (θ t) ^ 2 = (1 / 2 : ℝ) * (R t + R t * cos (2 * θ t))
    rw [cos_two_mul]
    ring
  change |p + q / period * (∫ t in (0 : ℝ)..period, cos (θ t)) -
      q ^ 2 / (2 * period) * (∫ t in (0 : ℝ)..period, R t)| ≤ C / z
  have heq : p + q / period * (∫ t in (0 : ℝ)..period, cos (θ t)) -
      q ^ 2 / (2 * period) * (∫ t in (0 : ℝ)..period, R t) =
        q / period * (((∫ t in (0 : ℝ)..period, S t) - q * (∫ t in (0 : ℝ)..period, Q t)) +
          q / 2 * (∫ t in (0 : ℝ)..period, D t) - (∫ t in (0 : ℝ)..period, E t)) := by
    have hp' : p = -(q / period * (∫ t in (0 : ℝ)..period, cos (x t))) := by
      calc
        p = (p * period) / period := (mul_div_cancel_right₀ p period_pos.ne').symm
        _ = _ := by rw [hret]; ring
    rw [hQuad, hp']
    linear_combination (q / period) * hTrig
  rw [heq, abs_mul, abs_of_pos (div_pos hq period_pos)]
  have hh : |(((∫ t in (0 : ℝ)..period, S t) - q * (∫ t in (0 : ℝ)..period, Q t)) +
      q / 2 * (∫ t in (0 : ℝ)..period, D t) - (∫ t in (0 : ℝ)..period, E t))| ≤
      |(∫ t in (0 : ℝ)..period, S t) - q * (∫ t in (0 : ℝ)..period, Q t)| +
        |q / 2 * (∫ t in (0 : ℝ)..period, D t)| + |∫ t in (0 : ℝ)..period, E t| :=
    (abs_sub_triangle ..).trans (add_le_add (abs_add_le ..) le_rfl)
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hS (mul_le_mul_of_nonneg_left hD (by positivity))) hE)
    (by positivity)).trans_eq (by unfold C; ring)

end Josephson

module

public import Josephson.Flow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The Laplace transform of the integral normalization of J₀. -/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Interval Topology

namespace Josephson

/-- Complex Laplace transform of the order-zero Bessel integral. -/
noncomputable def besselJ0Laplace (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, Complex.exp (-s * (x : ℂ)) * (besselJ 0 x : ℂ)

private noncomputable def laplaceDenominator (s : ℂ) (t : ℝ) : ℂ :=
  s - Complex.I * (Real.sin t : ℂ)

private theorem laplaceDenominator_re (s : ℂ) (t : ℝ) :
    (laplaceDenominator s t).re = s.re := by
  simp [laplaceDenominator, Complex.mul_re]

private theorem laplaceDenominator_ne {s : ℂ} (hs : 0 < s.re) (t : ℝ) :
    laplaceDenominator s t ≠ 0 := by
  intro h
  have h' := laplaceDenominator_re s t
  rw [h, Complex.zero_re] at h'
  exact hs.ne' h'.symm

private noncomputable def resolventMean (s : ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..period, (laplaceDenominator s t)⁻¹) / (period : ℂ)

private theorem continuous_laplaceDenominator (s : ℂ) :
    Continuous (laplaceDenominator s) := by
  unfold laplaceDenominator
  fun_prop

private theorem continuous_resolvent {s : ℂ} (hs : 0 < s.re) :
    Continuous (fun t ↦ (laplaceDenominator s t)⁻¹) :=
  (continuous_laplaceDenominator s).inv₀ (laplaceDenominator_ne hs)

private theorem integral_plane_wave (x : ℝ) :
    (∫ t in (0 : ℝ)..period, Complex.exp (Complex.I * ((x * sin t : ℝ) : ℂ))) =
      (period : ℂ) * (besselJ 0 x : ℂ) := by
  let wave : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((x * sin t : ℝ) : ℂ))
  let opposite : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * ((x * sin t : ℝ) : ℂ)))
  have hw : Continuous wave := by dsimp [wave]; fun_prop
  have hop : Continuous opposite := by dsimp [opposite]; fun_prop
  have hreflect : (fun t ↦ wave (period - t)) = opposite := by
    funext t
    simp only [wave, opposite, period, sin_two_pi_sub, mul_neg,
      Complex.ofReal_neg]
  have hf : (∫ t in (0 : ℝ)..period, opposite t) =
      ∫ t in (0 : ℝ)..period, wave t := by
    rw [← hreflect, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  change (∫ t in (0 : ℝ)..period, wave t) = _
  calc
    _ = ((∫ t in (0 : ℝ)..period, wave t) + (∫ t in (0 : ℝ)..period, opposite t)) / 2 := by
      rw [hf]
      ring
    _ = ∫ t in (0 : ℝ)..period, (Real.cos (x * sin t) : ℂ) := by
      rw [← intervalIntegral.integral_add (hw.intervalIntegrable _ _)
        (hop.intervalIntegrable _ _), ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [wave, opposite, Complex.ofReal_cos, Complex.cos]
      rw [mul_comm Complex.I, neg_mul]
    _ = _ := by
      rw [intervalIntegral.integral_ofReal]
      unfold besselJ
      simp only [Int.cast_zero, zero_mul, zero_sub, Real.cos_neg, Complex.ofReal_div]
      have hT : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
      field_simp [hT]

private theorem besselJ0Laplace_eq_resolventMean (s : ℂ) (hs : 0 < s.re) :
    besselJ0Laplace s = resolventMean s := by
  let α : Measure ℝ := volume.restrict (Ioi 0)
  let β : Measure ℝ := volume.restrict (Ioc 0 period)
  let V : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (-(laplaceDenominator s t) * (x : ℂ))
  have hV : Continuous (Function.uncurry V) := by
    dsimp [V, Function.uncurry, laplaceDenominator]
    fun_prop
  have hnorm (xt : ℝ × ℝ) :
      ‖Function.uncurry V xt‖ = Real.exp (-s.re * xt.1) := by
    simp [V, Function.uncurry, Complex.norm_exp, Complex.mul_re, laplaceDenominator_re]
  have hi : Integrable (Function.uncurry V) (α.prod β) := by
    have hmajor : Integrable (fun x ↦ Real.exp (-s.re * x)) α :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    exact (hmajor.comp_fst β).mono' hV.aestronglyMeasurable
      (Eventually.of_forall fun xt ↦ (hnorm xt).le)
  have hX (x : ℝ) : (∫ t, V x t ∂β) =
      (period : ℂ) * (Complex.exp (-s * (x : ℂ)) * (besselJ 0 x : ℂ)) := by
    have hpw (t : ℝ) : V x t = Complex.exp (-s * (x : ℂ)) *
        Complex.exp (Complex.I * ((x * sin t : ℝ) : ℂ)) := by
      unfold V laplaceDenominator
      rw [← Complex.exp_add, Complex.ofReal_mul]
      congr 1
      ring
    change (∫ t in Ioc 0 period, V x t) = _
    simp_rw [hpw]
    rw [← intervalIntegral.integral_of_le period_pos.le, intervalIntegral.integral_const_mul,
      integral_plane_wave]
    ring
  have hT (t : ℝ) : (∫ x, V x t ∂α) = (laplaceDenominator s t)⁻¹ := by
    have hr : (-(laplaceDenominator s t)).re < 0 := by
      rw [Complex.neg_re, laplaceDenominator_re]; linarith
    have h := integral_exp_mul_complex_Ioi hr (0 : ℝ)
    simpa [α, V, div_eq_mul_inv] using h
  have hswap := integral_integral_swap hi
  simp_rw [hX, hT] at hswap
  rw [MeasureTheory.integral_const_mul] at hswap
  change (period : ℂ) * besselJ0Laplace s =
      (∫ t in Ioc 0 period, (laplaceDenominator s t)⁻¹) at hswap
  have hP : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  apply (eq_div_iff hP).2
  rw [mul_comm, hswap, intervalIntegral.integral_of_le period_pos.le]

/-- The Laplace transform has positive real part on the right half-plane. -/
theorem besselJ0Laplace_re_pos (s : ℂ) (hs : 0 < s.re) :
    0 < (besselJ0Laplace s).re := by
  rw [besselJ0Laplace_eq_resolventMean s hs, resolventMean, Complex.div_ofReal_re]
  rw [intervalIntegral.integral_of_le period_pos.le]
  have hc := continuous_resolvent hs
  have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) period
  have hi' := hi.1
  change 0 < RCLike.re (∫ t in Ioc 0 period, (laplaceDenominator s t)⁻¹) / period
  rw [← integral_re hi']
  apply div_pos _ period_pos
  have hp (t : ℝ) : 0 < ((laplaceDenominator s t)⁻¹).re := by
    rw [Complex.inv_re, laplaceDenominator_re]
    exact div_pos hs (Complex.normSq_pos.mpr (laplaceDenominator_ne hs t))
  apply (integral_pos_iff_support_of_nonneg (fun t ↦ (hp t).le) hi'.re).2
  have hsupport : Function.support (fun t ↦ ((laplaceDenominator s t)⁻¹).re) = univ :=
    Set.eq_univ_of_forall fun t ↦ (hp t).ne'
  rw [hsupport, Measure.restrict_apply_univ]
  simp [Real.volume_Ioc, period_pos]

private theorem le_norm_laplaceDenominator {s : ℂ} (t : ℝ) :
    s.re ≤ ‖laplaceDenominator s t‖ := by
  rw [← laplaceDenominator_re s t]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

private noncomputable def resolventDerivative (s : ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..period, -((laplaceDenominator s t) ^ 2)⁻¹) / (period : ℂ)

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_resolventMean {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt resolventMean (resolventDerivative s) s := by
  let S := {w : ℂ | s.re / 2 < w.re}
  have hhalf : 0 < s.re / 2 := by positivity
  have hS : S ∈ 𝓝 s :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) (by
      change s.re / 2 < s.re
      linarith)
  have hpos : ∀ w ∈ S, 0 < Complex.re w := fun w hw ↦ hhalf.trans hw
  have h :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t ↦ (laplaceDenominator w t)⁻¹)
      (F' := fun w t ↦ -((laplaceDenominator w t) ^ 2)⁻¹)
      (μ := volume) (a := (0 : ℝ)) (b := period)
      (bound := fun _ ↦ ((s.re / 2) ^ 2)⁻¹) hS
      (Filter.Eventually.mono hS fun w hw ↦ (continuous_resolvent (hpos w hw)).aestronglyMeasurable)
      ((continuous_resolvent hs).intervalIntegrable _ _)
      (by
        have hc := ((continuous_laplaceDenominator s).pow 2).inv₀
          (fun t ↦ pow_ne_zero _ (laplaceDenominator_ne hs t))
        exact hc.neg.aestronglyMeasurable)
      (Eventually.of_forall fun t _ w hw ↦ by
        rw [norm_neg, norm_inv, norm_pow]
        have hnorm := (hpos w hw).trans_le (le_norm_laplaceDenominator t)
        exact (inv_le_inv₀ (pow_pos hnorm 2) (pow_pos hhalf 2)).2
          (pow_le_pow_left₀ hhalf.le ((show s.re / 2 < w.re from hw).le.trans
            (le_norm_laplaceDenominator t)) 2))
      (intervalIntegrable_const)
      (Eventually.of_forall fun t _ w hw ↦ by
        have hd : HasDerivAt (fun v ↦ laplaceDenominator v t) 1 w :=
          (hasDerivAt_id w).sub_const _
        convert hd.inv (laplaceDenominator_ne (hpos w hw) t) using 1
        simp only [neg_div, one_div])
  exact h.2.div_const _

private theorem resolvent_integrand_ode {s : ℂ} (hs : 0 < s.re) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.I * (Real.cos t : ℂ) / laplaceDenominator s t)
      ((s ^ 2 + 1) * (-((laplaceDenominator s t) ^ 2)⁻¹) +
        s * (laplaceDenominator s t)⁻¹) t := by
  have hsin := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  have hcos := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  change HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos t : ℂ) t at hsin
  change HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) ((-Real.sin t : ℝ) : ℂ) t at hcos
  have hd := (hsin.const_mul Complex.I).const_sub s
  have hh := (hcos.const_mul Complex.I).div hd (laplaceDenominator_ne hs t)
  refine hh.congr_deriv ?_
  have htrig : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have hI := Complex.I_sq
  simp only [Complex.ofReal_neg, laplaceDenominator]
  have hne : s - Complex.I * (Real.sin t : ℂ) ≠ 0 := laplaceDenominator_ne hs t
  field_simp [hne]
  linear_combination (norm := ring) htrig * (Complex.I ^ (2 : ℕ) : ℂ) + hI

private theorem resolventMean_ode {s : ℂ} (hs : 0 < s.re) :
    (s ^ 2 + 1) * resolventDerivative s + s * resolventMean s = 0 := by
  have hC := continuous_resolvent hs
  have hD : Continuous (fun t ↦ -((laplaceDenominator s t) ^ 2)⁻¹) :=
    (((continuous_laplaceDenominator s).pow 2).inv₀
      (fun t ↦ pow_ne_zero _ (laplaceDenominator_ne hs t))).neg
  rw [resolventDerivative, resolventMean, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hD.const_mul (s ^ 2 + 1)).intervalIntegrable 0 period)
      ((hC.const_mul s).intervalIntegrable 0 period)]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ resolvent_integrand_ode hs t)
    (((hD.const_mul (s ^ 2 + 1)).add (hC.const_mul s)).intervalIntegrable 0 period)
  rw [hFTC]
  simp [laplaceDenominator, period, Real.sin_two_pi, Real.cos_two_pi]

private noncomputable def laplaceInvariant (s : ℂ) : ℂ :=
  (s ^ 2 + 1) * (resolventMean s) ^ 2

private theorem hasDerivAt_laplaceInvariant {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt laplaceInvariant 0 s := by
  have hP := ((hasDerivAt_id s).pow 2).add_const 1
  have hF := (hasDerivAt_resolventMean hs).pow 2
  refine (hP.mul hF).congr_deriv ?_
  have h := resolventMean_ode hs
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq, Pi.pow_apply, mul_one]
  linear_combination (norm := ring) (2 * resolventMean s) * h

private theorem laplaceInvariant_const {w s : ℂ} (hw : 0 < w.re) (hs : 0 < s.re) :
    laplaceInvariant w = laplaceInvariant s := by
  let S := {z : ℂ | 0 < z.re}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hd : ∀ z ∈ S, HasDerivAt laplaceInvariant 0 z :=
    fun _ hz ↦ hasDerivAt_laplaceInvariant hz
  refine (convex_halfSpace_re_gt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt) ?_ hw hs
  intro z hz
  rw [fderivWithin_of_isOpen ho hz, (hd z hz).hasFDerivAt.fderiv]
  simp

private theorem mul_resolventMean_real_bound {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) * resolventMean (r : ℂ) - 1‖ ≤ r⁻¹ := by
  have hre : 0 < (r : ℂ).re := by simpa using hr
  have hP : (period : ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
  have hc := continuous_resolvent hre
  have havg : (r : ℂ) * resolventMean (r : ℂ) - 1 =
      (∫ t in (0 : ℝ)..period, (r : ℂ) * (laplaceDenominator (r : ℂ) t)⁻¹ - 1) /
        (period : ℂ) := by
    rw [resolventMean, ← mul_div_assoc, intervalIntegral.integral_sub
      ((hc.const_mul (r : ℂ)).intervalIntegrable 0 period) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [hP, sub_div]
  rw [havg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos period_pos]
  apply (div_le_iff₀ period_pos).2
  have hbound : ∀ t ∈ uIoc (0 : ℝ) period,
      ‖(r : ℂ) * (laplaceDenominator (r : ℂ) t)⁻¹ - 1‖ ≤ r⁻¹ := by
    intro t _
    have hd := laplaceDenominator_ne hre t
    have hpw : (r : ℂ) * (laplaceDenominator (r : ℂ) t)⁻¹ - 1 =
        (Complex.I * (Real.sin t : ℂ)) / laplaceDenominator (r : ℂ) t := by
      field_simp [hd]
      simp [laplaceDenominator]
    rw [hpw, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : r ≤ ‖laplaceDenominator (r : ℂ) t‖ :=
      le_norm_laplaceDenominator (s := (r : ℂ)) t
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (hr.le.trans hle)).trans
      (by simpa only [one_div] using (inv_le_inv₀ (hr.trans_le hle) hr).2 hle)
  simpa [abs_of_pos period_pos] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private theorem tendsto_mul_resolventMean_real :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * resolventMean (r : ℂ)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ mul_resolventMean_real_bound hr)
    tendsto_inv_atTop_zero

private theorem tendsto_laplaceInvariant_real :
    Tendsto (fun r : ℝ ↦ laplaceInvariant (r : ℂ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h : Tendsto (fun r : ℝ ↦ (1 + ((r⁻¹ : ℝ) : ℂ) ^ 2) *
      ((r : ℂ) * resolventMean (r : ℂ)) ^ 2) atTop (𝓝 1) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_pow, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hinv.pow 2)).mul
        (tendsto_mul_resolventMean_real.pow 2)
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [Complex.ofReal_inv, laplaceInvariant]
  field_simp [hr']

/-- The squared Laplace transform of J₀ equals the reciprocal of 1+s². -/
theorem besselJ0Laplace_sq (s : ℂ) (hs : 0 < s.re) :
    (s ^ 2 + 1) * (besselJ0Laplace s) ^ 2 = 1 := by
  rw [besselJ0Laplace_eq_resolventMean s hs]
  change laplaceInvariant s = 1
  have ht : Tendsto (fun r : ℝ ↦ laplaceInvariant (r : ℂ)) atTop (𝓝 (laplaceInvariant s)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
      laplaceInvariant_const hs (show 0 < (r : ℂ).re from hr))
  exact tendsto_nhds_unique ht tendsto_laplaceInvariant_real

end Josephson

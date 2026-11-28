module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Josephson.Fresnel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Stationary phase for a quadratic endpoint

The constant part of the amplitude is scaled to a Fresnel integral. The
remaining amplitude vanishes at the critical point. On a short initial
interval it is bounded by its Lipschitz estimate. On the rest of the
interval one integration by parts gives a logarithmic bound.
-/

@[expose] public section

open Real Set Filter intervalIntegral MeasureTheory
open scoped Topology Interval NNReal

namespace Josephson

private noncomputable def quadraticPhase (q : ℂ) (z x : ℝ) : ℂ :=
  Complex.exp (q * (z : ℂ) * (x : ℂ) ^ 2)

private theorem continuous_quadraticPhase (q : ℂ) (z : ℝ) :
    Continuous (quadraticPhase q z) := by
  unfold quadraticPhase
  fun_prop

private theorem norm_quadraticPhase {q : ℂ} (hq : q.re = 0) (z x : ℝ) :
    ‖quadraticPhase q z x‖ = 1 := by
  unfold quadraticPhase
  rw [Complex.norm_exp]
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    hq, zero_mul, mul_zero, sub_zero, exp_zero]

private theorem quadraticPhase_hasDerivAt (q : ℂ) (z x : ℝ) :
    HasDerivAt (quadraticPhase q z)
      ((2 * q * (z : ℂ) * (x : ℂ)) * quadraticPhase q z x) x := by
  have h := (((hasDerivAt_id x).pow 2).ofReal_comp.const_mul (q * (z : ℂ))).cexp
  convert h using 1
  · funext y
    simp [quadraticPhase, Pi.pow_apply]
  · simp [quadraticPhase, Pi.pow_apply]
    ring

private theorem vanishing_amplitude_tail_bound {q : ℂ}
    (hqre : q.re = 0) (hqnorm : ‖q‖ = 1) {z d R N : ℝ}
    (hz : 0 < z) (hd : 0 < d) (hdR : d ≤ R)
    {a a' : ℝ → ℂ}
    (ha : ContinuousOn a (Icc d R)) (ha' : ContinuousOn a' (Icc d R))
    (had : ∀ x ∈ Ioo d R, HasDerivAt a (a' x) x)
    (haN : ∀ x ∈ Icc d R, ‖a x‖ ≤ N * x) (ha'N : ∀ x ∈ Icc d R, ‖a' x‖ ≤ N) :
    ‖∫ x in d..R, a x * quadraticPhase q z x‖ ≤
      (N / z) * (1 + log (R / d)) := by
  let κ : ℂ := 2 * q * (z : ℂ)
  have hκ : ‖κ‖ = 2 * z := by
    dsimp [κ]
    simp only [norm_mul, Complex.norm_ofNat, hqnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hz]
  have hκ₀ : κ ≠ 0 := by
    have hp : 0 < ‖κ‖ := hκ ▸ by positivity
    exact norm_pos_iff.mp hp
  let W : ℝ → ℂ := fun x ↦ a x / (κ * (x : ℂ))
  let W' : ℝ → ℂ := fun x ↦ (a' x * (x : ℂ) - a x) / (κ * (x : ℂ) ^ 2)
  have hx₀ (x : ℝ) (hx : x ∈ Icc d R) : 0 < x := hd.trans_le hx.1
  have hcomplex : Continuous (fun x : ℝ ↦ (x : ℂ)) := Complex.continuous_ofReal
  have hW : ContinuousOn W (Icc d R) :=
    ha.div (hcomplex.const_mul κ).continuousOn
      (fun x hx ↦ mul_ne_zero hκ₀ (Complex.ofReal_ne_zero.mpr (hx₀ x hx).ne'))
  have hW' : ContinuousOn W' (Icc d R) :=
    (ha'.mul hcomplex.continuousOn |>.sub ha).div ((hcomplex.pow 2).const_mul κ).continuousOn
      (fun x hx ↦ mul_ne_zero hκ₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hx₀ x hx).ne')))
  have hder (x : ℝ) (hx : x ∈ Ioo d R) : HasDerivAt W (W' x) x := by
    have hc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.trans hx.1).ne'
    have he : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    convert (had x hx).div (he.const_mul κ) (mul_ne_zero hκ₀ hc) using 1
    unfold W'
    field_simp [hκ₀, hc]
  let V := quadraticPhase q z
  let V' : ℝ → ℂ := fun x ↦ (κ * (x : ℂ)) * V x
  have hV : Continuous V := continuous_quadraticPhase q z
  have hV' : Continuous V' := (hcomplex.const_mul κ).mul hV
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := d) (b := R) (u := W) (u' := W') (v := V) (v' := V')
    (by simpa only [uIcc_of_le hdR] using hW) hV.continuousOn
    (by simpa only [min_eq_left hdR, max_eq_right hdR] using hder)
    (fun x _ ↦ quadraticPhase_hasDerivAt q z x)
    (hW'.intervalIntegrable_of_Icc hdR) (hV'.intervalIntegrable _ _)
  have hl : (∫ x in d..R, W x * V' x) = ∫ x in d..R, a x * V x := by
    apply integral_congr
    rw [uIcc_of_le hdR]
    intro x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx₀ x hx).ne'
    change a x / (κ * (x : ℂ)) * ((κ * (x : ℂ)) * V x) = a x * V x
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hκ₀ hxc)]
  rw [hl] at hibp
  have normW (x : ℝ) (hx : x ∈ Icc d R) : ‖W x‖ ≤ N / (2 * z) := by
    have hxp := hx₀ x hx
    unfold W
    rw [norm_div, norm_mul, hκ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxp]
    refine (div_le_div_of_nonneg_right (haN x hx) (by positivity)).trans_eq ?_
    field_simp
  have normW' (x : ℝ) (hx : x ∈ Icc d R) : ‖W' x‖ ≤ (N / z) * x⁻¹ := by
    have hxp := hx₀ x hx
    unfold W'
    rw [norm_div, norm_mul κ, hκ, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxp]
    have hu : ‖a' x * (x : ℂ) - a x‖ ≤ 2 * (N * x) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxp]
      linarith only [mul_le_mul_of_nonneg_right (ha'N x hx) hxp.le, haN x hx]
    refine (div_le_div_of_nonneg_right hu (by positivity)).trans_eq ?_
    field_simp
  have hmajor : ContinuousOn (fun x : ℝ ↦ (N / z) * x⁻¹) (Icc d R) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx ↦ (hx₀ x hx).ne'))
  have hnormIntegrand : ContinuousOn (fun x ↦ ‖W' x * V x‖) (Icc d R) :=
    (hW'.mul hV.continuousOn).norm
  have hinter : ‖∫ x in d..R, W' x * V x‖ ≤ (N / z) * log (R / d) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hdR).trans ?_
    rw [← integral_inv_of_pos hd (hd.trans_le hdR), ← intervalIntegral.integral_const_mul]
    refine integral_mono_on hdR (hnormIntegrand.intervalIntegrable_of_Icc hdR)
      (hmajor.intervalIntegrable_of_Icc hdR) (fun x hx ↦ ?_)
    rw [norm_mul, show ‖V x‖ = 1 from norm_quadraticPhase hqre z x, mul_one]
    exact normW' x hx
  change ‖∫ x in d..R, a x * V x‖ ≤ _
  rw [hibp]
  calc
    _ ≤ ‖W R * V R‖ + ‖W d * V d‖ + ‖∫ x in d..R, W' x * V x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ N / (2 * z) + N / (2 * z) + (N / z) * log (R / d) := by
      simp only [norm_mul, show ∀ x, ‖V x‖ = 1 from norm_quadraticPhase hqre z, mul_one]
      exact add_le_add (add_le_add (normW R ⟨hdR, le_rfl⟩)
        (normW d ⟨le_rfl, hdR⟩)) hinter
    _ = _ := by ring

private theorem quadratic_vanishing_amplitude_bound {q : ℂ}
    (hqre : q.re = 0) (hqnorm : ‖q‖ = 1) {R N : ℝ}
    (hN : 0 ≤ N) {a a' : ℝ → ℂ}
    (ha : ContinuousOn a (Icc 0 R)) (ha' : ContinuousOn a' (Icc 0 R))
    (had : ∀ x ∈ Ioo 0 R, HasDerivAt a (a' x) x)
    (haN : ∀ x ∈ Icc 0 R, ‖a x‖ ≤ N * x) (ha'N : ∀ x ∈ Icc 0 R, ‖a' x‖ ≤ N)
    {z : ℝ} (hz : 0 < z) (hzR : 1 / √z ≤ R) :
    ‖(↑(√z) : ℂ) * (∫ x in (0 : ℝ)..R, a x * quadraticPhase q z x)‖ ≤
      N / √z * (2 + log (R * √z)) := by
  let d := 1 / √z
  have hs : 0 < √z := sqrt_pos.2 hz
  have hd : 0 < d := one_div_pos.mpr hs
  have hdR : d ≤ R := hzR
  have hu : Icc (0 : ℝ) d ⊆ Icc 0 R := Icc_subset_Icc_right hdR
  have hv : Icc d R ⊆ Icc 0 R := Icc_subset_Icc_left hd.le
  have hh : ContinuousOn (fun x ↦ a x * quadraticPhase q z x) (Icc 0 R) :=
    ha.mul (continuous_quadraticPhase q z).continuousOn
  have hsplit := integral_add_adjacent_intervals (μ := volume)
    ((hh.mono hu).intervalIntegrable_of_Icc hd.le)
    ((hh.mono hv).intervalIntegrable_of_Icc hdR)
  have hhead : ‖∫ x in (0 : ℝ)..d, a x * quadraticPhase q z x‖ ≤ N * d ^ 2 := by
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := d)
      (f := fun x ↦ a x * quadraticPhase q z x) (C := N * d)
      (fun x hx ↦ by
        have hx' := uIoc_subset_uIcc hx
        rw [uIcc_of_le hd.le] at hx'
        rw [norm_mul, norm_quadraticPhase hqre, mul_one]
        exact (haN x (hu hx')).trans (mul_le_mul_of_nonneg_left hx'.2 hN))
    rw [sub_zero, abs_of_pos hd, mul_assoc, ← pow_two] at h
    exact h
  have htail := vanishing_amplitude_tail_bound hqre hqnorm hz hd hdR (ha.mono hv) (ha'.mono hv)
    (fun x hx ↦ had x ⟨hd.trans hx.1, hx.2⟩)
    (fun x hx ↦ haN x (hv hx)) (fun x hx ↦ ha'N x (hv hx))
  rw [← hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hhead htail)) hs.le).trans_eq ?_
  have hd' : R / d = R * √z := by simp [d, div_eq_mul_inv]
  rw [hd']
  unfold d
  rw [div_pow, one_pow, sq_sqrt hz.le]
  calc
    _ = √z * (N / z * (2 + log (R * √z))) := by ring
    _ = _ := by
      have hmul : √z * (N / z) = N / √z := by
        field_simp
        rw [sq_sqrt hz.le, mul_comm]
      rw [← mul_assoc, hmul]

private theorem quadratic_remainder_tendsto_zero {q : ℂ}
    (hqre : q.re = 0) (hqnorm : ‖q‖ = 1) {a : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (ha : ContDiffOn ℝ 1 a (Icc 0 R)) :
    Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
      (∫ x in (0 : ℝ)..R, (a x - a 0) * quadraticPhase q z x))
      atTop (𝓝 0) := by
  let a' := derivWithin a (Icc 0 R)
  have ha' : ContinuousOn a' (Icc 0 R) :=
    ha.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) ha'.norm
  let N := ‖a' x₀‖
  have hN : 0 ≤ N := norm_nonneg _
  have ha'N : ∀ x ∈ Icc 0 R, ‖a' x‖ ≤ N := fun x hx ↦ hmax hx
  have had (x : ℝ) (hx : x ∈ Icc 0 R) : HasDerivWithinAt a (a' x) (Icc 0 R) x :=
    (ha.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hvanish (x : ℝ) (hx : x ∈ Icc 0 R) : ‖a x - a 0‖ ≤ N * x := by
    have h := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      had ha'N ⟨le_rfl, hR.le⟩ hx
    simpa only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1] using h
  have haDiff (x : ℝ) (hx : x ∈ Ioo 0 R) :
      HasDerivAt (fun x ↦ a x - a 0) (a' x) x :=
    ((had x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).sub_const _
  have hsqrt : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hscaled : Tendsto (fun z : ℝ ↦ R * √z) atTop atTop :=
    hsqrt.const_mul_atTop hR
  have hlog : Tendsto (fun y : ℝ ↦ log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hdecay : Tendsto (fun z : ℝ ↦ N / √z * (2 + log (R * √z))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun z : ℝ ↦ (2 * N) * (√z)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp hsqrt).const_mul (2 * N)
    have h₂ : Tendsto (fun z : ℝ ↦ (N * R) * (log (R * √z) / (R * √z)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (hlog.comp hscaled).const_mul (N * R)
    have hsum : Tendsto (fun z : ℝ ↦ (2 * N) * (√z)⁻¹ +
        (N * R) * (log (R * √z) / (R * √z))) atTop (𝓝 0) := by
      simpa only [add_zero] using h₁.add h₂
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [(sqrt_pos.2 hz).ne', hR.ne']
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
  filter_upwards [eventually_gt_atTop (0 : ℝ), hscaled.eventually_ge_atTop 1] with z hz hzR
  have hcutoff : 1 / √z ≤ R :=
    (div_le_iff₀ (sqrt_pos.2 hz)).mpr hzR
  exact quadratic_vanishing_amplitude_bound hqre hqnorm hN
    (ha.continuousOn.sub continuousOn_const) ha' haDiff hvanish ha'N hz hcutoff

private theorem quadratic_scaled_integral (q : ℂ) {z : ℝ} (hz : 0 < z) (R : ℝ) :
    (↑(√z) : ℂ) * (∫ x in (0 : ℝ)..R, quadraticPhase q z x) =
      ∫ x in (0 : ℝ)..(√z * R), Complex.exp (q * (x : ℂ) ^ 2) := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (q * (x : ℂ) ^ 2)
  have hchange (x : ℝ) : quadraticPhase q z x = f (√z * x) := by
    unfold quadraticPhase f
    rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow (√z), sq_sqrt hz.le, mul_assoc]
  simp_rw [hchange, ← Complex.real_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero]
  rfl

/-- One-sided quadratic stationary phase with the coefficient of its pure Fresnel integral. -/
theorem quadratic_stationary_phase {q L : ℂ} (hqre : q.re = 0) (hqnorm : ‖q‖ = 1)
    {a : ℝ → ℂ} {R : ℝ} (hR : 0 < R) (ha : ContDiffOn ℝ 1 a (Icc 0 R))
    (hFresnel : Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, Complex.exp (q * (x : ℂ) ^ 2))
      atTop (𝓝 L)) :
    Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
      (∫ x in (0 : ℝ)..R, a x * Complex.exp (q * (z : ℂ) * (x : ℂ) ^ 2)))
      atTop (𝓝 (a 0 * L)) := by
  have hT : Tendsto (fun z : ℝ ↦ √z * R) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_mul_const hR
  have hconstant : Tendsto (fun z : ℝ ↦ a 0 * ((↑(√z) : ℂ) *
      (∫ x in (0 : ℝ)..R, quadraticPhase q z x))) atTop (𝓝 (a 0 * L)) := by
    refine ((hFresnel.comp hT).const_mul (a 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [quadratic_scaled_integral q hz R]
    rfl
  have hsum := hconstant.add (quadratic_remainder_tendsto_zero hqre hqnorm hR ha)
  rw [add_zero] at hsum
  refine hsum.congr (fun z ↦ ?_)
  change _ = (↑(√z) : ℂ) * (∫ x in (0 : ℝ)..R, a x * quadraticPhase q z x)
  have hcont : ContinuousOn (quadraticPhase q z) (Icc 0 R) :=
    (continuous_quadraticPhase q z).continuousOn
  have hsplit (x : ℝ) : a x * quadraticPhase q z x =
      a 0 * quadraticPhase q z x + (a x - a 0) * quadraticPhase q z x := by ring
  simp_rw [hsplit]
  have hInt₁ : IntervalIntegrable (fun x ↦ a 0 * quadraticPhase q z x) volume 0 R :=
    (continuousOn_const.mul hcont).intervalIntegrable_of_Icc hR.le
  have hInt₂ : IntervalIntegrable (fun x ↦ (a x - a 0) * quadraticPhase q z x) volume 0 R :=
    ((ha.continuousOn.sub continuousOn_const).mul hcont).intervalIntegrable_of_Icc hR.le
  rw [integral_add hInt₁ hInt₂, intervalIntegral.integral_const_mul, mul_add]
  ring

/-- One-sided quadratic stationary phase with positive frequency. -/
theorem quadratic_stationary_phase_pos {a : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ContDiffOn ℝ 1 a (Icc 0 R)) :
    Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
      (∫ x in (0 : ℝ)..R, a x * Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) ^ 2)))
      atTop (𝓝 (a 0 * ((↑(√π / 2) : ℂ) *
        Complex.exp ((↑(π / 4) : ℂ) * Complex.I)))) :=
  quadratic_stationary_phase Complex.I_re Complex.norm_I hR ha tendsto_fresnel_pos

/-- One-sided quadratic stationary phase with negative frequency. -/
theorem quadratic_stationary_phase_neg {a : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ContDiffOn ℝ 1 a (Icc 0 R)) :
    Tendsto (fun z : ℝ ↦ (↑(√z) : ℂ) *
      (∫ x in (0 : ℝ)..R, a x * Complex.exp ((-Complex.I) * (z : ℂ) * (x : ℂ) ^ 2)))
      atTop (𝓝 (a 0 * ((↑(√π / 2) : ℂ) *
        Complex.exp ((↑(-(π / 4)) : ℂ) * Complex.I)))) :=
  quadratic_stationary_phase (q := -Complex.I) (by simp) (by simp) hR ha tendsto_fresnel_neg

end Josephson

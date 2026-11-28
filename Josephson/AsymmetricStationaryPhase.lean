module

public import Josephson.AsymmetricForcing
public import Josephson.StationaryBesselProfile
import Josephson.StationaryEndpoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Stationary phase for the asymmetric forcing

The smooth extensions on the two sides of the corner have different second
derivatives. Each side gives a Fresnel term with its own square-root factor.
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Interval Topology

namespace Josephson

private noncomputable def phasePiece (c d t : ℝ) : ℝ :=
  c * sin t - (t / 2 + sin t * cos t / 2) / π + d

private theorem contDiff_phasePiece (c d : ℝ) : ContDiff ℝ 4 (phasePiece c d) := by
  unfold phasePiece
  fun_prop

private theorem phasePiece_hasDerivAt (c d t : ℝ) :
    HasDerivAt (phasePiece c d) (c * cos t - (cos t)^2 / π) t := by
  have hSin := hasDerivAt_sin t
  have hCos := hasDerivAt_cos t
  have h := ((hSin.const_mul c).sub (((hasDerivAt_id t).div_const 2 |>.add
    ((hSin.mul hCos).div_const 2)).div_const π)).const_add d
  convert h using 1
  · funext s
    simp only [phasePiece, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    ring
  · field_simp [Real.pi_ne_zero]
    nlinarith only [Real.sin_sq_add_cos_sq t]

private theorem phasePiece_deriv (c d : ℝ) :
    deriv (phasePiece c d) = fun t ↦ c * cos t - (cos t)^2 / π :=
  funext fun t ↦ (phasePiece_hasDerivAt c d t).deriv

private theorem phasePiece_critical (c d : ℝ) :
    deriv (phasePiece c d) (π / 2) = 0 := by
  simp [phasePiece_deriv, cos_pi_div_two]

private theorem phasePiece_second (c d : ℝ) :
    deriv (deriv (phasePiece c d)) (π / 2) = -c := by
  rw [phasePiece_deriv]
  simpa [Pi.sub_def, cos_pi_div_two, sin_pi_div_two] using
    (((hasDerivAt_cos (π / 2)).const_mul c).sub
      (((hasDerivAt_cos (π / 2)).pow 2).div_const π)).deriv

private theorem phasePiece_matches {c d a b : ℝ}
    (hDeriv : ∀ t ∈ Icc a b, c * cos t - (cos t)^2 / π = asymmetricForcing t)
    (ha : phasePiece c d a = responsePrimitive asymmetricForcing a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    phasePiece c d t = responsePrimitive asymmetricForcing t := by
  have hc := asymmetricForcing_lipschitz.continuous
  have hFTC := integral_eq_sub_of_hasDerivAt (a := a) (b := t)
    (f := phasePiece c d) (f' := asymmetricForcing)
    (fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      rw [← hDeriv s ⟨hs.1, hs.2.trans ht.2⟩]
      exact phasePiece_hasDerivAt c d s)
    (hc.intervalIntegrable a t)
  have hsplit := integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t)
  change responsePrimitive asymmetricForcing a + (∫ x in a..t, asymmetricForcing x) =
    responsePrimitive asymmetricForcing t at hsplit
  rw [hFTC, ← ha] at hsplit
  linarith

private theorem phasePiece_left_matches {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    phasePiece (5 / 4) 0 t = responsePrimitive asymmetricForcing t := by
  apply phasePiece_matches _ _ ht
  · intro x hx
    have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
      (hx.1.trans' (by linarith only [Real.pi_pos])) hx.2
    unfold asymmetricForcing
    rw [abs_of_nonneg hcos]
    ring
  · simp [phasePiece, responsePrimitive]

private theorem phasePiece_left_center : phasePiece (5 / 4) 0 (π / 2) = 1 := by
  unfold phasePiece
  rw [sin_pi_div_two, cos_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

private theorem phasePiece_right_center : phasePiece (3 / 4) (1 / 2) (π / 2) = 1 := by
  unfold phasePiece
  rw [sin_pi_div_two, cos_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

private theorem phasePiece_right_matches {t : ℝ} (ht : t ∈ Icc (π / 2) π) :
    phasePiece (3 / 4) (1 / 2) t = responsePrimitive asymmetricForcing t := by
  apply phasePiece_matches _ _ ht
  · intro x hx
    have hcos := cos_nonpos_of_pi_div_two_le_of_le hx.1
      (hx.2.trans (by linarith only [Real.pi_pos]))
    unfold asymmetricForcing
    rw [abs_of_nonpos hcos]
    ring
  · rw [phasePiece_right_center, ← phasePiece_left_matches ⟨pi_div_two_pos.le, le_rfl⟩,
      phasePiece_left_center]

private theorem phasePiece_left_away (t : ℝ) (ht : t ∈ Ico 0 (π / 2)) :
    deriv (phasePiece (5 / 4) 0) t ≠ 0 := by
  have hc := cos_pos_of_mem_Ioo ⟨by linarith only [ht.1, Real.pi_pos], ht.2⟩
  have hb := asymmetricForcing_abs_ge t
  rw [abs_of_pos hc] at hb
  have hne : asymmetricForcing t ≠ 0 :=
    abs_pos.mp ((mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hc).trans_le hb)
  rw [phasePiece_deriv]
  convert hne using 1
  unfold asymmetricForcing
  rw [abs_of_pos hc]
  ring

private theorem phasePiece_right_away (t : ℝ) (ht : t ∈ Ioc (π / 2) π) :
    deriv (phasePiece (3 / 4) (1 / 2)) t ≠ 0 := by
  have hc := cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith only [ht.2, Real.pi_pos])
  have hb := asymmetricForcing_abs_ge t
  rw [abs_of_neg hc] at hb
  have hne : asymmetricForcing t ≠ 0 :=
    abs_pos.mp ((mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (neg_pos.mpr hc)).trans_le hb)
  rw [phasePiece_deriv]
  convert hne using 1
  unfold asymmetricForcing
  rw [abs_of_neg hc]
  ring

private theorem primitive_odd (t : ℝ) :
    responsePrimitive asymmetricForcing (-t) = -responsePrimitive asymmetricForcing t := by
  have h := integral_comp_neg (a := (0 : ℝ)) (b := t) asymmetricForcing
  simp only [asymmetricForcing_even, neg_zero, integral_symm (0 : ℝ) (-t)] at h
  unfold responsePrimitive
  linarith

private theorem asymmetric_bessel_fold (k : ℤ) (z : ℝ) :
    forcedBesselJ asymmetricForcing k z =
      (∫ t in (0 : ℝ)..π, cos (z * responsePrimitive asymmetricForcing t - (k : ℝ) * t)) / π := by
  let f := fun t : ℝ ↦ cos (z * responsePrimitive asymmetricForcing t - (k : ℝ) * t)
  have hP : Continuous (responsePrimitive asymmetricForcing) := continuous_iff_continuousAt.mpr
    fun t ↦ (responsePrimitive_deriv asymmetricForcing_lipschitz.continuous t).continuousAt
  have hf : Continuous f := by fun_prop
  have hprim : Function.Periodic (responsePrimitive asymmetricForcing) period :=
    responsePrimitive_periodic asymmetricForcing_lipschitz.continuous
      asymmetricForcing_periodic asymmetricForcing_mean_zero
  have hreflect (t : ℝ) : f (period - t) = f t := by
    have h := hprim (-t)
    rw [show -t + period = period - t by ring, primitive_odd] at h
    unfold f
    rw [h, show z * -responsePrimitive asymmetricForcing t - (k : ℝ) * (period - t) =
      -(z * responsePrimitive asymmetricForcing t - (k : ℝ) * t + (k : ℝ) * period) by ring,
      cos_neg]
    exact cos_add_int_mul_two_pi _ _
  have hfold := integral_comp_sub_left (a := (0 : ℝ)) (b := π) f period
  simp only [hreflect, sub_zero, show period - π = π by unfold period; ring] at hfold
  have hrepl :
      (∫ t in (0 : ℝ)..period, cos ((k : ℝ) * t - z * responsePrimitive asymmetricForcing t)) =
        ∫ t in (0 : ℝ)..period, f t := by
    apply integral_congr
    intro t _
    simp only [f, ← neg_sub (z * responsePrimitive asymmetricForcing t), cos_neg]
  rw [forcedBesselJ, hrepl, ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π period), ← hfold]
  unfold period
  ring

private theorem scaledPhaseIntegral_real {P : ℝ → ℝ} (hP : Continuous P)
    (k : ℤ) (a b z : ℝ) :
    (scaledPhaseIntegral P (stationaryBesselAmplitude (-k)) a b z).re =
      √z * (∫ t in a..b, cos (z * P t - (k : ℝ) * t)) := by
  let F : ℝ → ℂ := fun t ↦ stationaryBesselAmplitude (-k) t *
    Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))
  have hF : Continuous F := by
    unfold F stationaryBesselAmplitude
    fun_prop
  unfold scaledPhaseIntegral
  change ((↑(√z) : ℂ) * (∫ t in a..b, F t)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  change Complex.reCLM (∫ t in a..b, F t) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hF.intervalIntegrable a b)]
  apply integral_congr
  intro t _
  change (F t).re = _
  unfold F stationaryBesselAmplitude
  rw [← Complex.exp_add]
  have hθ :
      Complex.I * (↑((↑(-k) : ℝ) * t) : ℂ) + Complex.I * (↑(z * P t) : ℂ) =
        (↑(z * P t - (k : ℝ) * t) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hθ, Complex.exp_ofReal_mul_I_re]

private theorem phasePiece_real_coefficient (k : ℤ) (z : ℝ) {c d : ℝ} (hc : 0 < c)
    (hcenter : phasePiece c d (π / 2) = 1) :
    (Complex.exp (Complex.I * ((z * phasePiece c d (π / 2) : ℝ) : ℂ)) *
      stationaryHalfCoefficient (phasePiece c d) (stationaryBesselAmplitude (-k)) (π / 2)).re =
        √(π / (2 * c)) * cos (z - (k : ℝ) * (π / 2) - π / 4) := by
  unfold stationaryHalfCoefficient stationaryBesselAmplitude
  rw [hcenter, mul_one, phasePiece_second, abs_neg, abs_of_pos hc,
    Real.sign_of_neg (neg_lt_zero.mpr hc), neg_one_mul]
  have hθ :
      Complex.I * (z : ℂ) + Complex.I * (↑((↑(-k) : ℝ) * (π / 2)) : ℂ) +
        Complex.I * (↑(-(π / 4)) : ℂ) =
      (↑(z - (k : ℝ) * (π / 2) - π / 4) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [show Complex.exp (Complex.I * (z : ℂ)) *
      (Complex.exp (Complex.I * (↑((↑(-k) : ℝ) * (π / 2)) : ℂ)) *
        (↑(√(π / (2 * c))) : ℂ) * Complex.exp (Complex.I * (↑(-(π / 4)) : ℂ))) =
      (↑(√(π / (2 * c))) : ℂ) *
        Complex.exp (Complex.I * (z : ℂ) +
          Complex.I * (↑((↑(-k) : ℝ) * (π / 2)) : ℂ) +
          Complex.I * (↑(-(π / 4)) : ℂ)) by
      rw [Complex.exp_add, Complex.exp_add]; ring, hθ]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private theorem sqrt_pi_ratio (n : ℝ) (hn : 0 < n) :
    √(π / (n / 2)) / π = √(2 / (n * π)) := by
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hn.ne']

/-- The nonsmooth asymmetric forcing gives distinct Fresnel weights on the two sides
of its corner. The normalized error tends to zero for every integer order. -/
theorem asymmetricForcing_stationary_phase (k : ℤ) :
    Tendsto (fun z : ℝ ↦ √z * forcedBesselJ asymmetricForcing k z -
      (√(2 / (5 * π)) + √(2 / (3 * π))) *
        cos (z - (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0) := by
  let A := stationaryBesselAmplitude (-k)
  have hA : ContDiff ℝ 1 A := by
    unfold A stationaryBesselAmplitude
    have h : ContDiff ℝ 1 (fun t : ℝ ↦ (↑(-k) : ℝ) * t) := by fun_prop
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp
  let Pₗ := phasePiece (5 / 4) 0
  let Pᵣ := phasePiece (3 / 4) (1 / 2)
  have hLnon : deriv (deriv Pₗ) (π / 2) ≠ 0 := by
    rw [show deriv (deriv Pₗ) (π / 2) = -(5 / 4 : ℝ) from phasePiece_second _ _]
    norm_num
  have hRnon : deriv (deriv Pᵣ) (π / 2) ≠ 0 := by
    rw [show deriv (deriv Pᵣ) (π / 2) = -(3 / 4 : ℝ) from phasePiece_second _ _]
    norm_num
  have hL := stationary_phase_at_right_endpoint (a := (0 : ℝ)) (b := π / 2)
    (P := Pₗ) (contDiff_phasePiece _ _) hA pi_div_two_pos
    (phasePiece_critical _ _) hLnon phasePiece_left_away
  have hR := stationary_phase_at_left_endpoint (a := π / 2) (b := π)
    (P := Pᵣ) (contDiff_phasePiece _ _) hA (by linarith only [Real.pi_pos])
    (phasePiece_critical _ _) hRnon phasePiece_right_away
  have hsum := hL.add hR
  rw [zero_add] at hsum
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hsum
  rw [Complex.zero_re] at hreal
  have hnorm := hreal.div_const π
  rw [zero_div] at hnorm
  refine hnorm.congr (fun z ↦ ?_)
  simp only [Function.comp_apply, Complex.add_re, Complex.sub_re, A, Pₗ, Pᵣ]
  rw [scaledPhaseIntegral_real (contDiff_phasePiece _ _).continuous,
    scaledPhaseIntegral_real (contDiff_phasePiece _ _).continuous,
    phasePiece_real_coefficient k z (by norm_num) phasePiece_left_center,
    phasePiece_real_coefficient k z (by norm_num) phasePiece_right_center,
    asymmetric_bessel_fold]
  let f : ℝ → ℝ := fun t ↦ cos (z * responsePrimitive asymmetricForcing t - (k : ℝ) * t)
  have hP : Continuous (responsePrimitive asymmetricForcing) := continuous_iff_continuousAt.mpr
    fun t ↦ (responsePrimitive_deriv asymmetricForcing_lipschitz.continuous t).continuousAt
  have hf : Continuous f := by fun_prop
  have hiL : (∫ t in (0 : ℝ)..(π / 2), cos (z * phasePiece (5 / 4) 0 t - (k : ℝ) * t)) =
      ∫ t in (0 : ℝ)..(π / 2), f t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le pi_div_two_pos.le] at ht
    dsimp only
    rw [phasePiece_left_matches ht]
  have hπ : π / 2 ≤ π := by linarith only [Real.pi_pos]
  have hiR : (∫ t in (π / 2)..π, cos (z * phasePiece (3 / 4) (1 / 2) t - (k : ℝ) * t)) =
      ∫ t in (π / 2)..π, f t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hπ] at ht
    dsimp only
    rw [phasePiece_right_matches ht]
  rw [hiL, hiR]
  change _ = √z * ((∫ t in (0 : ℝ)..π, f t) / π) - _
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (π / 2))
    (hf.intervalIntegrable (π / 2) π)]
  rw [show 2 * (5 / 4 : ℝ) = 5 / 2 by norm_num,
    show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num,
    ← sqrt_pi_ratio 5 (by norm_num), ← sqrt_pi_ratio 3 (by norm_num)]
  ring

/-- The asymmetric-forcing asymptotic in the frequency convention of equation (28). -/
theorem asymmetricForcing_stationary_phase_neg_arg (k : ℤ) :
    Tendsto (fun z : ℝ ↦ √z * forcedBesselJ asymmetricForcing k (-z) -
      (√(2 / (5 * π)) + √(2 / (3 * π))) *
        cos (z + (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0) := by
  have harg (z : ℝ) : forcedBesselJ asymmetricForcing (-k) z =
      forcedBesselJ asymmetricForcing k (-z) := by
    unfold forcedBesselJ
    congr 1
    apply integral_congr
    intro t _
    simp only [Int.cast_neg, neg_mul, sub_neg_eq_add]
    rw [show -((k : ℝ) * t) - z * responsePrimitive asymmetricForcing t =
      -((k : ℝ) * t + z * responsePrimitive asymmetricForcing t) by ring, cos_neg]
  simpa only [harg, Int.cast_neg, neg_mul, sub_neg_eq_add] using
    asymmetricForcing_stationary_phase (-k)

end Josephson

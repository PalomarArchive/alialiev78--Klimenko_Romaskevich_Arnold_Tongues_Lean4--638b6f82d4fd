module

public import Josephson.BiasRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Differentiating the return map in the forcing parameters

The linearized scalar equation is solved by an integrating factor. A uniform
quadratic remainder follows from the Taylor bound for the cosine and
Grönwall's inequality on the whole time interval.
-/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Interval Topology NNReal

namespace Josephson

private theorem trajectory_rightDeriv {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsTrajectory a b μ x) {t : ℝ} (ht : t ∈ Ico 0 period) :
    HasDerivWithinAt x (rhs a b μ t (x t)) (Ici t) t :=
  (hx t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

private theorem primitive_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 period)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 period) := by
  rw [← uIcc_of_le period_pos.le]
  exact continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_Icc period_pos.le) left_mem_uIcc

private theorem primitive_rightDeriv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 period))
    {t : ℝ} (ht : t ∈ Ico 0 period) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Ici t) t := by
  have ht' : t ∈ Icc 0 period := ⟨ht.1, ht.2.le⟩
  have hN := Icc_mem_nhdsGE_of_mem ht
  have hi : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1
  have hmeas := hf.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t
  let : Fact (t ∈ Icc 0 period) := ⟨ht'⟩
  exact (integral_hasDerivWithinAt_right (s := Icc 0 period) (t := Icc 0 period) hi
    hmeas (hf t ht')).mono_of_mem_nhdsWithin hN

/-- A quadratic first-order error bound for the real cosine. -/
theorem abs_cos_taylor (x y : ℝ) :
    |cos y - cos x + sin x * (y - x)| ≤ |y - x| ^ 2 := by
  let f := fun t ↦ cos t - cos x + sin x * (t - x)
  have hf (t : ℝ) : HasDerivAt f (sin x - sin t) t := by
    have hd := ((hasDerivAt_cos t).sub_const (cos x)).add
      (((hasDerivAt_id t).sub_const x).const_mul (sin x))
    convert hd using 1
    · rfl
    · ring
  have hd := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t ↦ sin x - sin t) (C := |y - x|)
    (fun t _ ↦ (hf t).hasDerivWithinAt) (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      have hd : |t - x| ≤ |y - x| := abs_sub_left_of_mem_uIcc ht
      exact (abs_sin_sub_sin_le _ _).trans (by rwa [abs_sub_comm x t])) left_mem_uIcc right_mem_uIcc
  simpa [f, Real.norm_eq_abs, pow_two] using hd

private theorem forcing_difference_le (a a' b b' t : ℝ) :
    |a' - a + (b' - b) * cos t| ≤ |a' - a| + |b' - b| := by
  refine (abs_add_le ..).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

private theorem trajectory_distance_bound {a a' b b' μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ → ℝ} (hx : IsTrajectory a b μ x) (hy : IsTrajectory a' b' μ y)
    (h₀ : x 0 = y 0) {t : ℝ} (ht : t ∈ Icc 0 period) :
    |y t - x t| ≤ (exp ((1 / μ) * period) - 1) * (|a' - a| + |b' - b|) := by
  let q : ℝ := 1 / μ
  let D := |a' - a| + |b' - b|
  have hq : 0 < q := by positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t ↦ y t - x t)
    (f' := fun t ↦ rhs a' b' μ t (y t) - rhs a b μ t (x t))
    (δ := 0) (K := q) (ε := q * D)
    (hy.continuousOn.sub hx.continuousOn)
    (fun t ht ↦ (trajectory_rightDeriv hy ht).sub (trajectory_rightDeriv hx ht))
    (by simp [h₀]) (by
      intro t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have he : rhs a' b' μ t (y t) - rhs a b μ t (x t) =
          q * (a' - a + (b' - b) * cos t) + q * (cos (y t) - cos (x t)) := by
        unfold q rhs
        ring
      rw [he]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hq]
      have hp := add_le_add
        (mul_le_mul_of_nonneg_left (forcing_difference_le a a' b b' t) hq.le)
        (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le (y t) (x t)) hq.le)
      simpa only [D, add_comm (q * (|a' - a| + |b' - b|))] using hp)
    t ht
  have he : q * D / q = D := mul_div_cancel_left₀ _ hq.ne'
  rw [Real.norm_eq_abs, sub_zero, gronwallBound_of_K_ne_0 hq.ne', he] at h
  simp only [zero_mul, zero_add] at h
  exact h.trans (by
    rw [mul_comm D]
    apply mul_le_mul_of_nonneg_right _ hD
    exact sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hq.le)) 1)

noncomputable def sensitivityExponent (x : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 / μ) * sin (x s)

noncomputable def sensitivity (x v : ℝ → ℝ) (μ t : ℝ) : ℝ :=
  exp (-(sensitivityExponent x μ t)) *
    (∫ s in (0 : ℝ)..t, exp (sensitivityExponent x μ s) * (1 / μ) * v s)

private theorem sensitivityExponent_continuousOn {x : ℝ → ℝ} (μ : ℝ)
    (hx : ContinuousOn x (Icc 0 period)) : ContinuousOn (sensitivityExponent x μ) (Icc 0 period) :=
  primitive_continuousOn (continuousOn_const.mul (continuous_sin.comp_continuousOn hx))

private theorem sensitivity_continuousOn {x v : ℝ → ℝ} (μ : ℝ)
    (hx : ContinuousOn x (Icc 0 period)) (hv : ContinuousOn v (Icc 0 period)) :
    ContinuousOn (sensitivity x v μ) (Icc 0 period) := by
  have he := sensitivityExponent_continuousOn μ hx
  exact (continuous_exp.comp_continuousOn he.neg).mul
    (primitive_continuousOn (((continuous_exp.comp_continuousOn he).mul continuousOn_const).mul hv))

private theorem sensitivity_rightDeriv {x v : ℝ → ℝ} (μ : ℝ)
    (hx : ContinuousOn x (Icc 0 period)) (hv : ContinuousOn v (Icc 0 period))
    {t : ℝ} (ht : t ∈ Ico 0 period) :
    HasDerivWithinAt (sensitivity x v μ)
      ((1 / μ) * v t - (1 / μ) * sin (x t) * sensitivity x v μ t) (Ici t) t := by
  have he := sensitivityExponent_continuousOn μ hx
  have hd₁ : HasDerivWithinAt (sensitivityExponent x μ) ((1 / μ) * sin (x t)) (Ici t) t :=
    primitive_rightDeriv ((continuousOn_const (c := (1 : ℝ) / μ)).mul
      (continuous_sin.comp_continuousOn hx)) ht
  have hd₂ : HasDerivWithinAt
      (fun u ↦ ∫ s in (0 : ℝ)..u, exp (sensitivityExponent x μ s) * (1 / μ) * v s)
      (exp (sensitivityExponent x μ t) * (1 / μ) * v t) (Ici t) t :=
    primitive_rightDeriv (((continuous_exp.comp_continuousOn he).mul
      (continuousOn_const (c := (1 : ℝ) / μ))).mul hv) ht
  have hcancel : exp (-(sensitivityExponent x μ t)) *
      (exp (sensitivityExponent x μ t) * (1 / μ) * v t) = (1 / μ) * v t := by
    calc
      _ = (exp (-(sensitivityExponent x μ t)) * exp (sensitivityExponent x μ t)) *
          (1 / μ) * v t := by ring
      _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, one_mul]
  convert (hd₁.neg.exp.mul hd₂) using 1
  · rfl
  · simp only [Pi.neg_apply]
    rw [hcancel]
    unfold sensitivity
    ring

private theorem sensitivity_nonlinear_error {a a' b b' μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ → ℝ} (hx : IsTrajectory a b μ x) (hy : IsTrajectory a' b' μ y)
    (h₀ : x 0 = y 0) :
    |y period - x period -
        sensitivity x (fun t ↦ a' - a + (b' - b) * cos t) μ period| ≤
      (exp ((1 / μ) * period) - 1) ^ 3 * (|a' - a| + |b' - b|) ^ 2 := by
  let q : ℝ := 1 / μ
  let D := |a' - a| + |b' - b|
  let C := exp (q * period) - 1
  let v : ℝ → ℝ := fun t ↦ a' - a + (b' - b) * cos t
  let u := sensitivity x v μ
  let R : ℝ → ℝ := fun t ↦ cos (y t) - cos (x t) + sin (x t) * (y t - x t)
  let d : ℝ → ℝ := fun t ↦ y t - x t - u t
  have hq : 0 < q := by positivity
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_exp (mul_nonneg hq.le period_pos.le))
  have hD : 0 ≤ D := by unfold D; positivity
  have hvc : ContinuousOn v (Icc 0 period) :=
    (continuous_const.add (continuous_const.mul continuous_cos)).continuousOn
  have huc := sensitivity_continuousOn μ hx.continuousOn hvc
  have hd t (ht : t ∈ Ico 0 period) :
      HasDerivWithinAt d (-(q * sin (x t)) * d t + q * R t) (Ici t) t := by
    have h := ((trajectory_rightDeriv hy ht).sub (trajectory_rightDeriv hx ht)).sub
      (sensitivity_rightDeriv μ hx.continuousOn hvc ht)
    convert h using 1
    unfold d R v q rhs u
    ring
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := 0) (K := q) (ε := q * ((C * D) ^ 2))
    ((hy.continuousOn.sub hx.continuousOn).sub huc) hd (by simp [sensitivity, h₀])
    (by
      intro t ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |-(q * sin (x t)) * d t| ≤ q * |d t| := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hq]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq.le (abs_sin_le_one _))
          (abs_nonneg _)
      have h2 : |R t| ≤ (C * D) ^ 2 := (abs_cos_taylor (x t) (y t)).trans
        (pow_le_pow_left₀ (abs_nonneg _) (trajectory_distance_bound hμ hx hy h₀
          ⟨ht.1, ht.2.le⟩) 2)
      refine (abs_add_le ..).trans (add_le_add h1 ?_)
      rw [abs_mul, abs_of_pos hq]
      exact mul_le_mul_of_nonneg_left h2 hq.le)
    period ⟨period_pos.le, le_rfl⟩
  have he : q * (C * D) ^ 2 / q = (C * D) ^ 2 := mul_div_cancel_left₀ _ hq.ne'
  rw [Real.norm_eq_abs, sub_zero, gronwallBound_of_K_ne_0 hq.ne', he] at h
  simp only [zero_mul, zero_add] at h
  exact h.trans_eq (show (C * D) ^ 2 * C = C ^ 3 * D ^ 2 by ring)

private theorem sensitivity_linear {x : ℝ → ℝ} (μ da db : ℝ)
    (hx : ContinuousOn x (Icc 0 period)) :
    sensitivity x (fun t ↦ da + db * cos t) μ period =
      da * sensitivity x (fun _ ↦ 1) μ period + db * sensitivity x cos μ period := by
  let A : ℝ → ℝ := fun t ↦ exp (sensitivityExponent x μ t) * (1 / μ)
  have hA : ContinuousOn A (Icc 0 period) :=
    (continuous_exp.comp_continuousOn (sensitivityExponent_continuousOn μ hx)).mul
      continuousOn_const
  have h₁ : IntervalIntegrable (fun t ↦ da * A t) MeasureTheory.volume 0 period :=
    (continuousOn_const.mul hA).intervalIntegrable_of_Icc period_pos.le
  have h₂ : IntervalIntegrable (fun t ↦ db * (A t * cos t)) MeasureTheory.volume 0 period :=
    (continuousOn_const.mul (hA.mul continuous_cos.continuousOn)).intervalIntegrable_of_Icc period_pos.le
  have he : ∫ t in (0 : ℝ)..period, A t * (da + db * cos t) =
      ∫ t in (0 : ℝ)..period, da * A t + db * (A t * cos t) := by
    apply integral_congr
    intro t _
    change A t * (da + db * cos t) = _
    ring
  unfold sensitivity
  simp only [mul_one]
  change exp (-(sensitivityExponent x μ period)) *
      (∫ t in (0 : ℝ)..period, A t * (da + db * cos t)) = _
  rw [he, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  change _ = da * (exp (-(sensitivityExponent x μ period)) * (∫ t in (0 : ℝ)..period, A t)) +
    db * (exp (-(sensitivityExponent x μ period)) * (∫ t in (0 : ℝ)..period, A t * cos t))
  ring

/-- The first variation of the lifted endpoint with respect to constant bias and forcing
amplitude, represented by its two coefficients. -/
noncomputable def poincareForcingDerivative (a b μ x₀ : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  let x := Classical.choose (exists_trajectory a b μ x₀)
  sensitivity x (fun _ ↦ 1) μ period • ContinuousLinearMap.fst ℝ ℝ ℝ +
    sensitivity x cos μ period • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem poincare_forcing_error {μ : ℝ} (hμ : 0 < μ) (a b x₀ : ℝ)
    (p : ℝ × ℝ) :
    ‖poincare p.1 p.2 μ x₀ - poincare a b μ x₀ -
        poincareForcingDerivative a b μ x₀ (p - (a,b))‖ ≤
      4 * (exp ((1 / μ) * period) - 1) ^ 3 * ‖p - (a,b)‖ ^ 2 := by
  let x := Classical.choose (exists_trajectory a b μ x₀)
  obtain ⟨hx, hx₀⟩ := Classical.choose_spec (exists_trajectory a b μ x₀)
  let C := exp ((1 / μ) * period) - 1
  have hC : 0 ≤ C := sub_nonneg.mpr (one_le_exp (by positivity [period_pos]))
  obtain ⟨y, hy, hy₀⟩ := exists_trajectory p.1 p.2 μ x₀
  have hb := sensitivity_nonlinear_error hμ hx hy (hx₀.trans hy₀.symm)
  rw [← poincare_eq hy hy₀, ← poincare_eq hx hx₀,
    sensitivity_linear μ _ _ hx.continuousOn] at hb
  have hN : |p.1 - a| + |p.2 - b| ≤ 2 * ‖p - (a,b)‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)
  have hC' : 0 ≤ C ^ 3 := by positivity
  rw [Real.norm_eq_abs]
  change |poincare p.1 p.2 μ x₀ - poincare a b μ x₀ -
    (sensitivity x (fun _ ↦ 1) μ period * (p.1 - a) +
     sensitivity x cos μ period * (p.2 - b))| ≤ _
  have hh : sensitivity x (fun _ ↦ 1) μ period * (p.1 - a) +
      sensitivity x cos μ period * (p.2 - b) =
      (p.1 - a) * sensitivity x (fun _ ↦ 1) μ period +
        (p.2 - b) * sensitivity x cos μ period := by ring
  rw [hh]
  calc
    _ ≤ C ^ 3 * (|p.1 - a| + |p.2 - b|) ^ 2 := hb
    _ ≤ C ^ 3 * (2 * ‖p - (a,b)‖) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hN 2) hC'
    _ = _ := by ring

/-- The lifted return map is Fréchet differentiable in the two forcing parameters. -/
theorem poincare_hasFDerivAt_forcing {μ : ℝ} (hμ : 0 < μ) (a b x₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ poincare p.1 p.2 μ x₀)
      (poincareForcingDerivative a b μ x₀) (a, b) := by
  let C := exp ((1 / μ) * period) - 1
  apply hasFDerivAt_iff_tendsto.mpr
  refine squeeze_zero (g := fun p ↦ (4 * C ^ 3) * ‖p - (a,b)‖) (fun p ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ ?_
  · intro p
    change ‖p - (a, b)‖⁻¹ * ‖poincare p.1 p.2 μ x₀ - poincare a b μ x₀ -
      poincareForcingDerivative a b μ x₀ (p - (a, b))‖ ≤
        (4 * C ^ 3) * ‖p - (a,b)‖
    have h := mul_le_mul_of_nonneg_left (poincare_forcing_error hμ a b x₀ p) (inv_nonneg.mpr (norm_nonneg (p - (a,b))))
    refine h.trans_eq ?_
    by_cases hn : ‖p - (a,b)‖ = 0
    · simp [hn]
    · change ‖p - (a, b)‖⁻¹ * (4 * C ^ 3 * ‖p - (a, b)‖ ^ 2) =
          4 * C ^ 3 * ‖p - (a, b)‖
      field_simp
  · have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (4 * C ^ 3) * ‖p - (a,b)‖) (a,b) :=
      continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto

/-- The bias coefficient of the forcing derivative is positive. -/
theorem poincareForcingDerivative_bias_pos {μ : ℝ} (hμ : 0 < μ) (a b x₀ : ℝ) :
    0 < poincareForcingDerivative a b μ x₀ (1, 0) := by
  let x := Classical.choose (exists_trajectory a b μ x₀)
  have hx := (Classical.choose_spec (exists_trajectory a b μ x₀)).1
  have hc := sensitivityExponent_continuousOn μ hx.continuousOn
  have hi : 0 < ∫ t in (0 : ℝ)..period, exp (sensitivityExponent x μ t) * (1 / μ) :=
    integral_pos period_pos ((continuous_exp.comp_continuousOn hc).mul continuousOn_const)
      (fun t _ ↦ by positivity) ⟨0, ⟨le_rfl, period_pos.le⟩, by positivity⟩
  change 0 < sensitivity x (fun _ ↦ 1) μ period * 1 + sensitivity x cos μ period * 0
  simpa only [mul_one, mul_zero, add_zero, sensitivity] using
    mul_pos (exp_pos (-(sensitivityExponent x μ period))) hi

private noncomputable def clippedPath (μ x₀ : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  Classical.choose (exists_trajectory p.1 p.2 μ x₀) (min period (max 0 t))

private theorem clippedPath_eq {μ x₀ : ℝ} (p : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc 0 period) :
    clippedPath μ x₀ p t = Classical.choose (exists_trajectory p.1 p.2 μ x₀) t := by
  simp [clippedPath, max_eq_right ht.1, min_eq_right ht.2]

private theorem clippedPath_continuous {μ : ℝ} (hμ : 0 < μ) (x₀ : ℝ) :
    Continuous (Function.uncurry (clippedPath μ x₀)) := by
  let K := exp ((1 / μ) * period) - 1
  let c : ℝ → ℝ := fun t ↦ min period (max 0 t)
  have hc : ∀ t, c t ∈ Icc 0 period := fun t ↦
    ⟨le_min period_pos.le (le_max_left _ _), min_le_left _ _⟩
  have hco : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  rw [continuous_iff_continuousAt]
  intro z
  have hz := Classical.choose_spec (exists_trajectory z.1.1 z.1.2 μ x₀)
  have htime : Continuous (clippedPath μ x₀ z.1) :=
    hz.1.continuousOn.comp_continuous hco hc
  let B : ((ℝ × ℝ) × ℝ) → ℝ := fun w ↦
    K * (|w.1.1 - z.1.1| + |w.1.2 - z.1.2|) +
      dist (clippedPath μ x₀ z.1 w.2) (clippedPath μ x₀ z.1 z.2)
  have hB : Continuous B := by
    unfold B
    fun_prop
  have hB₀ : B z = 0 := by simp [B]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) ?_ (hB₀ ▸ hB.tendsto z)
  intro w
  have hw := Classical.choose_spec (exists_trajectory w.1.1 w.1.2 μ x₀)
  have hb := trajectory_distance_bound hμ hz.1 hw.1 (hz.2.trans hw.2.symm) (hc w.2)
  calc
    _ ≤ dist (clippedPath μ x₀ w.1 w.2) (clippedPath μ x₀ z.1 w.2) +
        dist (clippedPath μ x₀ z.1 w.2) (clippedPath μ x₀ z.1 z.2) :=
      dist_triangle _ _ _
    _ ≤ B w := add_le_add_left (by simpa only [Real.dist_eq, clippedPath, K] using hb) _

private theorem sensitivity_congr {μ : ℝ} {x y v : ℝ → ℝ}
    (he : EqOn x y (Icc 0 period)) : sensitivity x v μ period = sensitivity y v μ period := by
  have hE (t : ℝ) (ht : t ∈ Icc 0 period) :
      sensitivityExponent x μ t = sensitivityExponent y μ t := by
    unfold sensitivityExponent
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact congrArg (fun u ↦ (1 / μ) * sin u) (he ⟨hs.1, hs.2.trans ht.2⟩)
  unfold sensitivity
  rw [hE period ⟨period_pos.le, le_rfl⟩]
  congr 1
  apply integral_congr
  intro t ht
  rw [uIcc_of_le period_pos.le] at ht
  change exp (sensitivityExponent x μ t) * (1 / μ) * v t =
    exp (sensitivityExponent y μ t) * (1 / μ) * v t
  rw [hE t ht]

private theorem sensitivity_continuous_forcing {μ : ℝ} (hμ : 0 < μ) (x₀ : ℝ) {v : ℝ → ℝ}
    (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ ↦ sensitivity
      (Classical.choose (exists_trajectory p.1 p.2 μ x₀)) v μ period) := by
  let x := clippedPath μ x₀
  have hX := clippedPath_continuous hμ x₀
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p t ↦ (1 / μ) * sin (x p t)
  have hf : Continuous f.uncurry := continuous_const.mul (continuous_sin.comp hX)
  have hE : Continuous (fun w : (ℝ × ℝ) × ℝ ↦ sensitivityExponent (x w.1) μ w.2) :=
    continuous_parametric_primitive_of_continuous (μ := MeasureTheory.volume) (a₀ := 0) hf
  let g : (ℝ × ℝ) → ℝ → ℝ := fun p t ↦ exp (sensitivityExponent (x p) μ t) * (1 / μ) * v t
  have hg : Continuous g.uncurry :=
    ((continuous_exp.comp hE).mul continuous_const).mul (hv.comp continuous_snd)
  have hh : Continuous (fun p : ℝ × ℝ ↦ sensitivity (x p) v μ period) :=
    (continuous_exp.comp (hE.comp (continuous_id.prodMk continuous_const)).neg).mul
      (continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume) hg 0 period)
  convert hh using 1
  funext p
  exact sensitivity_congr (fun t ht ↦ (clippedPath_eq p ht).symm)

/-- The two forcing derivatives vary continuously with both forcing parameters. -/
theorem continuous_poincareForcingDerivative {μ : ℝ} (hμ : 0 < μ) (x₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ poincareForcingDerivative p.1 p.2 μ x₀) := by
  unfold poincareForcingDerivative
  exact ((sensitivity_continuous_forcing hμ x₀ (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))).smul
    continuous_const).add ((sensitivity_continuous_forcing hμ x₀ continuous_cos).smul continuous_const)

/-- At fixed positive μ and initial phase, the lifted return map is C¹ in (a,b). -/
theorem contDiff_one_poincare_forcing {μ : ℝ} (hμ : 0 < μ) (x₀ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ poincare p.1 p.2 μ x₀) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨_, continuous_poincareForcingDerivative hμ x₀,
    fun p ↦ poincare_hasFDerivAt_forcing hμ p.1 p.2 x₀⟩

private theorem forcingDerivative_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
    L (x,y) = x * L (1,0) + y * L (0,1) := by
  have he : (x,y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    _ = L (x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ))) := congrArg L he
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- The slope of the bias curve obtained by differentiating the prescribed-return equation. -/
noncomputable def phaseBiasSlope (b μ : ℝ) (k : ℤ) (x₀ : ℝ) : ℝ :=
  let L := poincareForcingDerivative (phaseBias b μ k x₀) b μ x₀
  (-L (0,1)) / L (1,0)

/-- Differentiation of the return equation with respect to forcing amplitude. -/
theorem hasDerivAt_phaseBias {μ : ℝ} (hμ : 0 < μ) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    HasDerivAt (fun b' ↦ phaseBias b' μ k x₀) (phaseBiasSlope b μ k x₀) b := by
  let A := phaseBias b μ k x₀
  let L := poincareForcingDerivative A b μ x₀
  let m := phaseBiasSlope b μ k x₀
  let C := 4 * (exp ((1 / μ) * period) - 1) ^ 3
  have hC : 0 ≤ C := by
    have h := sub_nonneg.mpr (one_le_exp (mul_nonneg (one_div_pos.mpr hμ).le period_pos.le))
    unfold C
    positivity
  have hη : 0 < L (1,0) := poincareForcingDerivative_bias_pos hμ A b x₀
  have hh (b' : ℝ) : |phaseBias b' μ k x₀ - A - (b' - b) * m| ≤
      (C / L (1,0)) * |b' - b| ^ 2 := by
    let A' := phaseBias b' μ k x₀
    have h₁ : poincare A' b' μ x₀ = x₀ + period * (k : ℝ) := phaseBias_returns hμ b' k x₀
    have h₀ : poincare A b μ x₀ = x₀ + period * (k : ℝ) := phaseBias_returns hμ b k x₀
    have hn : ‖(A', b') - (A,b)‖ = |b' - b| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_eq_right (phaseBias_abs_sub_le hμ k x₀ b' b)
    have he : L ((A',b') - (A,b)) = L (1,0) * (A' - A - (b' - b) * m) := by
      change L (A' - A, b' - b) = _
      rw [forcingDerivative_apply]
      change _ = L (1,0) * (A' - A - (b' - b) * (-(L (0,1)) / L (1,0)))
      field_simp [hη.ne']
      ring
    have hr := poincare_forcing_error hμ A b x₀ (A', b')
    change ‖poincare A' b' μ x₀ - poincare A b μ x₀ - L ((A',b') - (A,b))‖ ≤
      C * ‖(A', b') - (A,b)‖ ^ 2 at hr
    rw [h₁, h₀, sub_self, zero_sub, norm_neg, Real.norm_eq_abs, he, abs_mul, abs_of_pos hη,
      hn] at hr
    calc
      _ ≤ (C * |b' - b| ^ 2) / L (1,0) := (le_div_iff₀ hη).mpr (by rwa [mul_comm])
      _ = _ := by ring
  apply hasDerivAt_iff_tendsto.mpr
  refine squeeze_zero (g := fun b' ↦ (C / L (1,0)) * |b' - b|)
    (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ ?_
  · intro b'
    simp only [Real.norm_eq_abs, smul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hh b') (inv_nonneg.mpr (abs_nonneg (b' - b)))
    refine hb.trans_eq ?_
    by_cases hd : |b' - b| = 0
    · simp [hd]
    · field_simp [hη.ne']
  · have hc : ContinuousAt (fun b' : ℝ ↦ (C / L (1,0)) * |b' - b|) b :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).abs)
    simpa only [sub_self, abs_zero, mul_zero] using hc.tendsto

/-- Every prescribed-return bias graph is C¹ in the forcing amplitude at positive μ. -/
theorem contDiff_one_phaseBias {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (x₀ : ℝ) :
    ContDiff ℝ 1 (fun b ↦ phaseBias b μ k x₀) := by
  let L : ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun b ↦ poincareForcingDerivative (phaseBias b μ k x₀) b μ x₀
  have hg : Continuous (fun b : ℝ ↦ (phaseBias b μ k x₀, b)) :=
    (continuous_phaseBias hμ k x₀).prodMk continuous_id
  have hL : Continuous L := by
    have hcomp := (continuous_poincareForcingDerivative hμ x₀).comp hg
    change Continuous (fun b : ℝ ↦ poincareForcingDerivative (phaseBias b μ k x₀) b μ x₀) at hcomp
    exact hcomp
  have h0 : Continuous (fun b ↦ L b (0,1)) := hL.clm_apply continuous_const
  have h1 : Continuous (fun b ↦ L b (1,0)) := hL.clm_apply continuous_const
  have hs : Continuous (fun b ↦ phaseBiasSlope b μ k x₀) :=
    h0.neg.div h1 (fun b ↦ (poincareForcingDerivative_bias_pos hμ (phaseBias b μ k x₀) b x₀).ne')
  refine contDiff_one_iff_deriv.mpr ⟨fun b ↦ (hasDerivAt_phaseBias hμ b k x₀).differentiableAt, ?_⟩
  convert hs using 1
  funext b
  exact (hasDerivAt_phaseBias hμ b k x₀).deriv

end Josephson

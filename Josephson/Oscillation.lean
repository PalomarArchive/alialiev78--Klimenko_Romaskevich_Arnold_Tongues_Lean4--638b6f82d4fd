module

public import Josephson.KernelEstimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Weighted oscillation

Multiplying a primitive by `D / (D² + z)`, where `D = p + z cos t`,
avoids division by a vanishing phase derivative. The two positive kernels
from `KernelEstimates` control the resulting error.
-/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Interval

namespace Josephson

noncomputable def phaseSlope (p z t : ℝ) : ℝ := p + z * cos t

noncomputable def regularizer (p z t : ℝ) : ℝ :=
  phaseSlope p z t / ((phaseSlope p z t) ^ 2 + z)

noncomputable def regularizerDeriv (p z t : ℝ) : ℝ :=
  (z - (phaseSlope p z t) ^ 2) * (-z * sin t) / ((phaseSlope p z t) ^ 2 + z) ^ 2

noncomputable def regularizerResidual (p z t : ℝ) : ℝ :=
  z / ((phaseSlope p z t) ^ 2 + z)

theorem regularizer_hasDerivAt {p z : ℝ} (hz : 0 < z) (t : ℝ) :
    HasDerivAt (regularizer p z) (regularizerDeriv p z t) t := by
  have hd : HasDerivAt (phaseSlope p z) (-z * sin t) t := by
    unfold phaseSlope
    convert ((hasDerivAt_cos t).const_mul z).const_add p using 1
    ring
  have he : (phaseSlope p z t) ^ 2 + z ≠ 0 := by positivity
  have h := hd.div ((hd.pow 2).add_const z) he
  change HasDerivAt (fun x ↦ phaseSlope p z x / ((phaseSlope p z x) ^ 2 + z)) _ _
  convert h using 1
  dsimp [regularizerDeriv]
  ring

theorem regularizer_bounds {p z : ℝ} (hz : 0 < z) (hp : |p| ≤ √z) (t : ℝ) :
    |regularizer p z t| ≤ 1 / √z ∧
    |regularizer p z t| ≤ 3 * logKernel z t ∧
    |regularizerDeriv p z t| ≤ 3 * peakKernel z t ∧
    regularizerResidual p z t ≤ 3 * peakKernel z t := by
  let d := phaseSlope p z t
  let s := √z
  let A := d ^ 2 + z
  have hs : 0 < s := sqrt_pos.2 hz
  have hsq : s ^ 2 = z := sq_sqrt hz.le
  have hA : 0 < A := by positivity
  have hsc : |z * cos t| ≤ |d| + s := by
    have h : z * cos t = d - p := by unfold d phaseSlope; ring
    rw [h]
    have hh : |d - p| ≤ |d| + |p| := by simpa [sub_eq_add_neg] using abs_add_le d (-p)
    exact hh.trans (add_le_add_right hp _)
  have hd : |d| * s ≤ A := by
    nlinarith only [sq_nonneg (|d| - s), sq_abs d, hsq, sq_nonneg d, hz]
  have hR : |regularizer p z t| = |d| / A := by
    rw [regularizer, abs_div, abs_of_pos hA]
  have hB : z * (1 + z * (cos t) ^ 2) ≤ 3 * A := by
    have hd' : (z * cos t) ^ 2 ≤ (|d| + s) ^ 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hsc 2
      rwa [sq_abs] at hh
    nlinarith only [hd', sq_nonneg (|d| - s), sq_abs d, hsq]
  have hE : regularizerResidual p z t ≤ 3 * peakKernel z t := by
    change z / A ≤ 3 * (1 / (1 + z * cos t ^ 2))
    rw [mul_one_div, div_le_div_iff₀ hA (by positivity)]
    exact hB
  refine ⟨?_, ?_, ?_, hE⟩
  · rw [hR, div_le_div_iff₀ hA hs]
    simpa only [one_mul] using hd
  · rw [hR]
    unfold logKernel
    rw [mul_one_div, div_le_div_iff₀ hA (by positivity)]
    have hzc : |z * cos t| = z * |cos t| := by rw [abs_mul, abs_of_pos hz]
    rw [← hzc]
    change |d| * (s + |z * cos t|) ≤ 3 * A
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hsc s) (abs_nonneg d)
    nlinarith only [hm, hd, sq_abs d, hsq, sq_nonneg d, hz]
  · refine le_trans ?_ hE
    rw [regularizerDeriv, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hz,
      abs_of_pos (show 0 < A ^ 2 by positivity)]
    change |z - d ^ 2| * (z * |sin t|) / A ^ 2 ≤ z / A
    have hb : |z - d ^ 2| ≤ A := abs_le.mpr ⟨by dsimp [A]; linarith [hz],
      by dsimp [A]; linarith [sq_nonneg d]⟩
    have hsin : z * |sin t| ≤ z := mul_le_of_le_one_right hz.le (abs_sin_le_one _)
    rw [div_le_div_iff₀ (by positivity : 0 < A ^ 2) hA]
    calc
      _ ≤ (A * z) * A := mul_le_mul_of_nonneg_right
        (mul_le_mul hb hsin (by positivity) hA.le) hA.le
      _ = _ := by ring

theorem continuous_regularizerDeriv {p z : ℝ} (hz : 0 < z) :
    Continuous (regularizerDeriv p z) := by
  have hc : Continuous (phaseSlope p z) :=
    continuous_const.add (continuous_const.mul continuous_cos)
  exact ((continuous_const.sub (hc.pow 2)).mul
    (continuous_const.mul continuous_sin)).div (((hc.pow 2).add continuous_const).pow 2)
      (fun t ↦ by positivity)

private theorem continuous_regularizerResidual {p z : ℝ} (hz : 0 < z) :
    Continuous (regularizerResidual p z) := by
  have hc : Continuous (phaseSlope p z) :=
    continuous_const.add (continuous_const.mul continuous_cos)
  exact continuous_const.div ((hc.pow 2).add continuous_const) (fun t ↦ by positivity)

theorem abs_integral_le_of_pointwise {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 T)
    (h : ∀ t ∈ Icc 0 T, |f t| ≤ g t) :
    |∫ t in (0 : ℝ)..T, f t| ≤ ∫ t in (0 : ℝ)..T, g t := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hT
    (Eventually.of_forall fun t ht ↦ by rw [Real.norm_eq_abs]; exact h t ⟨ht.1.le, ht.2⟩) hg

/-- A uniform oscillatory estimate with the term from differentiating the
weight kept as a signed integral. Here `F' = (p + z cos t + u) f`. -/
theorem weighted_oscillation {p z T M U : ℝ}
    (hz : 4 ≤ z) (hp : |p| ≤ √z) (hT : T ∈ Icc 0 period)
    (hM : 0 ≤ M) (hU : 0 ≤ U)
    {F f g g' u : ℝ → ℝ}
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((phaseSlope p z t + u t) * f t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t)
    (hf : ContinuousOn f (Icc 0 T)) (hg' : ContinuousOn g' (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T))
    (hFb : ∀ t ∈ Icc 0 T, |F t| ≤ 1) (hfb : ∀ t ∈ Icc 0 T, |f t| ≤ 1)
    (hgb : ∀ t ∈ Icc 0 T, |g t| ≤ M)
    (hub : ∀ t ∈ Icc 0 T, |u t| ≤ U) :
    |(∫ t in (0 : ℝ)..T, g t * f t) +
      (∫ t in (0 : ℝ)..T, regularizer p z t * g' t * F t)| ≤
        100 * M / √z + (24 / z) * log z * (M * U) := by
  have hz₀ : 0 < z := by linarith
  have hs : 0 < √z := sqrt_pos.2 hz₀
  let w := regularizer p z
  let w' := regularizerDeriv p z
  let e := regularizerResidual p z
  have hw : Continuous w :=
    continuous_iff_continuousAt.mpr fun t ↦ (regularizer_hasDerivAt hz₀ t).continuousAt
  have hFc : ContinuousOn F (Icc 0 T) := fun t ht ↦ (hF t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := fun t ht ↦ (hg t ht).continuousWithinAt
  let err : ℝ → ℝ := fun t ↦ w' t * g t * F t -
    e t * g t * f t + w t * g t * u t * f t
  have herr : ContinuousOn err (Icc 0 T) :=
    (((continuous_regularizerDeriv hz₀).continuousOn.mul hgc).mul hFc).sub
      (((continuous_regularizerResidual hz₀).continuousOn.mul hgc).mul hf) |>.add
        (((hw.continuousOn.mul hgc).mul hu).mul hf)
  have hdint : IntervalIntegrable (fun t ↦ w t * g' t * F t)
      MeasureTheory.volume 0 T :=
    ((hw.continuousOn.mul hg').mul hFc).intervalIntegrable_of_Icc hT.1
  have hfi : IntervalIntegrable (fun t ↦ g t * f t) MeasureTheory.volume 0 T :=
    (hgc.mul hf).intervalIntegrable_of_Icc hT.1
  have hsum := integral_eq_sub_of_hasDerivAt_of_le hT.1
    (f := fun t ↦ w t * g t * F t)
    (f' := fun t ↦ (g t * f t + w t * g' t * F t) + err t)
    ((hw.continuousOn.mul hgc).mul hFc) (fun t ht ↦ ?_)
    ((hfi.add hdint).add (herr.intervalIntegrable_of_Icc hT.1))
  swap
  · have ht' := Ioo_subset_Icc_self ht
    have hn := Icc_mem_nhds ht.1 ht.2
    have hd := ((regularizer_hasDerivAt (p := p) hz₀ t).mul
      ((hg t ht').hasDerivAt hn)).mul ((hF t ht').hasDerivAt hn)
    have heq : w t * phaseSlope p z t = 1 - e t := by
      dsimp [w, e, regularizer, regularizerResidual]
      field_simp
      ring
    convert hd using 1
    dsimp [err]
    linear_combination -(g t * f t) * heq
  rw [integral_add (hfi.add hdint) (herr.intervalIntegrable_of_Icc hT.1),
    integral_add hfi hdint] at hsum
  have hend (t : ℝ) (ht : t ∈ Icc 0 T) : |w t * g t * F t| ≤ M / √z := by
    rw [abs_mul, abs_mul]
    obtain ⟨hw₀, _, _, _⟩ := regularizer_bounds hz₀ hp t
    change |regularizer p z t| * |g t| * |F t| ≤ _
    calc
      _ ≤ (1 / √z * M) * 1 := by gcongr <;> first | exact hgb t ht | exact hFb t ht
      _ = _ := by ring
  let K : ℝ → ℝ := fun t ↦ (6 * M) * peakKernel z t +
    (3 * (M * U)) * logKernel z t
  have hK : Continuous K :=
    (continuous_const.mul (continuous_peakKernel hz₀.le)).add
      (continuous_const.mul (continuous_logKernel hz₀))
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) : |err t| ≤ K t := by
    obtain ⟨_, hw₁, hw₂, he⟩ := regularizer_bounds hz₀ hp t
    have hen : 0 ≤ e t := by unfold e regularizerResidual; positivity
    have hp₀ : 0 ≤ peakKernel z t := peakKernel_nonneg hz₀.le t
    have hl₀ : 0 ≤ logKernel z t := logKernel_nonneg hz₀.le t
    have h₁ : |w' t * g t * F t| ≤ (3 * peakKernel z t * M) * 1 := by
      rw [abs_mul, abs_mul]
      change |regularizerDeriv p z t| * |g t| * |F t| ≤ _
      gcongr <;> first | exact hgb t ht | exact hFb t ht
    have h₃ : |e t * g t * f t| ≤ (3 * peakKernel z t * M) * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hen]
      change regularizerResidual p z t * |g t| * |f t| ≤ _
      exact mul_le_mul (mul_le_mul he (hgb t ht) (abs_nonneg _) (by positivity))
        (hfb t ht) (abs_nonneg _) (by positivity)
    have h₄ : |w t * g t * u t * f t| ≤ (3 * logKernel z t * M * U) * 1 := by
      rw [abs_mul, abs_mul, abs_mul]
      change |regularizer p z t| * |g t| * |u t| * |f t| ≤ _
      gcongr <;> first | exact hgb t ht | exact hub t ht | exact hfb t ht
    have htriangle : |w' t * g t * F t - e t * g t * f t| ≤
        |w' t * g t * F t| + |e t * g t * f t| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w' t * g t * F t) (-(e t * g t * f t))
    calc
      _ ≤ |w' t * g t * F t| + |e t * g t * f t| + |w t * g t * u t * f t| :=
        (abs_add_le ..).trans (add_le_add_left htriangle _)
      _ ≤ _ := by
        unfold K
        convert add_le_add (add_le_add h₁ h₃) h₄ using 1
        ring
  have hint := abs_integral_le_of_pointwise hT.1 (hK.intervalIntegrable _ _) hpoint
  have hkernel : (∫ t in (0 : ℝ)..T, K t) ≤
      (6 * M) * (16 / √z) + (3 * (M * U)) * ((8 / z) * log z) := by
    unfold K
    rw [integral_add (((continuous_peakKernel hz₀.le).const_mul _).intervalIntegrable _ _)
      (((continuous_logKernel hz₀).const_mul _).intervalIntegrable _ _),
      integral_const_mul, integral_const_mul]
    gcongr
    · exact integral_peakKernel hz₀ hT
    · exact integral_logKernel hz hT
  rw [show (∫ t in (0 : ℝ)..T, g t * f t) + (∫ t in (0 : ℝ)..T, w t * g' t * F t) =
      w T * g T * F T - w 0 * g 0 * F 0 - ∫ t in (0 : ℝ)..T, err t by linarith]
  have htriangle : |w T * g T * F T - w 0 * g 0 * F 0| ≤
      |w T * g T * F T| + |w 0 * g 0 * F 0| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w T * g T * F T) (-(w 0 * g 0 * F 0))
  calc
    _ ≤ |w T * g T * F T| + |w 0 * g 0 * F 0| + |∫ t in (0 : ℝ)..T, err t| := by
      rw [sub_eq_add_neg]
      exact (abs_add_le ..).trans (by rw [abs_neg]; exact add_le_add_left htriangle _)
    _ ≤ M / √z + M / √z + ((6 * M) * (16 / √z) +
        (3 * (M * U)) * ((8 / z) * log z)) :=
      add_le_add (add_le_add (hend T ⟨hT.1, le_rfl⟩) (hend 0 ⟨le_rfl, hT.1⟩))
        (hint.trans hkernel)
    _ ≤ _ := by
      have hh : 0 ≤ M / √z := by positivity
      nlinarith only [hh, show 100 * M / √z = 100 * (M / √z) by ring,
        show 6 * M * (16 / √z) = 96 * (M / √z) by ring,
        show 3 * (M * U) * (8 / z * log z) =
          24 / z * log z * (M * U) by ring]

end Josephson

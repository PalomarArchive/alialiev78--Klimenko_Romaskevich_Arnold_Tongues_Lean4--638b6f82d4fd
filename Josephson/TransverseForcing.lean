module

public import Josephson.GeneralizedForcing
public import Josephson.ForcingKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
# Rotation bounds for transversely signed forcing

The forcing enters only through a Lipschitz bound and the measure of its small
level sets. Integration by parts is valid for absolutely continuous factors.
-/

@[expose] public section

open Real Filter Function Set intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

noncomputable def rationalWeight (z d : ℝ) : ℝ := d / (d ^ 2 + z)

theorem rationalWeight_hasDerivAt {z : ℝ} (hz : 0 < z) (d : ℝ) :
    HasDerivAt (rationalWeight z) ((z - d ^ 2) / (d ^ 2 + z) ^ 2) d := by
  have hD : d ^ 2 + z ≠ 0 := by positivity
  have h := (hasDerivAt_id d).div (((hasDerivAt_id d).pow 2).add_const z) hD
  change HasDerivAt (fun d ↦ d / (d ^ 2 + z)) _ _
  convert h using 1
  · rfl
  · norm_num [Pi.pow_apply]
    ring

private theorem rationalWeight_deriv_bound {z : ℝ} (hz : 0 < z) (d : ℝ) :
    |(z - d ^ 2) / (d ^ 2 + z) ^ 2| ≤ 1 / (d ^ 2 + z) := by
  have hD : 0 < d ^ 2 + z := by positivity
  rw [abs_div, abs_of_pos (pow_pos hD 2), div_le_div_iff₀ (pow_pos hD 2) hD, one_mul]
  rw [pow_two (d ^ 2 + z)]
  apply mul_le_mul_of_nonneg_right _ hD.le
  exact abs_le.mpr ⟨by linarith, by nlinarith only [sq_nonneg d]⟩

theorem rationalWeight_lipschitz {z : ℝ} (hz : 0 < z) :
    LipschitzWith ⟨1 / z, by positivity⟩ (rationalWeight z) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun d ↦ (rationalWeight_hasDerivAt hz d).differentiableAt)
  intro d
  change ‖deriv (rationalWeight z) d‖ ≤ 1 / z
  rw [(rationalWeight_hasDerivAt hz d).deriv, Real.norm_eq_abs]
  exact (rationalWeight_deriv_bound hz d).trans (one_div_le_one_div_of_le hz (le_add_of_nonneg_left (sq_nonneg d)))

theorem rationalWeight_bounds {p z : ℝ} (g : ℝ → ℝ) (hz : 0 < z)
    (hp : |p| ≤ √z) (t : ℝ) :
    |rationalWeight z (p + z * g t)| ≤ 1 / √z ∧
    |rationalWeight z (p + z * g t)| ≤ 3 * forcingLogKernel g z t ∧
    z / ((p + z * g t) ^ 2 + z) ≤ 3 * forcingPeakKernel g z t := by
  let d := p + z * g t
  let s := √z
  let A := d ^ 2 + z
  have hs : 0 < s := sqrt_pos.2 hz
  have hsq : s ^ 2 = z := sq_sqrt hz.le
  have hA : 0 < A := by positivity
  have hsc : |z * g t| ≤ |d| + s := by
    have h : z * g t = d - p := by unfold d; ring
    rw [h]
    have hh : |d - p| ≤ |d| + |p| := by simpa [sub_eq_add_neg] using abs_add_le d (-p)
    exact hh.trans (add_le_add_right hp _)
  have hd : |d| * s ≤ A := by
    nlinarith only [sq_nonneg (|d| - s), sq_abs d, hsq, sq_nonneg d, hz]
  have hR : |rationalWeight z (p + z * g t)| = |d| / A := by
    rw [rationalWeight, abs_div, abs_of_pos hA]
  have hB : z * (1 + z * (g t) ^ 2) ≤ 3 * A := by
    have hd' : (z * g t) ^ 2 ≤ (|d| + s) ^ 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hsc 2
      rwa [sq_abs] at hh
    nlinarith only [hd', sq_nonneg (|d| - s), sq_abs d, hsq]
  have hE : z / ((p + z * g t) ^ 2 + z) ≤ 3 * forcingPeakKernel g z t := by
    change z / A ≤ 3 * (1 / (1 + z * g t ^ 2))
    rw [mul_one_div, div_le_div_iff₀ hA (by positivity)]
    exact hB
  refine ⟨?_, ?_, hE⟩
  · rw [hR, div_le_div_iff₀ hA hs]
    simpa only [one_mul] using hd
  · rw [hR]
    unfold forcingLogKernel
    rw [mul_one_div, div_le_div_iff₀ hA (by positivity)]
    have hzg : |z * g t| = z * |g t| := by rw [abs_mul, abs_of_pos hz]
    rw [← hzg]
    change |d| * (s + |z * g t|) ≤ 3 * A
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left hsc s) (abs_nonneg d)
    nlinarith only [hm, hd, sq_abs d, hsq, sq_nonneg d, hz]

theorem affine_lipschitz {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (p : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    LipschitzWith (⟨z, hz⟩ * L) (fun t ↦ p + z * g t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show p + z * g x - (p + z * g y) = z * (g x - g y) by ring, abs_mul, abs_of_nonneg hz]
  change _ ≤ (z * (L : ℝ)) * |x - y|
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hg.dist_le_mul x y) hz

theorem deriv_rationalWeight_bound {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {p z : ℝ} (hz : 0 < z) (hp : |p| ≤ √z)
    (t : ℝ) (ht : DifferentiableAt ℝ g t) :
    |deriv (fun v ↦ rationalWeight z (p + z * g v)) t| ≤
      3 * forcingPeakKernel g z t * L := by
  have hD := (ht.hasDerivAt.const_mul z).const_add p
  have hR := (rationalWeight_hasDerivAt hz (p + z * g t)).comp t hD
  change |deriv (rationalWeight z ∘ fun t ↦ p + z * g t) t| ≤ _
  rw [hR.deriv, abs_mul, abs_mul, abs_of_pos hz]
  have hG : |deriv g t| ≤ (L : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hg
  let D := p + z * g t
  have hD₀ : 0 < D ^ 2 + z := by positivity
  calc
    _ ≤ (1 / (D ^ 2 + z)) * (z * (L : ℝ)) := by
      apply mul_le_mul (rationalWeight_deriv_bound hz D)
        (mul_le_mul_of_nonneg_left hG hz.le) (by positivity) (by positivity)
    _ = z / (D ^ 2 + z) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rationalWeight_bounds g hz hp t).2.2
      (NNReal.coe_nonneg L)

theorem responsePrimitive_lipschitz {f : ℝ → ℝ} {M : ℝ}
    (hf : Continuous f) (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    LipschitzWith ⟨M, hM⟩ (responsePrimitive f) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t ↦ (responsePrimitive_deriv hf t).differentiableAt)
  intro t
  change ‖deriv (responsePrimitive f) t‖ ≤ M
  rw [(responsePrimitive_deriv hf t).deriv, Real.norm_eq_abs]
  exact hfM t

theorem forcedTrajectory_lipschitz {f g : ℝ → ℝ} {M N a b μ : ℝ}
    {x : ℝ → ℝ} (hx : IsForcedTrajectory f g a b μ x)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hfM : ∀ t, |f t| ≤ M) (hgN : ∀ t, |g t| ≤ N) :
    LipschitzOnWith ⟨|a / μ| + |b / μ| * N + |1 / μ| * M, by positivity⟩ x (Icc 0 period) := by
  refine (convex_Icc 0 period).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hx ?_
  intro t _
  change ‖a / μ + b / μ * g t + 1 / μ * f (x t)‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hgN t) (abs_nonneg _)) _
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfM (x t)) (abs_nonneg _)

/-- Uniform weighted integral estimate for a general Lipschitz time forcing. -/
theorem forcedTrajectory_weightedIntegral_prefix {f g : ℝ → ℝ} {Lg : ℝ≥0} {M N a b μ : ℝ}
    {x : ℝ → ℝ} (hf : Continuous f) (hfper : Periodic f period)
    (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hfM : ∀ t, |f t| ≤ M)
    (hg : LipschitzWith Lg g) (hgN : ∀ t, |g t| ≤ N)
    (hμ : 0 < μ) (hz : 0 < b / μ) (hp : |a / μ| ≤ √(b / μ))
    (hx : IsForcedTrajectory f g a b μ x) {T : ℝ} (hT : T ∈ Icc 0 period) :
    |∫ t in (0 : ℝ)..T, f (x t)| ≤
      (2 * period * M) / √(b / μ) +
      (3 * M * (1 + period * (Lg : ℝ))) *
        (∫ t in (0 : ℝ)..T, forcingPeakKernel g (b / μ) t) +
      ((3 * M ^ 2) / μ) *
        (∫ t in (0 : ℝ)..T, forcingLogKernel g (b / μ) t) := by
  let p := a / μ
  let z := b / μ
  let q := 1 / μ
  have hq : 0 < q := one_div_pos.mpr hμ
  let D : ℝ → ℝ := fun t ↦ p + z * g t
  let R : ℝ → ℝ := fun t ↦ rationalWeight z (D t)
  let E : ℝ → ℝ := fun t ↦ z / ((D t) ^ 2 + z)
  let F : ℝ → ℝ := fun t ↦ responsePrimitive f (x t)
  let v : ℝ → ℝ := fun t ↦ f (x t)
  have hsub : Icc 0 T ⊆ Icc 0 period := Icc_subset_Icc_right hT.2
  have hRac : AbsolutelyContinuousOnInterval R 0 T :=
    ((rationalWeight_lipschitz hz).comp (affine_lipschitz hg p hz.le)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hxac : AbsolutelyContinuousOnInterval x 0 T := by
    have hlip := forcedTrajectory_lipschitz hx hM hN hfM hgN
    have HL := hlip.mono hsub
    rw [← uIcc_of_le hT.1] at HL
    exact HL.absolutelyContinuousOnInterval
  have hFac : AbsolutelyContinuousOnInterval F 0 T :=
    (responsePrimitive_lipschitz hf hM hfM).comp_absolutelyContinuousOnInterval hxac
  have hFbd (t : ℝ) : |F t| ≤ period * M := abs_responsePrimitive_le hf hfper hfzero hfM (x t)
  have hvc : ContinuousOn v (uIcc 0 T) := by
    rw [uIcc_of_le hT.1]
    exact hf.comp_continuousOn (hx.continuousOn.mono hsub)
  have hEc : Continuous E := by
    have hD : Continuous D := continuous_const.add (continuous_const.mul hg.continuous)
    exact continuous_const.div ((hD.pow 2).add continuous_const) (fun _ ↦ by positivity)
  have hgac : AbsolutelyContinuousOnInterval g 0 T :=
    hg.lipschitzOnWith.absolutelyContinuousOnInterval
  let err : ℝ → ℝ := fun t ↦ deriv R t * F t - E t * v t + q * R t * v t ^ 2
  have hErr : IntervalIntegrable err MeasureTheory.volume 0 T :=
    (((hRac.intervalIntegrable_deriv.mul_continuousOn hFac.continuousOn).sub
      ((hEc.continuousOn.mul hvc).intervalIntegrable)).add
      (((continuousOn_const.mul hRac.continuousOn).mul (hvc.pow 2)).intervalIntegrable))
  have hFTC := hRac.integral_deriv_mul_eq_sub hFac
  have hid : (∫ t in (0 : ℝ)..T, deriv R t * F t + R t * deriv F t) =
      ∫ t in (0 : ℝ)..T, v t + err t := by
    apply integral_congr_Ioo_of_le hT.1
    intro t ht
    have hxt := (hx t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hT.2))
    have hFt := (responsePrimitive_deriv hf (x t)).comp t hxt
    have hfxt : deriv F t = (D t + q * v t) * v t :=
      hFt.deriv.trans (by dsimp [v, D, p, z, q]; ring)
    have hW : R t * D t = 1 - E t := by
      have hD : D t ^ 2 + z ≠ 0 := by positivity
      dsimp [R, rationalWeight, E]
      field_simp [hD]
      ring
    change deriv R t * F t + R t * deriv F t = v t + err t
    rw [hfxt]
    unfold err
    linear_combination v t * hW
  rw [hid, integral_add hvc.intervalIntegrable hErr] at hFTC
  let K := forcingPeakKernel g z
  let H := forcingLogKernel g z
  let A := 3 * M * (1 + period * (Lg : ℝ))
  let B := 3 * M ^ 2 / μ
  have hKA : Continuous (fun t ↦ A * K t) :=
    continuous_const.mul (continuous_forcingPeakKernel hg.continuous hz.le)
  have hHB : Continuous (fun t ↦ B * H t) :=
    continuous_const.mul (continuous_forcingLogKernel hg.continuous hz)
  have hErr_int : |∫ t in (0 : ℝ)..T, err t| ≤
      A * (∫ t in (0 : ℝ)..T, K t) + B * (∫ t in (0 : ℝ)..T, H t) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hKA.intervalIntegrable _ _) (hHB.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hT.1 _ ((hKA.add hHB).intervalIntegrable _ _)
    filter_upwards [hgac.ae_differentiableAt] with t ht hti
    have ht' := ht (by
      rw [uIcc_of_le hT.1]
      exact ⟨hti.1.le, hti.2⟩)
    obtain ⟨_, hRlog, hEpeak⟩ := rationalWeight_bounds g hz hp t
    have hRp := deriv_rationalWeight_bound hg hz hp t ht'
    have hnK : 0 ≤ 3 * K t := by dsimp [K, forcingPeakKernel]; positivity
    have hnH : 0 ≤ 3 * H t := by dsimp [H, forcingLogKernel]; positivity
    have he₀ : 0 ≤ E t := by dsimp [E]; positivity
    have huv : |v t ^ 2| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (v t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfM (x t)) 2
    have h₁ : |deriv R t * F t| ≤ (3 * K t * Lg) * (period * M) := by
      rw [abs_mul]
      exact mul_le_mul hRp (hFbd t) (abs_nonneg _) (by positivity)
    have h₂ : |E t * v t| ≤ (3 * K t) * M := by
      rw [abs_mul, abs_of_nonneg he₀]
      exact mul_le_mul hEpeak (hfM _) (abs_nonneg _) hnK
    have h₃ : |q * R t * v t ^ 2| ≤ q * (3 * H t) * M ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hRlog hq.le) huv (abs_nonneg _) (by positivity)
    have hsub : |deriv R t * F t - E t * v t| ≤
        |deriv R t * F t| + |E t * v t| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (deriv R t * F t) (-(E t * v t))
    rw [Real.norm_eq_abs]
    exact (abs_add_le ..).trans ((add_le_add (hsub.trans (add_le_add h₁ h₂)) h₃).trans_eq (by
      dsimp only [A, B, q, Pi.add_apply, Pi.mul_apply]
      ring))
  have hRF (t : ℝ) : |R t * F t| ≤ 1 / √z * (period * M) := by
    rw [abs_mul]
    exact mul_le_mul (rationalWeight_bounds g hz hp t).1 (hFbd t) (abs_nonneg _) (by positivity)
  have hF₀ : (∫ t in (0 : ℝ)..T, v t) = (R T * F T - R 0 * F 0) -
      ∫ t in (0 : ℝ)..T, err t := by linarith only [hFTC]
  change |∫ t in (0 : ℝ)..T, v t| ≤ _
  rw [hF₀]
  have hsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  exact (hsub ..).trans (((add_le_add (hsub ..) le_rfl).trans
    (add_le_add (add_le_add (hRF T) (hRF 0)) hErr_int)).trans_eq (by
      unfold A B z
      ring))

/-- The weighted integral estimate over the full forcing period. -/
theorem forcedTrajectory_weightedIntegral {f g : ℝ → ℝ} {Lg : ℝ≥0} {M N a b μ : ℝ}
    {x : ℝ → ℝ} (hf : Continuous f) (hfper : Periodic f period)
    (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hfM : ∀ t, |f t| ≤ M)
    (hg : LipschitzWith Lg g) (hgN : ∀ t, |g t| ≤ N)
    (hμ : 0 < μ) (hz : 0 < b / μ) (hp : |a / μ| ≤ √(b / μ))
    (hx : IsForcedTrajectory f g a b μ x) :
    |∫ t in (0 : ℝ)..period, f (x t)| ≤
      (2 * period * M) / √(b / μ) +
      (3 * M * (1 + period * (Lg : ℝ))) *
        (∫ t in (0 : ℝ)..period, forcingPeakKernel g (b / μ) t) +
      ((3 * M ^ 2) / μ) *
        (∫ t in (0 : ℝ)..period, forcingLogKernel g (b / μ) t) :=
  forcedTrajectory_weightedIntegral_prefix hf hfper hfzero hM hN hfM hg hgN hμ hz hp hx
    ⟨period_pos.le, le_rfl⟩

/-- Rotation-number estimate for periodic Lipschitz laws with zero means
and quantitatively transverse time forcing. -/
theorem generalized_transverse_rotation_estimate {f g : ℝ → ℝ}
    {Lf Lg : ℝ≥0} {L₀ L₁ L₃ : ℝ}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hfper : Periodic f period)
    (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₃ : 0 ≤ L₃)
    (hfL : ∀ x, |f x| ≤ L₁) (hgL : ∀ t, |g t| ≤ L₁)
    (hsub : ForcingSublevelBound g L₀ L₃)
    {a b μ : ℝ} (hμ : 0 < μ) (ha : |a| ≤ √(b * μ)) (hb : 4 * μ ≤ b) :
    |a / μ - forcedRotationNumber f g a b μ| ≤
      (2 * period * L₁ + 12 * L₁ * (1 + period * (Lg : ℝ)) * (L₃ + period * L₀)) /
        √(b * μ) +
      (3 * L₁ ^ 2 * (period + 2 * (L₃ + period * L₀))) / (b * μ) * log (b / μ) := by
  have hb' : 0 < b := by linarith
  have hz : 4 ≤ b / μ := (le_div_iff₀ hμ).mpr hb
  have hz₀ : 0 < b / μ := div_pos hb' hμ
  have hp : |a / μ| ≤ √(b / μ) := by
    rw [forcing_sqrt_general hb' hμ, abs_div, abs_of_pos hμ]
    exact div_le_div_of_nonneg_right ha hμ.le
  apply forcedRotationNumber_close hf hfper hg.continuous hfL hgL
  intro x₀
  obtain ⟨x, hx, hinit⟩ := exists_forcedTrajectory hf hg.continuous hfL hgL a b μ x₀
  rw [forcedPoincare_eq hf hx hinit, ← hinit,
    forcedTrajectory_displacement hx hf.continuous hg.continuous hgzero,
    abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
  have est := forcedTrajectory_weightedIntegral hf.continuous hfper hfzero h₁.le h₁.le hfL hg hgL
    hμ hz₀ hp hx
  obtain ⟨hpeak, hlog⟩ := forcing_kernel_estimates hg.continuous h₀ h₃ hsub hz
  have ht := est.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hpeak (by have := period_pos; positivity)))
    (mul_le_mul_of_nonneg_left hlog (by positivity)))
  have ht' := mul_le_mul_of_nonneg_left ht (one_div_pos.mpr hμ).le
  refine ht'.trans ?_
  have hs := forcing_sqrt_general hb' hμ
  rw [hs]
  have hnonneg : 0 ≤ (2 * period * L₁ + 12 * L₁ * (1 + period * (Lg : ℝ)) *
      (L₃ + period * L₀)) / √(b * μ) +
      (3 * L₁ ^ 2 * (period + 2 * (L₃ + period * L₀))) / (b * μ) * log (b / μ) := by
    have := period_pos
    have : 0 ≤ log (b / μ) := log_nonneg (by linarith)
    positivity
  calc
    _ = _ := by
      have : √(b * μ) ≠ 0 := (sqrt_pos.mpr (mul_pos hb' hμ)).ne'
      field_simp
      ring
    _ ≤ _ := le_mul_of_one_le_right hnonneg (by linarith [four_lt_period])

/-- Theorem 3 of Klimenko and Romaskevich with a Lipschitz response law,
which makes the initial-value problem uniquely solvable. The four
constants are uniform over both response and forcing laws. -/
theorem section5_rotation_estimate {L₀ L₁ L₂ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    ∃ C₁ C₂ K₁ K₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧
    ∀ (f g : ℝ → ℝ) (Lf : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith ⟨L₂, h₂.le⟩ g →
      Periodic f period → Periodic g period →
      (∫ t in (0 : ℝ)..period, f t) = 0 → (∫ t in (0 : ℝ)..period, g t) = 0 →
      (∀ x, |f x| ≤ L₁) → (∀ t, |g t| ≤ L₁) → ForcingSublevelBound g L₀ L₃ →
      ∀ (a b μ : ℝ), 0 < μ → |a| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
        |a / μ - forcedRotationNumber f g a b μ| ≤
          K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ∧
        K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ≤
          K₁ / √(b * μ) + (2 * K₂) / √(b * μ ^ 3) := by
  let K₁ := 2 * period * L₁ + 12 * L₁ * (1 + period * L₂) * (L₃ + period * L₀)
  let K₂ := 3 * L₁ ^ 2 * (period + 2 * (L₃ + period * L₀))
  have hT := period_pos
  have hK₁ : 0 < K₁ := by unfold K₁; positivity
  have hK₂ : 0 < K₂ := by unfold K₂; positivity
  refine ⟨1, 4, K₁, K₂, by norm_num, by norm_num, hK₁, hK₂, ?_⟩
  intro f g Lf hf hg hfper _ hfzero hgzero hfL hgL hsub a b μ hμ ha hb
  have ha' : |a| ≤ √(b * μ) := by linarith
  constructor
  · exact generalized_transverse_rotation_estimate hf hg hfper hfzero hgzero h₀ h₁ h₃.le
      hfL hgL hsub hμ ha' hb
  · have hb₀ : 0 < b := by linarith
    have hh : √(b * μ ^ 3) = √(b * μ) * μ := by
      rw [show b * μ ^ 3 = (b * μ) * μ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hμ.le]
    have hs' : 0 < √(b * μ) := by positivity
    apply add_le_add_right
    calc
      _ ≤ (K₂ / (b * μ)) * (2 * √(b / μ)) :=
        mul_le_mul_of_nonneg_left (log_le_two_sqrt (by positivity)) (by positivity)
      _ = _ := by
        rw [hh, forcing_sqrt_general hb₀ hμ]
        field_simp
        nlinarith only [sq_sqrt (show 0 ≤ b * μ by positivity)]


end Josephson

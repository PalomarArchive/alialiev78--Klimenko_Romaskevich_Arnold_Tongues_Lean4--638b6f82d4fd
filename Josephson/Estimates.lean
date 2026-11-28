module

public import Josephson.Rotation
public import Josephson.Compensation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Uniform large-forcing estimates for the Josephson equation. -/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval

namespace Josephson

private theorem forcing_sqrt {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    √(b / μ) = √(b * μ) / μ := by
  rw [show b / μ = (b * μ) / μ ^ 2 by field_simp,
    sqrt_div (by positivity), sqrt_sq hμ.le]

private theorem primitive_bound {a b μ : ℝ} {x : ℝ → ℝ} (hx : IsTrajectory a b μ x)
    (hμ : 0 < μ) (hz : 4 ≤ b / μ) (hp : |a / μ| ≤ √(b / μ))
    {T : ℝ} (hT : T ∈ Icc 0 period) :
    |∫ t in (0 : ℝ)..T, cos (x t)| ≤
      100 / √(b / μ) + (24 / (b / μ)) * log (b / μ) * (1 / μ) := by
  have hsub : Icc 0 T ⊆ Icc 0 period := Icc_subset_Icc_right hT.2
  have hc := continuous_cos.comp_continuousOn (hx.continuousOn.mono hsub)
  have h := weighted_oscillation hz hp hT (M := 1) (U := 1 / μ) (by norm_num) (by positivity)
    (F := fun t ↦ sin (x t)) (f := fun t ↦ cos (x t)) (g := fun _ ↦ 1)
    (g' := fun _ ↦ 0) (u := fun t ↦ (1 / μ) * cos (x t))
    (fun t ht ↦ by simpa [phaseSlope, mul_comm] using ((hx t (hsub ht)).mono hsub).sin)
    (fun t _ ↦ hasDerivWithinAt_const t _ 1) hc continuousOn_const
    (continuousOn_const.mul hc) (fun _ _ ↦ abs_sin_le_one _) (fun _ _ ↦ abs_cos_le_one _)
    (by simp) (fun t _ ↦ by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
  simpa only [mul_one, one_mul, mul_zero, zero_mul, integral_zero, add_zero] using h

/-- Theorem 1 of Klimenko and Romaskevich, with both bounds in (6). -/
theorem rotation_estimate :
    ∃ C₁ C₂ K₁ K₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧
    ∀ (a b μ : ℝ), 0 < μ → |a| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
      |a / μ - rotationNumber a b μ| ≤
        K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ∧
      K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ≤
        K₁ / √(b * μ) + (2 * K₂) / √(b * μ ^ 3) := by
  refine ⟨1, 4, 100, 24, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b μ hμ ha hb
  have hb₀ : 0 < b := by linarith
  have hz : 4 ≤ b / μ := (le_div_iff₀ hμ).mpr hb
  have hs := forcing_sqrt hb₀ hμ
  have hp : |a / μ| ≤ √(b / μ) := by
    rw [hs, abs_div, abs_of_pos hμ]
    exact div_le_div_of_nonneg_right (by simpa using (show |a| ≤ 1 * √(b * μ) by linarith)) hμ.le
  have hscale : (1 / μ) * (100 / √(b / μ) + (24 / (b / μ)) * log (b / μ) * (1 / μ)) =
      100 / √(b * μ) + 24 / (b * μ) * log (b / μ) := by
    rw [hs]
    field_simp
  constructor
  · apply rotationNumber_close
    intro x₀
    rw [poincare_displacement, add_sub_cancel_left, abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
    have hx := (Classical.choose_spec (exists_trajectory a b μ x₀)).1
    have hT : period ∈ Icc 0 period := ⟨period_pos.le, le_rfl⟩
    have h := mul_le_mul_of_nonneg_left (primitive_bound hx hμ hz hp hT)
      (one_div_pos.mpr hμ).le
    rw [hscale] at h
    have hl : 0 ≤ log (b / μ) := log_nonneg (by linarith)
    exact h.trans (le_mul_of_one_le_right (by positivity) (by linarith [four_lt_period]))
  · have hh : √(b * μ ^ 3) = √(b * μ) * μ := by
      rw [show b * μ ^ 3 = (b * μ) * μ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hμ.le]
    have hs' : 0 < √(b * μ) := by positivity
    apply add_le_add_right
    calc
      _ ≤ (24 / (b * μ)) * (2 * √(b / μ)) :=
        mul_le_mul_of_nonneg_left (log_le_two_sqrt (by positivity)) (by positivity)
      _ = _ := by
        rw [hh, hs]
        field_simp
        nlinarith only [sq_sqrt (show 0 ≤ b * μ by positivity)]

private theorem power_sqrt_le {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (hn : n ≤ 6) :
    (√q) ^ n ≤ 1 + q ^ 3 := by
  rcases le_total (√q) 1 with h | h
  · have hpow := pow_le_pow_left₀ (sqrt_nonneg q) h n
    rw [one_pow] at hpow
    linarith only [hpow, pow_nonneg hq 3]
  · have he : (√q) ^ 6 = q ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_sqrt hq]
    exact (pow_le_pow_right₀ h hn).trans (by rw [he]; linarith)

private theorem mean_cos_error {a b μ a₀ : ℝ} {k : ℤ} {x : ℝ → ℝ}
    (hμ : 0 < μ) (hz : 4 ≤ b / μ) (hp : |a / μ| ≤ √(b / μ))
    (hk : |(k : ℝ)| ≤ √(b / μ)) (hqz : 1 / μ ≤ √(b / μ))
    (hx : IsTrajectory a b μ x) (hx₀ : x 0 = a₀)
    (hxT : x period = a₀ + period * (k : ℝ)) :
    |(∫ t in (0 : ℝ)..period, cos (x t)) -
      (∫ t in (0 : ℝ)..period, cos (a₀ + (k : ℝ) * t + b / μ * sin t))| / period
      ≤ 200000 * (1 + (1 / μ) ^ 3) / (b / μ) := by
  let z := b / μ
  let q := 1 / μ
  let s := √z
  let p := a / μ
  let v := p - (k : ℝ)
  have hz₀ : 0 < z := by dsimp [z]; linarith
  have hq : 0 < q := one_div_pos.mpr hμ
  have hs : 0 < s := sqrt_pos.2 hz₀
  have hsz : s ^ 2 = z := sq_sqrt hz₀.le
  have hT : period ∈ Icc 0 period := ⟨period_pos.le, le_rfl⟩
  have hT₁ : 1 ≤ period := by linarith [four_lt_period]
  let E := 100 / s + (24 / z) * log z * q
  have hlog : 0 ≤ log z := log_nonneg (by dsimp [z]; linarith)
  have hE : 0 ≤ E := by unfold E; positivity
  let u := √q
  have hu : 0 < u := sqrt_pos.2 hq
  have huq : u ^ 2 = q := sq_sqrt hq.le
  have hE' : E ≤ 100 * (1 + u) / s := by
    have hlogs : log z ≤ 4 * √s := by
      have h := log_le_two_sqrt hs
      dsimp [s] at h
      rw [log_sqrt hz₀.le] at h
      linarith
    have hur : u ≤ √s := Real.sqrt_le_sqrt hqz
    have hsr : 0 < √s := sqrt_pos.2 hs
    have hsru : (√s) ^ 2 = s := sq_sqrt hs.le
    have hmul : q * log z ≤ 4 * u * s := by
      refine (mul_le_mul_of_nonneg_left hlogs hq.le).trans ?_
      have hh := mul_le_mul_of_nonneg_left hur
        (show 0 ≤ 4 * u * √s by positivity)
      calc
        _ = (4 * u * √s) * u := by rw [← huq]; ring
        _ ≤ (4 * u * √s) * √s := hh
        _ = _ := by rw [← hsru]; ring_nf; rw [sqrt_sq hsr.le]
    have h := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 24 / z by positivity)
    have hr : 24 / z * (4 * u * s) = 96 * u / s := by
      rw [← hsz]
      field_simp
      ring
    rw [hr] at h
    unfold E
    rw [show 24 / z * log z * q = 24 / z * (q * log z) by ring,
      show 100 * (1 + u) / s = 100 / s + 100 * u / s by ring]
    exact add_le_add_right (h.trans (by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (96 : ℝ) ≤ 100) hu.le) hs.le
      exact hm)) _
  have hclose : v * period = -q * ∫ t in (0 : ℝ)..period, cos (x t) := by
    have hi := trajectory_integral hx hT
    rw [hx₀, hxT, show sin period = 0 from sin_two_pi, mul_zero, add_zero] at hi
    unfold v p q
    linarith
  have hv : |v| * period ≤ q * E := by
    have hprim := primitive_bound hx hμ hz hp hT
    have hh := congrArg abs hclose
    rw [abs_mul, abs_of_pos period_pos, neg_mul, abs_neg, abs_mul, abs_of_pos hq] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_left hprim hq.le
  have hv₀ : |v| ≤ q * E :=
    (le_mul_of_one_le_right (abs_nonneg _) hT₁).trans hv
  let θ : ℝ → ℝ := fun t ↦ a₀ + (k : ℝ) * t + z * sin t
  let ψ : ℝ → ℝ := fun t ↦ x t - θ t
  let M := 200 * q * (1 + u) / s
  have hM : 0 ≤ M := by unfold M; positivity
  have hθ (t : ℝ) : HasDerivAt θ (phaseSlope (k : ℝ) z t) t := by
    convert (((hasDerivAt_id t).const_mul (k : ℝ)).const_add a₀).add
      ((hasDerivAt_sin t).const_mul z) using 1
    · rfl
    · simp [phaseSlope]
  have hθc : Continuous θ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt
  have hψ (t : ℝ) (ht : t ∈ Icc 0 period) :
      HasDerivWithinAt ψ (v + q * cos (x t)) (Icc 0 period) t := by
    convert (hx t ht).sub (hθ t).hasDerivWithinAt using 1
    unfold v p q phaseSlope z
    ring
  have hψc : ContinuousOn ψ (Icc 0 period) := hx.continuousOn.sub hθc.continuousOn
  have hψb (t : ℝ) (ht : t ∈ Icc 0 period) : |ψ t| ≤ M := by
    have hi := trajectory_integral hx ht
    have he : ψ t = v * t + q * ∫ r in (0 : ℝ)..t, cos (x r) := by
      unfold ψ θ v p q z
      linarith only [hi, hx₀]
    rw [he]
    calc
      _ ≤ |v * t| + |q * ∫ r in (0 : ℝ)..t, cos (x r)| := abs_add_le ..
      _ ≤ q * E + q * E := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hq]
        exact add_le_add ((mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hv)
          (mul_le_mul_of_nonneg_left (primitive_bound hx hμ hz hp ht) hq.le)
      _ ≤ M := by
        unfold M
        linarith only [mul_le_mul_of_nonneg_left hE' hq.le,
          show 200 * q * (1 + u) / s = 2 * (q * (100 * (1 + u) / s)) by ring]
  have hvM : |v| ≤ M := hv₀.trans (by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hE' hq.le,
      show 0 ≤ q * (100 * (1 + u) / s) by positivity,
      show 200 * q * (1 + u) / s = 2 * (q * (100 * (1 + u) / s)) by ring])
  let w := regularizer (k : ℝ) z
  let g : ℝ → ℝ := fun t ↦ sin (ψ t)
  let g' : ℝ → ℝ := fun t ↦ cos (ψ t) * (v + q * cos (x t))
  let r : ℝ → ℝ := fun t ↦ g' t - q * cos (θ t)
  let V := M + 2 * q * M
  have hV : 0 ≤ V := by unfold V; positivity
  have hw := continuous_regularizer (p := (k : ℝ)) hz₀
  have hg' : ContinuousOn g' (Icc 0 period) :=
    (continuous_cos.comp_continuousOn hψc).mul
      (continuousOn_const.add (continuousOn_const.mul (continuous_cos.comp_continuousOn hx.continuousOn)))
  have hr : ContinuousOn r (Icc 0 period) :=
    hg'.sub (continuousOn_const.mul (continuous_cos.comp hθc).continuousOn)
  have hgb (t : ℝ) (ht : t ∈ Icc 0 period) : |g t| ≤ M :=
    (abs_sin_le_abs (x := ψ t)).trans (hψb t ht)
  have hosc := weighted_oscillation hz hk hT (M := M) (U := 0) hM le_rfl
    (F := fun t ↦ -cos (θ t)) (f := fun t ↦ sin (θ t)) (g := g) (g' := g')
    (u := fun _ ↦ 0)
    (fun t _ ↦ by
      convert ((hθ t).cos.neg).hasDerivWithinAt using 1
      ring)
    (fun t ht ↦ by simpa [g, g', mul_comm] using (hψ t ht).sin)
    (continuous_sin.comp hθc).continuousOn hg' continuousOn_const
    (by simp [abs_cos_le_one]) (by simp [abs_sin_le_one]) hgb (by simp)
  have hosc' : |(∫ t in (0 : ℝ)..period, g t * sin (θ t)) -
      (∫ t in (0 : ℝ)..period, w t * g' t * cos (θ t))| ≤ 100 * M / s := by
    have hh : (∫ t in (0 : ℝ)..period, w t * g' t * (-cos (θ t))) =
        -(∫ t in (0 : ℝ)..period, w t * g' t * cos (θ t)) := by
      simp only [mul_neg, integral_neg]
    change |(∫ t in (0 : ℝ)..period, g t * sin (θ t)) +
      (∫ t in (0 : ℝ)..period, w t * g' t * (-cos (θ t)))| ≤ _ at hosc
    simpa only [mul_zero, add_zero, hh, ← sub_eq_add_neg] using hosc
  have hrb (t : ℝ) (ht : t ∈ Icc 0 period) : |r t| ≤ V := by
    have hi : r t = cos (ψ t) * v + q * (cos (ψ t) * (cos (x t) - cos (θ t)) +
        (cos (ψ t) - 1) * cos (θ t)) := by unfold r g'; ring
    have hcx := (abs_cos_sub_cos_le (x t) (θ t)).trans (hψb t ht)
    have hcψ : |cos (ψ t) - 1| ≤ M := by
      simpa only [cos_zero, sub_zero] using
        (abs_cos_sub_cos_le (ψ t) 0).trans (by simpa only [sub_zero] using hψb t ht)
    rw [hi]
    calc
      _ ≤ |cos (ψ t) * v| + |q * (cos (ψ t) * (cos (x t) - cos (θ t)) +
          (cos (ψ t) - 1) * cos (θ t))| := abs_add_le ..
      _ ≤ 1 * M + q * (1 * M + M * 1) := by
        simp only [abs_mul, abs_of_pos hq]
        refine add_le_add (mul_le_mul (abs_cos_le_one _) hvM (abs_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_left ?_ hq.le)
        refine (abs_add_le ..).trans ?_
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (abs_cos_le_one _) hcx (abs_nonneg _) zero_le_one)
          (mul_le_mul hcψ (abs_cos_le_one _) (abs_nonneg _) hM)
      _ = _ := by unfold V; ring
  have hrint := abs_integral_regularizer_mul hz hk hV (u := fun t ↦ r t * cos (θ t))
    (fun t ht ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hrb t ht))
  have hsplit : (∫ t in (0 : ℝ)..period, w t * g' t * cos (θ t)) =
      q * (∫ t in (0 : ℝ)..period, w t * cos (θ t) ^ 2) +
        (∫ t in (0 : ℝ)..period, w t * (r t * cos (θ t))) := by
    have h₁ : ContinuousOn (fun t ↦ q * (w t * cos (θ t) ^ 2)) (Icc 0 period) :=
      continuousOn_const.mul (hw.continuousOn.mul ((continuous_cos.comp hθc).pow 2).continuousOn)
    have h₂ : ContinuousOn (fun t ↦ w t * (r t * cos (θ t))) (Icc 0 period) :=
      hw.continuousOn.mul (hr.mul (continuous_cos.comp hθc).continuousOn)
    rw [← integral_const_mul, ← integral_add (h₁.intervalIntegrable_of_Icc period_pos.le)
      (h₂.intervalIntegrable_of_Icc period_pos.le)]
    exact integral_congr fun t _ ↦ by unfold r; ring
  have hcontrol : |∫ t in (0 : ℝ)..period, w t * g' t * cos (θ t)| ≤
      q * (90 / z) + 48 * V / s := by
    rw [hsplit]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_pos hq]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_integral_regularizer_cos_sq hz hk) hq.le) hrint
  have hmain : |∫ t in (0 : ℝ)..period, g t * sin (θ t)| ≤
      100 * M / s + q * (90 / z) + 48 * V / s := by
    have h := abs_add_le
      ((∫ t in (0 : ℝ)..period, g t * sin (θ t)) -
      (∫ t in (0 : ℝ)..period, w t * g' t * cos (θ t)))
      (∫ t in (0 : ℝ)..period, w t * g' t * cos (θ t))
    rw [sub_add_cancel] at h
    linarith only [h, hosc', hcontrol]
  have hrem : |∫ t in (0 : ℝ)..period, cos (θ t) * (cos (ψ t) - 1)| ≤
      (M ^ 2 / 2) * period := by
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period)
      (C := M ^ 2 / 2) (f := fun t ↦ cos (θ t) * (cos (ψ t) - 1)) (fun t ht ↦ by
        rw [uIoc_of_le period_pos.le] at ht
        have hbb := hψb t ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
        have hbound : -(cos (ψ t) - 1) ≤ M ^ 2 / 2 := by
          have hh := pow_le_pow_left₀ (abs_nonneg _) hbb 2
          rw [sq_abs] at hh
          linarith only [one_sub_sq_div_two_le_cos (x := ψ t), hh]
        exact (mul_le_mul_of_nonneg_right (abs_cos_le_one _)
          (neg_nonneg.mpr (sub_nonpos.mpr (cos_le_one _)))).trans (by simpa using hbound))
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos period_pos] using h
  have heq : (∫ t in (0 : ℝ)..period, cos (x t)) -
      (∫ t in (0 : ℝ)..period, cos (θ t)) =
      (∫ t in (0 : ℝ)..period, cos (θ t) * (cos (ψ t) - 1)) -
        (∫ t in (0 : ℝ)..period, g t * sin (θ t)) := by
    have hxC : IntervalIntegrable (fun t ↦ cos (x t)) MeasureTheory.volume 0 period :=
      (continuous_cos.comp_continuousOn hx.continuousOn).intervalIntegrable_of_Icc period_pos.le
    have hrC : IntervalIntegrable (fun t ↦ cos (θ t) * (cos (ψ t) - 1))
        MeasureTheory.volume 0 period :=
      ((continuous_cos.comp hθc).continuousOn.mul
        ((continuous_cos.comp_continuousOn hψc).sub continuousOn_const)).intervalIntegrable_of_Icc
          period_pos.le
    have hgC : IntervalIntegrable (fun t ↦ g t * sin (θ t)) MeasureTheory.volume 0 period :=
      ((continuous_sin.comp_continuousOn hψc).mul
        (continuous_sin.comp hθc).continuousOn).intervalIntegrable_of_Icc period_pos.le
    have hθC : IntervalIntegrable (fun t ↦ cos (θ t)) MeasureTheory.volume 0 period :=
      (continuous_cos.comp hθc).intervalIntegrable _ _
    rw [← integral_sub hxC hθC,
      ← integral_sub hrC hgC]
    apply integral_congr
    intro t _
    have hh : x t = θ t + ψ t := by unfold ψ; ring
    dsimp only
    rw [hh, cos_add]
    unfold g
    ring
  change |(∫ t in (0 : ℝ)..period, cos (x t)) -
    (∫ t in (0 : ℝ)..period, cos (θ t))| / period ≤ _
  rw [heq]
  have hnon : 0 ≤ 100 * M / s + q * (90 / z) + 48 * V / s := by positivity
  calc
    _ ≤ M ^ 2 / 2 + (100 * M / s + q * (90 / z) + 48 * V / s) / period := by
      apply (div_le_iff₀ period_pos).mpr
      rw [add_mul, div_mul_cancel₀ _ period_pos.ne']
      exact (abs_sub_le_abs_add ..).trans (add_le_add hrem hmain)
    _ ≤ M ^ 2 / 2 + (100 * M / s + q * (90 / z) + 48 * V / s) := by
      gcongr
      exact div_le_self hnon hT₁
    _ ≤ _ := by
      change _ ≤ 200000 * (1 + q ^ 3) / z
      apply (le_div_iff₀ hz₀).mpr
      have he : (M ^ 2 / 2 + (100 * M / s + q * (90 / z) + 48 * V / s)) * z =
          20000 * (u ^ 4 + 2 * u ^ 5 + u ^ 6) + 29600 * (u ^ 2 + u ^ 3) +
            19200 * (u ^ 4 + u ^ 5) + 90 * u ^ 2 := by
        unfold V M
        rw [← hsz, ← huq]
        field_simp
        ring
      rw [he]
      have h₂ := power_sqrt_le hq.le (n := 2) (by decide)
      have h₃ := power_sqrt_le hq.le (n := 3) (by decide)
      have h₄ := power_sqrt_le hq.le (n := 4) (by decide)
      have h₅ := power_sqrt_le hq.le (n := 5) (by decide)
      have h₆ := power_sqrt_le hq.le (n := 6) (by decide)
      change u ^ 2 ≤ 1 + q ^ 3 at h₂
      change u ^ 3 ≤ 1 + q ^ 3 at h₃
      change u ^ 4 ≤ 1 + q ^ 3 at h₄
      change u ^ 5 ≤ 1 + q ^ 3 at h₅
      change u ^ 6 ≤ 1 + q ^ 3 at h₆
      nlinarith only [h₂, h₃, h₄, h₅, h₆, pow_nonneg hq.le 3]

private theorem return_estimate {a b μ x₀ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (hk : |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ)) (hb : 4 * μ ≤ b)
    (hret : Returns b μ k x₀ a) :
    |a / μ - (k : ℝ) + (1 / μ) *
      ((∫ t in (0 : ℝ)..period, cos (x₀ + (k : ℝ) * t + b / μ * sin t)) / period)| ≤
        (1 / b) * (200000 + 200000 / μ ^ 3) := by
  have hb₀ : 0 < b := by linarith
  have hs := forcing_sqrt hb₀ hμ
  have hz : 4 ≤ b / μ := (le_div_iff₀ hμ).mpr hb
  have hcoarse := poincare_coarse_bound (a := a) (b := b) (x₀ := x₀) hμ
  have hv : |a - (k : ℝ) * μ| ≤ 1 := by
    rw [show poincare a b μ x₀ = x₀ + period * (k : ℝ) from hret] at hcoarse
    rw [show x₀ + period * (k : ℝ) - x₀ - a / μ * period =
      -(period / μ) * (a - (k : ℝ) * μ) by field_simp; ring, abs_mul,
      abs_neg, abs_of_pos (div_pos period_pos hμ)] at hcoarse
    have he : (1 / μ) * period = (period / μ) * 1 := by ring
    rw [he] at hcoarse
    exact le_of_mul_le_mul_left hcoarse (div_pos period_pos hμ)
  have hc : |a| ≤ |(k : ℝ) * μ| + 1 := by
    have hh := abs_add_le (a - (k : ℝ) * μ) ((k : ℝ) * μ)
    rw [sub_add_cancel] at hh
    exact hh.trans (by linarith only [hv])
  have hp : |a / μ| ≤ √(b / μ) := by
    rw [hs, abs_div, abs_of_pos hμ]
    exact div_le_div_of_nonneg_right (by linarith [sqrt_nonneg (b * μ)]) hμ.le
  have hkn : |(k : ℝ)| ≤ √(b / μ) := by
    rw [hs, le_div_iff₀ hμ]
    have hmul : |(k : ℝ)| * μ = |(k : ℝ) * μ| := by rw [abs_mul, abs_of_pos hμ]
    rw [hmul]
    linarith [sqrt_nonneg (b * μ)]
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  have hxT : x period = x₀ + period * (k : ℝ) := (poincare_eq hx hx₀).symm.trans hret
  have hqz : 1 / μ ≤ √(b / μ) := by
    rw [hs]
    have h : 1 ≤ √(b * μ) := by
      linarith [sqrt_nonneg (b * μ), abs_nonneg ((k : ℝ) * μ)]
    exact div_le_div_of_nonneg_right h hμ.le
  have hmean := mean_cos_error hμ hz hp hkn hqz hx hx₀ hxT
  have h := trajectory_integral hx (show period ∈ Icc 0 period from ⟨period_pos.le, le_rfl⟩)
  rw [hxT, hx₀, show sin period = 0 from sin_two_pi, mul_zero, add_zero] at h
  have hsolve : a / μ - (k : ℝ) = -(1 / μ) *
      ((∫ t in (0 : ℝ)..period, cos (x t)) / period) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff period_pos.ne').mpr
    linarith
  rw [hsolve]
  have hexpr : -(1 / μ) * ((∫ t in (0 : ℝ)..period, cos (x t)) / period) +
      (1 / μ) * ((∫ t in (0 : ℝ)..period,
        cos (x₀ + (k : ℝ) * t + b / μ * sin t)) / period) =
        -(1 / μ) * (((∫ t in (0 : ℝ)..period, cos (x t)) -
      (∫ t in (0 : ℝ)..period, cos (x₀ + (k : ℝ) * t + b / μ * sin t))) / period) := by ring
  rw [hexpr, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hμ), abs_div, abs_of_pos period_pos]
  calc
    _ ≤ (1 / μ) * (200000 * (1 + (1 / μ) ^ 3) / (b / μ)) :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = _ := by field_simp

/-- The Bessel estimate with an explicit uniform error and no logarithmic loss. -/
theorem bessel_estimate_no_log {b μ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (hk : |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ)) (hb : 4 * μ ≤ b) :
    |phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (200000 + 200000 / μ ^ 3) ∧
    |phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (200000 + 200000 / μ ^ 3) := by
  have h₀ := return_estimate hμ hk hb (phaseBias_returns hμ b k 0)
  have hπ := return_estimate hμ hk hb (phaseBias_returns hμ b k π)
  constructor
  · simpa only [besselJ, zero_add, neg_mul, sub_neg_eq_add] using h₀
  · have he : (∫ t in (0 : ℝ)..period, cos (π + (k : ℝ) * t + b / μ * sin t)) =
        -(∫ t in (0 : ℝ)..period, cos ((k : ℝ) * t + b / μ * sin t)) := by
      rw [← integral_neg]
      apply integral_congr
      intro t _
      dsimp only
      rw [add_assoc, add_comm π, cos_add_pi]
    rw [he, neg_div, mul_neg, ← sub_eq_add_neg] at hπ
    simpa only [besselJ, neg_mul, sub_neg_eq_add] using hπ

/-- Theorem 2 of Klimenko and Romaskevich, with both signs in (8). -/
theorem bessel_estimate :
    ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
    ∀ (b μ : ℝ) (k : ℤ), 0 < μ → |(k : ℝ) * μ| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
      |phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) ∧
      |phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  refine ⟨1 / 2, 4, 200000, 200000, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro b μ k hμ hk hb
  have hb₀ : 0 < b := by linarith
  have hl : 0 ≤ log (b / μ) := log_nonneg (by
    have h := (le_div_iff₀ hμ).mpr hb
    linarith)
  have hcomp : (1 / b) * (200000 + 200000 / μ ^ 3) ≤
      (1 / b) * (200000 + 200000 / μ ^ 3 + 1 * log (b / μ)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by simpa using hl)) (by positivity)
  have ⟨h₀, hπ⟩ := bessel_estimate_no_log hμ hk hb
  exact ⟨h₀.trans hcomp, hπ.trans hcomp⟩

end Josephson

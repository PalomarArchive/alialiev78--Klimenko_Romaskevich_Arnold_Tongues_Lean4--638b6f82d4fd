module

public import Josephson.Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The exact rotation number of the autonomous Josephson equation. -/

@[expose] public section

open Filter Function Real Set intervalIntegral
open scoped Topology Interval

namespace Josephson

private theorem poincare_zeroForcing_equilibrium {a μ u : ℝ} (hu : cos u = -a) :
    poincare a 0 μ u = u := by
  have ht : IsTrajectory a 0 μ (fun _ ↦ u) := by
    intro t _
    change HasDerivWithinAt (fun _ ↦ u) (a / μ + 0 / μ * cos t + (1 / μ) * cos u)
      (Icc 0 period) t
    rw [hu, zero_div, zero_mul, add_zero, show a / μ + 1 / μ * (-a) = 0 by ring]
    exact (hasDerivAt_const t u).hasDerivWithinAt
  exact poincare_eq ht rfl

/-- When `|a| ≤ 1`, the zero-forcing equation has an equilibrium and its rotation number is zero. -/
theorem rotationNumber_zeroForcing_locked {a μ : ℝ} (hμ : 0 < μ) (ha : |a| ≤ 1) :
    rotationNumber a 0 μ = 0 := by
  let u := arccos (-a)
  have hu : cos u = -a := cos_arccos (by linarith [(abs_le.mp ha).2])
    (by linarith [(abs_le.mp ha).1])
  simpa only [Int.cast_zero] using (rotationNumber_eq_int_iff (a := a) (b := 0) hμ 0).2
    ⟨u, by simp [Returns, poincare_zeroForcing_equilibrium hu]⟩

/-- Reflecting the phase about π/2 reverses the bias in the autonomous equation. -/
theorem poincare_zeroForcing_reflection (a μ u : ℝ) :
    poincare (-a) 0 μ (π - u) = π - poincare a 0 μ u := by
  obtain ⟨x, hx, h₀⟩ := exists_trajectory a 0 μ u
  have ht : IsTrajectory (-a) 0 μ (fun t ↦ π - x t) := by
    intro t hmem
    change HasDerivWithinAt (fun t ↦ π - x t) ((-a) / μ + 0 / μ * cos t +
      (1 / μ) * cos (π - x t)) (Icc 0 period) t
    rw [cos_pi_sub]
    convert ((hasDerivAt_const t π).hasDerivWithinAt.sub (hx t hmem)) using 1
    ring
  have h₁ : (fun t ↦ π - x t) 0 = π - u := congrArg (π - ·) h₀
  rw [poincare_eq ht h₁, poincare_eq hx h₀]

theorem rotationNumber_zeroForcing_neg (a μ : ℝ) :
    rotationNumber (-a) 0 μ = -rotationNumber a 0 μ := by
  have hiter (n : ℕ) : (poincare (-a) 0 μ)^[n] π = π - (poincare a 0 μ)^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, poincare_zeroForcing_reflection]
  apply tendsto_nhds_unique (rotationNumber_tendsto (-a) 0 μ π)
  refine (rotationNumber_tendsto a 0 μ 0).neg.congr fun n ↦ ?_
  rw [hiter]
  ring

private theorem integral_halfturn_reciprocal {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ t in -(π / 2)..(π / 2), (A * cos (t / 2) ^ 2 + B * sin (t / 2) ^ 2)⁻¹) =
      (4 / (√A * √B)) * arctan (√B / √A) := by
  let s := √A
  let r := √B
  have hs : 0 < s := sqrt_pos.2 hA
  have hr : 0 < r := sqrt_pos.2 hB
  have hs2 : s ^ 2 = A := sq_sqrt hA.le
  have hr2 : r ^ 2 = B := sq_sqrt hB.le
  let F : ℝ → ℝ := fun t ↦ (2 / (s * r)) * arctan (r / s * tan (t / 2))
  let g : ℝ → ℝ := fun t ↦ (A * cos (t / 2) ^ 2 + B * sin (t / 2) ^ 2)⁻¹
  have hg : Continuous g := by
    apply Continuous.inv₀
    · fun_prop
    · intro t
      have hb : min A B * (cos (t / 2) ^ 2 + sin (t / 2) ^ 2) ≤
          A * cos (t / 2) ^ 2 + B * sin (t / 2) ^ 2 := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg _))
      rw [cos_sq_add_sin_sq, mul_one] at hb
      exact (lt_of_lt_of_le (lt_min hA hB) hb).ne'
  have hD (t : ℝ) (ht : t ∈ uIcc (-(π / 2)) (π / 2)) : HasDerivAt F (g t) t := by
    rw [uIcc_of_le (by linarith [pi_pos])] at ht
    have hcos : 0 < cos (t / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith only [ht.1, pi_pos], by linarith only [ht.2, pi_pos]⟩
    have hdt : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have htan := (hasDerivAt_tan hcos.ne').comp t hdt
    have h := (((hasDerivAt_arctan (r / s * tan (t / 2))).comp t
      (htan.const_mul (r / s))).const_mul (2 / (s * r)))
    convert h using 1
    · rfl
    · change (A * cos (t / 2) ^ 2 + B * sin (t / 2) ^ 2)⁻¹ = _
      have hden : (1 + (r / s * tan (t / 2)) ^ 2) * cos (t / 2) ^ 2 * A =
          A * cos (t / 2) ^ 2 + B * sin (t / 2) ^ 2 := by
        rw [mul_pow, div_pow, hs2, hr2, tan_eq_sin_div_cos, div_pow]
        field_simp [hA.ne', hcos.ne']
      have hcoef : A⁻¹ = (2 / (s * r)) * ((r / s) * (1 / 2)) := by
        rw [← hs2]
        field_simp [hs.ne', hr.ne']
      rw [← hden, mul_inv_rev, mul_inv_rev, hcoef]
      ring
  rw [integral_eq_sub_of_hasDerivAt hD (hg.intervalIntegrable _ _)]
  dsimp only [F]
  rw [show π / 2 / 2 = π / 4 by ring, show -(π / 2) / 2 = -(π / 4) by ring,
    tan_neg, tan_pi_div_four, mul_one, mul_neg, arctan_neg]
  dsimp only [s, r]
  ring_nf

private theorem autonomous_denom_pos {a : ℝ} (ha : 1 < a) (t : ℝ) :
    0 < a + cos t := by linarith only [ha, neg_one_le_cos t]

private theorem continuous_autonomous_inv {a : ℝ} (ha : 1 < a) :
    Continuous (fun t ↦ (a + cos t)⁻¹) :=
  (continuous_const.add continuous_cos).inv₀ fun t ↦ (autonomous_denom_pos ha t).ne'

private theorem integral_period_translate {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f period) (x : ℝ) :
    (∫ t in x..x + period, f t) = ∫ t in (0 : ℝ)..period, f t := by
  have h₁ := integral_add_adjacent_intervals (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
    (hf.intervalIntegrable x (x + period))
  have h₂ := integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 period)
    (hf.intervalIntegrable period (x + period))
  have h₃ := integral_comp_add_right (a := (0 : ℝ)) (b := x) f period
  rw [zero_add] at h₃
  have hf' : (fun t ↦ f (t + period)) = f := funext hp
  rw [hf'] at h₃
  linarith only [h₁, h₂, h₃]

private theorem integral_autonomous_inv_period {a : ℝ} (ha : 1 < a) :
    (∫ t in (0 : ℝ)..period, (a + cos t)⁻¹) = period / √(a ^ 2 - 1) := by
  let s := √(a + 1)
  let r := √(a - 1)
  have hA : 0 < a + 1 := by linarith
  have hB : 0 < a - 1 := sub_pos.mpr ha
  have hs : 0 < s := sqrt_pos.2 hA
  have hr : 0 < r := sqrt_pos.2 hB
  let g : ℝ → ℝ := fun t ↦ (a + cos t)⁻¹
  have hc := continuous_autonomous_inv ha
  have hp : Function.Periodic g period := by
    intro t
    simp [g, period, cos_add_two_pi]
  have hshift := integral_period_translate hc hp (-(π / 2))
  rw [show -(π / 2) + period = π / 2 + π by unfold period; ring] at hshift
  have hisplit := integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (-(π / 2)) (π / 2))
    (hc.intervalIntegrable (π / 2) (π / 2 + π))
  have his := integral_comp_add_right (a := -(π / 2)) (b := π / 2) g π
  rw [show -(π / 2) + π = π / 2 by ring] at his
  have h₁ :
      (∫ t in -(π / 2)..(π / 2), g t) = (4 / (s * r)) * arctan (r / s) := by
    rw [← integral_halfturn_reciprocal hA hB]
    refine integral_congr fun t _ ↦ ?_
    change (a + cos t)⁻¹ = ((a + 1) * cos (t / 2) ^ 2 + (a - 1) * sin (t / 2) ^ 2)⁻¹
    apply congrArg Inv.inv
    have heq := cos_two_mul' (x := t / 2)
    rw [show 2 * (t / 2) = t by ring] at heq
    linear_combination heq - a * (cos_sq_add_sin_sq (t / 2))
  have h₂ :
      (∫ t in -(π / 2)..(π / 2), g (t + π)) = (4 / (r * s)) * arctan (s / r) := by
    rw [← integral_halfturn_reciprocal hB hA]
    refine integral_congr fun t _ ↦ ?_
    change (a + cos (t + π))⁻¹ =
      ((a - 1) * cos (t / 2) ^ 2 + (a + 1) * sin (t / 2) ^ 2)⁻¹
    rw [cos_add_pi]
    apply congrArg Inv.inv
    have heq := cos_two_mul' (x := t / 2)
    rw [show 2 * (t / 2) = t by ring] at heq
    linear_combination -heq - a * (cos_sq_add_sin_sq (t / 2))
  change (∫ t in (0 : ℝ)..period, g t) = _
  rw [← hshift, ← hisplit, ← his, h₁, h₂, mul_comm r s,
    show s / r = (r / s)⁻¹ by rw [inv_div],
    arctan_inv_of_pos (div_pos hr hs)]
  have hsqrt : s * r = √(a ^ 2 - 1) := by
    dsimp [s, r]
    rw [← sqrt_mul hA.le]
    congr 1
    ring
  rw [hsqrt, period]
  ring

/-- With positive running bias, the time needed to make one turn is
`μ * period / √(a ^ 2 - 1)`. The corresponding clock semiconjugates the period map to a translation. -/
theorem rotationNumber_zeroForcing_pos {a μ : ℝ} (hμ : 0 < μ) (ha : 1 < a) :
    rotationNumber a 0 μ = √(a ^ 2 - 1) / μ := by
  let f : ℝ → ℝ := fun t ↦ μ * (a + cos t)⁻¹
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  let Δ := μ * period / √(a ^ 2 - 1)
  have hs : 0 < √(a ^ 2 - 1) := sqrt_pos.2 (by nlinarith only [ha])
  have hΔ : 0 < Δ := div_pos (mul_pos hμ period_pos) hs
  have hf : Continuous f := (continuous_autonomous_inv ha).const_mul μ
  have hdf (x : ℝ) : HasDerivAt F (f x) x :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hdf x).continuousAt
  have hperiod_f : Function.Periodic f period := by
    intro t
    simp [f, period, cos_add_two_pi]
  have hperiodInt : (∫ t in (0 : ℝ)..period, f t) = Δ := by
    unfold f Δ
    rw [intervalIntegral.integral_const_mul, integral_autonomous_inv_period ha, mul_div_assoc]
  have hperiod (x : ℝ) : F (x + period) = F x + Δ := by
    unfold F
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 x)
      (hf.intervalIntegrable x (x + period)), integral_period_translate hf hperiod_f, hperiodInt]
  have hmono : Monotone F := by
    intro x y hxy
    have hadd := integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (hf.intervalIntegrable x y)
    have hnon := integral_nonneg_of_forall (μ := MeasureTheory.volume) (f := f) hxy fun t ↦
      mul_nonneg hμ.le (inv_nonneg.mpr (autonomous_denom_pos ha t).le)
    change (F x + ∫ t in x..y, f t) = F y at hadd
    linarith only [hadd, hnon]
  have hadv (u : ℝ) : F (poincare a 0 μ u) = F u + period := by
    obtain ⟨x, hx, hx₀⟩ := exists_trajectory a 0 μ u
    have hder (t : ℝ) (ht : t ∈ Ioo 0 period) : HasDerivAt (fun t ↦ F (x t)) 1 t := by
      have hd := (hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      convert (hdf (x t)).comp t hd using 1
      · rfl
      · unfold f
        simp only [zero_div, zero_mul, add_zero]
        field_simp [hμ.ne', (autonomous_denom_pos ha (x t)).ne']
    have he := integral_eq_sub_of_hasDerivAt_of_le period_pos.le
      (hFc.comp_continuousOn hx.continuousOn) hder (intervalIntegrable_const (c := (1 : ℝ)))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      Function.comp_apply] at he
    rw [poincare_eq hx hx₀, ← hx₀]
    linarith only [he]
  let clock : CircleDeg1Lift :=
    { toFun := fun x ↦ F (period * x) / Δ
      monotone' := fun _ _ hxy ↦ div_le_div_of_nonneg_right
        (hmono (mul_le_mul_of_nonneg_left hxy period_pos.le)) hΔ.le
      map_add_one' := fun x ↦ by
        rw [mul_add, mul_one, hperiod, add_div, div_self hΔ.ne'] }
  let translation := CircleDeg1Lift.translate (Multiplicative.ofAdd (period / Δ))
  have hsc : Function.Semiconj clock (unitLift a 0 μ) (translation : CircleDeg1Lift) := by
    intro x
    change F (period * (poincare a 0 μ (period * x) / period)) / Δ =
      period / Δ + F (period * x) / Δ
    rw [mul_div_cancel₀ _ period_pos.ne', hadv, add_div, add_comm]
  rw [rotationNumber_eq_translationNumber, CircleDeg1Lift.translationNumber_eq_of_semiconj hsc]
  change (translation : CircleDeg1Lift).translationNumber = _
  dsimp only [translation]
  rw [CircleDeg1Lift.translationNumber_translate]
  unfold Δ
  field_simp [hμ.ne', hs.ne', period_pos.ne']

theorem rotationNumber_zeroForcing_neg_bias {a μ : ℝ} (hμ : 0 < μ) (ha : a < -1) :
    rotationNumber a 0 μ = -(√(a ^ 2 - 1) / μ) := by
  have h := rotationNumber_zeroForcing_pos (a := -a) hμ (by linarith only [ha])
  rw [rotationNumber_zeroForcing_neg, neg_sq] at h
  linarith only [h]

/-- Exact running and locked regimes of the zero-forcing rotation number. -/
theorem rotationNumber_zeroForcing (a : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    rotationNumber a 0 μ =
      if 1 < a then √(a ^ 2 - 1) / μ else
        if a < -1 then -(√(a ^ 2 - 1) / μ) else 0 := by
  split_ifs with hp hn
  · exact rotationNumber_zeroForcing_pos hμ hp
  · exact rotationNumber_zeroForcing_neg_bias hμ hn
  · exact rotationNumber_zeroForcing_locked hμ (abs_le.2 ⟨le_of_not_gt hn, le_of_not_gt hp⟩)

private theorem autonomous_root_pos {a : ℝ} (h : |a| > 1) : 0 < √(a ^ 2 - 1) := by
  have hsq : 1 < a ^ 2 := by nlinarith only [h, sq_abs a]
  exact sqrt_pos.2 (sub_pos.mpr hsq)

/-- The zero rotation level at zero forcing is the closed interval from -1 to 1. -/
theorem zeroForcing_rotation_zero_iff {a μ : ℝ} (hμ : 0 < μ) :
    rotationNumber a 0 μ = 0 ↔ |a| ≤ 1 := by
  refine ⟨?_, rotationNumber_zeroForcing_locked hμ⟩
  intro h
  by_contra! ha
  have hs := autonomous_root_pos ha
  rcases lt_abs.1 ha with hpos | hneg
  · rw [rotationNumber_zeroForcing_pos hμ hpos] at h
    exact (div_pos hs hμ).ne' h
  · rw [rotationNumber_zeroForcing_neg_bias hμ (by linarith only [hneg])] at h
    exact (neg_ne_zero.mpr (div_pos hs hμ).ne') h

private theorem zeroForcing_positive_level_iff {a μ k : ℝ} (hμ : 0 < μ) (hk : 0 < k) :
    rotationNumber a 0 μ = k ↔ a = √(1 + (k * μ) ^ 2) := by
  have hkμ : 0 < k * μ := mul_pos hk hμ
  have hr : 1 < √(1 + (k * μ) ^ 2) :=
    (lt_sqrt (by norm_num)).2 (by nlinarith only [sq_pos_of_pos hkμ])
  have hs : (√(1 + (k * μ) ^ 2)) ^ 2 = 1 + (k * μ) ^ 2 := sq_sqrt (by positivity)
  constructor
  · intro heq
    have ha : 1 < a := by
      by_contra! ha
      by_cases hn : a < -1
      · rw [rotationNumber_zeroForcing_neg_bias hμ hn] at heq
        linarith only [heq, hk, div_nonneg (sqrt_nonneg (a ^ 2 - 1)) hμ.le]
      · rw [rotationNumber_zeroForcing_locked hμ (abs_le.2 ⟨le_of_not_gt hn, ha⟩)] at heq
        linarith only [heq, hk]
    rw [rotationNumber_zeroForcing_pos hμ ha] at heq
    have he := (div_eq_iff hμ.ne').1 heq
    have hsq : a ^ 2 - 1 = (k * μ) ^ 2 := by
      rw [← he, sq_sqrt (by nlinarith only [ha])]
    calc
      a = √(a ^ 2) := (sqrt_sq (by linarith only [ha])).symm
      _ = _ := congrArg sqrt (by linarith only [hsq])
  · rintro rfl
    rw [rotationNumber_zeroForcing_pos hμ hr, hs,
      show 1 + (k * μ) ^ 2 - 1 = (k * μ) ^ 2 by ring,
      sqrt_sq hkμ.le, mul_div_cancel_right₀ _ hμ.ne']

/-- The unique zero-forcing intercept of every nonzero integer rotation level. -/
theorem zeroForcing_rotation_int_iff {a μ : ℝ} (hμ : 0 < μ) {k : ℤ} (hk : k ≠ 0) :
    rotationNumber a 0 μ = (k : ℝ) ↔
      a = if 0 < k then √(1 + ((k : ℝ) * μ) ^ 2) else -√(1 + ((k : ℝ) * μ) ^ 2) := by
  split_ifs with hp
  · exact zeroForcing_positive_level_iff hμ (by exact_mod_cast hp)
  · have hkn : k < 0 := lt_of_le_of_ne (le_of_not_gt hp) hk
    have hk' : 0 < -(k : ℝ) := by exact_mod_cast neg_pos.mpr hkn
    have h := zeroForcing_positive_level_iff (a := -a) hμ hk'
    rw [rotationNumber_zeroForcing_neg,
      show (-(k : ℝ) * μ) ^ 2 = ((k : ℝ) * μ) ^ 2 by ring] at h
    simpa [neg_eq_iff_eq_neg] using h

/-- At zero forcing, the zero-rotation return bias is the value that makes the given phase an equilibrium. -/
theorem phaseBias_zeroForcing_zero {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    phaseBias 0 μ 0 u = -cos u := by
  apply (poincare_bias_strictMono hμ 0 u).injective
  have h := phaseBias_returns hμ 0 0 u
  have h' : poincare (phaseBias 0 μ 0 u) 0 μ u = u := by simpa [Returns] using h
  change poincare (phaseBias 0 μ 0 u) 0 μ u = poincare (-cos u) 0 μ u
  rw [h', poincare_zeroForcing_equilibrium (by simp : cos u = -(-cos u))]

theorem phaseBias_zeroForcing_nonzero {μ : ℝ} (hμ : 0 < μ) {k : ℤ} (hk : k ≠ 0) (u : ℝ) :
    phaseBias 0 μ k u =
      if 0 < k then √(1 + ((k : ℝ) * μ) ^ 2) else -√(1 + ((k : ℝ) * μ) ^ 2) :=
  (zeroForcing_rotation_int_iff hμ hk).mp ((rotationNumber_eq_int_iff hμ k).mpr
    ⟨u, phaseBias_returns hμ 0 k u⟩)

end Josephson

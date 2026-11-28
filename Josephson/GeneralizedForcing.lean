module

public import Josephson.Flow
public import Josephson.Oscillation
import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Periodic response laws

The first rotation-number estimate extends to bounded Lipschitz response laws
with zero mean when the time forcing is cosine. The primitive of the response,
rather than a sine explicitly, supplies the amplitude in integration by parts.
-/

@[expose] public section

open Real Filter Function Set intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

noncomputable def forcedRhs (f g : ℝ → ℝ) (a b μ t x : ℝ) : ℝ :=
  a / μ + b / μ * g t + (1 / μ) * f x

theorem forcedRhs_lipschitz {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (g : ℝ → ℝ) (a b μ t : ℝ) :
    LipschitzWith (⟨|1 / μ|, abs_nonneg _⟩ * L) (forcedRhs f g a b μ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show forcedRhs f g a b μ t x - forcedRhs f g a b μ t y =
    (1 / μ) * (f x - f y) by unfold forcedRhs; ring, abs_mul]
  change _ ≤ (|1 / μ| * (L : ℝ)) * |x - y|
  rw [mul_assoc]
  have h := hf.dist_le_mul x y
  simp only [Real.dist_eq] at h
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem exists_forcedTrajectory {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ x₀ : ℝ) :
    ∃ x : ℝ → ℝ, IsForcedTrajectory f g a b μ x ∧ x 0 = x₀ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  have hN : 0 ≤ N := (abs_nonneg _).trans (hgN 0)
  let Q : ℝ≥0 := ⟨|1 / μ|, abs_nonneg _⟩ * L
  let B : ℝ≥0 := ⟨|a / μ| + |b / μ| * N + |1 / μ| * M, by positivity⟩
  let T : ℝ≥0 := ⟨period, period_pos.le⟩
  let t₀ : Icc (0 : ℝ) period := ⟨0, ⟨le_rfl, period_pos.le⟩⟩
  have hPL : IsPicardLindelof (forcedRhs f g a b μ) t₀ x₀ (B * T) 0 B Q := by
    constructor
    · exact fun t _ ↦ (forcedRhs_lipschitz hf g a b μ t).lipschitzOnWith
    · intro y _
      exact ((continuous_const.add (continuous_const.mul hg)).add continuous_const).continuousOn
    · intro t _ y _
      rw [Real.norm_eq_abs]
      change |a / μ + b / μ * g t + (1 / μ) * f y| ≤ _
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
      · rw [abs_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hgN t) (abs_nonneg _)) _
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hfM y) (abs_nonneg _)
    · change _ * max (period - 0) (0 - 0) ≤ _ * period - 0
      simp [max_eq_left period_pos.le]
  obtain ⟨x, h₀, hx⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x, hx, h₀⟩

theorem IsForcedTrajectory.continuousOn {f g : ℝ → ℝ} {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsForcedTrajectory f g a b μ x) : ContinuousOn x (Icc 0 period) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

theorem IsForcedTrajectory.rightDeriv {f g : ℝ → ℝ} {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsForcedTrajectory f g a b μ x) {t : ℝ} (ht : t ∈ Ico 0 period) :
    HasDerivWithinAt x (forcedRhs f g a b μ t (x t)) (Ici t) t :=
  (hx t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

theorem forcedTrajectory_unique {f g : ℝ → ℝ} {L : ℝ≥0} {a b μ : ℝ} {x y : ℝ → ℝ}
    (hf : LipschitzWith L f) (hx : IsForcedTrajectory f g a b μ x)
    (hy : IsForcedTrajectory f g a b μ y) (h₀ : x 0 = y 0) : EqOn x y (Icc 0 period) :=
  ODE_solution_unique (forcedRhs_lipschitz hf g a b μ) hx.continuousOn
    (fun _ ht ↦ hx.rightDeriv ht) hy.continuousOn (fun _ ht ↦ hy.rightDeriv ht) h₀

theorem forcedPoincare_eq {f g : ℝ → ℝ} {L : ℝ≥0} {a b μ x₀ : ℝ} {x : ℝ → ℝ}
    (hf : LipschitzWith L f) (hx : IsForcedTrajectory f g a b μ x)
    (h₀ : x 0 = x₀) : forcedPoincare f g a b μ x₀ = x period := by
  unfold forcedPoincare
  have hset : {y : ℝ | ∃ u, IsForcedTrajectory f g a b μ u ∧ u 0 = x₀ ∧ u period = y} =
      {x period} := by
    ext y
    constructor
    · rintro ⟨u, hu, hux, rfl⟩
      exact forcedTrajectory_unique hf hu hx (hux.trans h₀.symm) ⟨period_pos.le, le_rfl⟩
    · intro hy
      exact ⟨x, hx, h₀, (mem_singleton_iff.mp hy).symm⟩
  rw [hset, csInf_singleton]

theorem forcedPoincare_add_period {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ x₀ : ℝ) :
    forcedPoincare f g a b μ (x₀ + period) = forcedPoincare f g a b μ x₀ + period := by
  obtain ⟨x, hx, h₀⟩ := exists_forcedTrajectory hf hg hfM hgN a b μ x₀
  have hy : IsForcedTrajectory f g a b μ (fun t ↦ x t + period) := by
    intro t ht
    simpa only [hfper (x t)] using (hx t ht).add_const period
  rw [forcedPoincare_eq hf hy (congrArg (· + period) h₀), forcedPoincare_eq hf hx h₀]

theorem forcedPoincare_strictMono {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ : ℝ) :
    StrictMono (forcedPoincare f g a b μ) := by
  intro x₀ y₀ hxy
  obtain ⟨x, hx, hx₀⟩ := exists_forcedTrajectory hf hg hfM hgN a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_forcedTrajectory hf hg hfM hgN a b μ y₀
  rw [forcedPoincare_eq hf hx hx₀, forcedPoincare_eq hf hy hy₀]
  by_contra! h
  have h₀ : x 0 - y 0 < 0 := by linarith
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc period_pos.le
    (hx.continuousOn.sub hy.continuousOn) (show (0 : ℝ) ∈ Icc (x 0 - y 0)
      (x period - y period) from ⟨h₀.le, sub_nonneg.mpr h⟩)
  have hleft {u : ℝ → ℝ} (hu : IsForcedTrajectory f g a b μ u) (t : ℝ) (ht : t ∈ Ioc 0 s) :
      HasDerivWithinAt u (forcedRhs f g a b μ t (u t)) (Iic t) t :=
    (hu t ⟨ht.1.le, ht.2.trans hs.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hs.2⟩)
  have heq : EqOn x y (Icc 0 s) := ODE_solution_unique_of_mem_Icc_left
    (s := fun _ ↦ univ) (fun t _ ↦ (forcedRhs_lipschitz hf g a b μ t).lipschitzOnWith)
    (hx.continuousOn.mono (Icc_subset_Icc_right hs.2)) (hleft hx) (fun _ _ ↦ trivial)
    (hy.continuousOn.mono (Icc_subset_Icc_right hs.2)) (hleft hy) (fun _ _ ↦ trivial)
    (sub_eq_zero.mp hst)
  exact (ne_of_lt h₀) (sub_eq_zero.mpr (heq ⟨le_rfl, hs.1⟩))

noncomputable def forcedUnitLift {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ : ℝ) : CircleDeg1Lift where
  toFun t := forcedPoincare f g a b μ (period * t) / period
  monotone' := fun x y h ↦ div_le_div_of_nonneg_right
    ((forcedPoincare_strictMono hf hg hfM hgN a b μ).monotone
      (mul_le_mul_of_nonneg_left h period_pos.le)) period_pos.le
  map_add_one' t := by
    rw [mul_add, mul_one, forcedPoincare_add_period hf hfper hg hfM hgN,
      add_div, div_self period_pos.ne']

private theorem forcedUnitLift_pow {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ x : ℝ) (n : ℕ) :
    (forcedUnitLift hf hfper hg hfM hgN a b μ ^ n) (x / period) =
      ((forcedPoincare f g a b μ)^[n]) x / period := by
  rw [CircleDeg1Lift.coe_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    change forcedPoincare f g a b μ (period * (((forcedPoincare f g a b μ)^[n]) x / period)) /
      period = _
    rw [mul_div_cancel₀ _ period_pos.ne']

private theorem forcedUnitLift_limit {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ x : ℝ) :
    Tendsto (fun n : ℕ ↦ (((forcedPoincare f g a b μ)^[n]) x - x) / (period * n)) atTop
      (𝓝 ((forcedUnitLift hf hfper hg hfM hgN a b μ).translationNumber)) := by
  refine ((forcedUnitLift hf hfper hg hfM hgN a b μ).tendsto_translationNumber
    (x / period)).congr fun n ↦ ?_
  rw [forcedUnitLift_pow, ← sub_div, div_div]

theorem forcedRotationNumber_eq_translationNumber {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ : ℝ) :
    forcedRotationNumber f g a b μ = (forcedUnitLift hf hfper hg hfM hgN a b μ).translationNumber := by
  unfold forcedRotationNumber
  exact (by simpa only [sub_zero] using forcedUnitLift_limit hf hfper hg hfM hgN a b μ 0 :
    Tendsto _ atTop (𝓝 ((forcedUnitLift hf hfper hg hfM hgN a b μ).translationNumber))).limUnder_eq

/-- For a periodic Lipschitz response, the defining rotation limit exists from every phase. -/
theorem forcedRotationNumber_tendsto {f g : ℝ → ℝ} {L : ℝ≥0} {M N : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N) (a b μ x : ℝ) :
    Tendsto (fun n : ℕ ↦ (((forcedPoincare f g a b μ)^[n]) x - x) / (period * n)) atTop
      (𝓝 (forcedRotationNumber f g a b μ)) := by
  rw [forcedRotationNumber_eq_translationNumber hf hfper hg hfM hgN]
  exact forcedUnitLift_limit hf hfper hg hfM hgN a b μ x

theorem forcedRotationNumber_close {f g : ℝ → ℝ} {L : ℝ≥0} {M N a b μ α ε : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period) (hg : Continuous g)
    (hfM : ∀ x, |f x| ≤ M) (hgN : ∀ t, |g t| ≤ N)
    (h : ∀ x, |forcedPoincare f g a b μ x - x - α * period| ≤ ε * period) :
    |α - forcedRotationNumber f g a b μ| ≤ ε := by
  rw [forcedRotationNumber_eq_translationNumber hf hfper hg hfM hgN, abs_le]
  let F := forcedUnitLift hf hfper hg hfM hgN a b μ
  have upper : F.translationNumber ≤ α + ε :=
    F.translationNumber_le_of_le_add fun x ↦ by
      change forcedPoincare f g a b μ (period * x) / period ≤ x + (α + ε)
      rw [div_le_iff₀ period_pos]
      linarith only [(abs_le.mp (h (period * x))).2,
        show (x + (α + ε)) * period = period * x + α * period + ε * period by ring]
  have lower : α - ε ≤ F.translationNumber :=
    F.le_translationNumber_of_add_le fun x ↦ by
      change x + (α - ε) ≤ forcedPoincare f g a b μ (period * x) / period
      rw [le_div_iff₀ period_pos]
      linarith only [(abs_le.mp (h (period * x))).1,
        show (x + (α - ε)) * period = period * x + α * period - ε * period by ring]
  change -ε ≤ α - F.translationNumber ∧ α - F.translationNumber ≤ ε
  constructor <;> linarith

theorem forcedTrajectory_displacement {f g : ℝ → ℝ} {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsForcedTrajectory f g a b μ x) (hf : Continuous f) (hg : Continuous g)
    (hzero : (∫ t in (0 : ℝ)..period, g t) = 0) :
    x period - x 0 - (a / μ) * period =
      (1 / μ) * (∫ t in (0 : ℝ)..period, f (x t)) := by
  have hf' : ContinuousOn (fun t ↦ f (x t)) (Icc 0 period) :=
    hf.comp_continuousOn hx.continuousOn
  have hi : IntervalIntegrable (fun t ↦ f (x t)) MeasureTheory.volume 0 period :=
    hf'.intervalIntegrable_of_Icc period_pos.le
  have hc : IntervalIntegrable (fun _ : ℝ ↦ a / μ) MeasureTheory.volume 0 period :=
    continuous_const.intervalIntegrable _ _
  have hg' : IntervalIntegrable (fun t ↦ b / μ * g t) MeasureTheory.volume 0 period :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hr := integral_eq_sub_of_hasDerivAt_of_le period_pos.le hx.continuousOn
    (f' := fun t ↦ a / μ + b / μ * g t + (1 / μ) * f (x t))
    (fun t ht ↦ (hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hc.add hg').add (hi.const_mul _))
  rw [integral_add (hc.add hg') (hi.const_mul _), integral_add hc hg',
    integral_const_mul, integral_const_mul, hzero, mul_zero, add_zero, integral_const] at hr
  simp only [sub_zero, smul_eq_mul, mul_comm period] at hr
  linarith

noncomputable def responsePrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, f x

theorem responsePrimitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (y : ℝ) :
    HasDerivAt (responsePrimitive f) (f y) y :=
  integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The primitive of a continuous, periodic, mean-zero function is periodic. -/
theorem responsePrimitive_periodic {f : ℝ → ℝ} (hf : Continuous f)
    (hfper : Periodic f period) (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0) :
    Periodic (responsePrimitive f) period := by
  intro y
  have h := integral_comp_add_right (a := 0) (b := y) f period
  have hf' (x : ℝ) : f (x + period) = f x := hfper x
  simp only [hf', zero_add] at h
  unfold responsePrimitive
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 period)
    (hf.intervalIntegrable period (y + period)), hfzero, zero_add]
  exact h.symm

theorem abs_responsePrimitive_le {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (hfper : Periodic f period) (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0)
    (hfM : ∀ x, |f x| ≤ M) (y : ℝ) :
    |responsePrimitive f y| ≤ period * M := by
  let n : ℤ := ⌊y / period⌋
  let r := y - (n : ℝ) * period
  have hr₀ : 0 ≤ r := Int.sub_floor_div_mul_nonneg y period_pos
  have hr₁ : r < period := Int.sub_floor_div_mul_lt y period_pos
  have h := ((responsePrimitive_periodic hf hfper hfzero).int_mul n) r
  change responsePrimitive f (r + (n : ℝ) * period) = responsePrimitive f r at h
  rw [show r + (n : ℝ) * period = y by dsimp [r]; ring] at h
  rw [h, responsePrimitive, ← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
    (f := f) (C := M) (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hfM x)
  rw [sub_zero, abs_of_nonneg hr₀] at hi
  exact hi.trans (by
    rw [mul_comm period]
    exact mul_le_mul_of_nonneg_left hr₁.le ((abs_nonneg _).trans (hfM 0)))

private theorem response_cos_primitive_bound {f : ℝ → ℝ} {M a b μ : ℝ} {x : ℝ → ℝ}
    (hf : Continuous f) (hfper : Periodic f period) (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0)
    (hfM : ∀ x, |f x| ≤ M) (hM : 0 < M) (hx : IsForcedTrajectory f cos a b μ x)
    (hμ : 0 < μ) (hz : 4 ≤ b / μ) (hp : |a / μ| ≤ √(b / μ))
    {T : ℝ} (hT : T ∈ Icc 0 period) :
    |∫ t in (0 : ℝ)..T, f (x t)| ≤
      (period * M) * (100 / √(b / μ) + (24 / (b / μ)) * log (b / μ) * (M / μ)) := by
  let A := period * M
  have hA : 0 < A := mul_pos period_pos hM
  let F : ℝ → ℝ := fun t ↦ responsePrimitive f (x t) / A
  let V : ℝ → ℝ := fun t ↦ f (x t) / A
  let u : ℝ → ℝ := fun t ↦ (1 / μ) * f (x t)
  have hsub : Icc 0 T ⊆ Icc 0 period := Icc_subset_Icc_right hT.2
  have hc : ContinuousOn (fun t ↦ f (x t)) (Icc 0 T) :=
    hf.comp_continuousOn (hx.continuousOn.mono hsub)
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt F ((phaseSlope (a / μ) (b / μ) t + u t) * V t) (Icc 0 T) t := by
    have hd := (((responsePrimitive_deriv hf (x t)).comp_hasDerivWithinAt t
      ((hx t (hsub ht)).mono hsub)).div_const A)
    convert hd using 1
    · rfl
    · unfold phaseSlope u V
      ring
  have hFb (t : ℝ) (_ : t ∈ Icc 0 T) : |F t| ≤ 1 := by
    rw [show F t = responsePrimitive f (x t) / A from rfl, abs_div, abs_of_pos hA,
      div_le_iff₀ hA, one_mul]
    exact abs_responsePrimitive_le hf hfper hfzero hfM (x t)
  have hVb (t : ℝ) (_ : t ∈ Icc 0 T) : |V t| ≤ 1 := by
    rw [show V t = f (x t) / A from rfl, abs_div, abs_of_pos hA, div_le_iff₀ hA, one_mul]
    exact (hfM _).trans (by
      unfold A
      have h : 1 ≤ period := by linarith [four_lt_period]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h hM.le)
  have h := weighted_oscillation hz hp hT (M := 1) (U := M / μ) (by norm_num)
    (by positivity) (F := F) (f := V) (g := fun _ ↦ 1)
    (g' := fun _ ↦ 0) (u := u)
    hF (fun t _ ↦ hasDerivWithinAt_const t _ 1) (hc.div_const _)
    continuousOn_const (continuousOn_const.mul hc) hFb hVb
    (by simp) (fun t _ ↦ by
      unfold u
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
      exact (mul_le_mul_of_nonneg_left (hfM (x t)) (one_div_pos.mpr hμ).le).trans_eq (by ring))
  simp only [mul_one, one_mul, mul_zero, zero_mul, integral_zero, add_zero] at h
  change |∫ t in (0 : ℝ)..T, f (x t) / A| ≤ _ at h
  rw [integral_div, abs_div, abs_of_pos hA] at h
  exact (div_le_iff₀ hA).mp h |>.trans_eq (by unfold A; ring)

theorem forcing_sqrt_general {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    √(b / μ) = √(b * μ) / μ := by
  rw [show b / μ = (b * μ) / μ ^ 2 by field_simp,
    sqrt_div (by positivity), sqrt_sq hμ.le]

/-- Theorem 3 of Klimenko and Romaskevich for sinusoidal time forcing.
The response can be any periodic, mean-zero, globally Lipschitz function.
The constants depend only on its uniform bound, not its Lipschitz constant. -/
theorem generalized_cos_rotation_estimate {f : ℝ → ℝ} {L : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith L f) (hfper : Periodic f period)
    (hfzero : (∫ t in (0 : ℝ)..period, f t) = 0)
    (hfM : ∀ x, |f x| ≤ M) (hM : 0 < M)
    {a b μ : ℝ} (hμ : 0 < μ) (ha : |a| ≤ √(b * μ)) (hb : 4 * μ ≤ b) :
    |a / μ - forcedRotationNumber f cos a b μ| ≤
      100 * M / √(b * μ) + (24 * M ^ 2) / (b * μ) * log (b / μ) := by
  have hb' : 0 < b := by linarith
  have hz : 4 ≤ b / μ := (le_div_iff₀ hμ).mpr hb
  have hp : |a / μ| ≤ √(b / μ) := by
    rw [forcing_sqrt_general hb' hμ, abs_div, abs_of_pos hμ]
    exact div_le_div_of_nonneg_right ha hμ.le
  apply forcedRotationNumber_close hf hfper continuous_cos hfM abs_cos_le_one
  intro x₀
  obtain ⟨x, hx, h₀⟩ := exists_forcedTrajectory hf continuous_cos hfM abs_cos_le_one a b μ x₀
  rw [forcedPoincare_eq hf hx h₀, ← h₀,
    forcedTrajectory_displacement hx hf.continuous continuous_cos (by simp [integral_cos, period])]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
  have est := response_cos_primitive_bound hf.continuous hfper hfzero hfM hM hx hμ hz hp
    (show period ∈ Icc 0 period from ⟨period_pos.le, le_rfl⟩)
  refine (mul_le_mul_of_nonneg_left est (one_div_pos.mpr hμ).le).trans_eq ?_
  rw [forcing_sqrt_general hb' hμ]
  field_simp

/-- The parametric rotation number above specializes to that of the Josephson equation. -/
theorem forcedRotationNumber_cos_cos (a b μ : ℝ) :
    forcedRotationNumber cos cos a b μ = rotationNumber a b μ := rfl

end Josephson

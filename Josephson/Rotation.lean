module

public import Josephson.Flow
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Tactic

/-! Comparison of the normalized real lift with rigid rotations. -/

@[expose] public section

open Function Filter Real Set
open scoped Topology

namespace Josephson

noncomputable def unitLift (a b μ : ℝ) : CircleDeg1Lift where
  toFun t := poincare a b μ (period * t) / period
  monotone' := fun x y h ↦ div_le_div_of_nonneg_right
    ((poincare_strictMono a b μ).monotone (mul_le_mul_of_nonneg_left h period_pos.le))
    period_pos.le
  map_add_one' t := by
    rw [mul_add, mul_one, poincare_add_period, add_div, div_self period_pos.ne']

theorem unitLift_apply (a b μ x : ℝ) :
    unitLift a b μ x = poincare a b μ (period * x) / period := rfl

private theorem unitLift_pow (a b μ x : ℝ) (n : ℕ) :
    ((unitLift a b μ) ^ n) (x / period) = ((poincare a b μ)^[n]) x / period := by
  rw [CircleDeg1Lift.coe_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, unitLift_apply,
      mul_div_cancel₀ _ period_pos.ne']

private theorem unitLift_limit (a b μ x : ℝ) :
    Tendsto (fun n : ℕ ↦ (((poincare a b μ)^[n]) x - x) / (period * n)) atTop
      (𝓝 ((unitLift a b μ).translationNumber)) := by
  refine ((unitLift a b μ).tendsto_translationNumber (x / period)).congr fun n ↦ ?_
  rw [unitLift_pow, ← sub_div, div_div]

theorem rotationNumber_eq_translationNumber (a b μ : ℝ) :
    rotationNumber a b μ = (unitLift a b μ).translationNumber := by
  unfold rotationNumber
  exact (by simpa only [sub_zero] using unitLift_limit a b μ 0 :
    Tendsto _ atTop (𝓝 ((unitLift a b μ).translationNumber))).limUnder_eq

/-- The rotation number is the limit of displacement per turn from any initial phase. -/
theorem rotationNumber_tendsto (a b μ x : ℝ) :
    Tendsto (fun n : ℕ ↦ (((poincare a b μ)^[n]) x - x) / (period * n)) atTop
      (𝓝 (rotationNumber a b μ)) := by
  rw [rotationNumber_eq_translationNumber]
  exact unitLift_limit a b μ x

theorem rotationNumber_close {a b μ α ε : ℝ}
    (h : ∀ x, |poincare a b μ x - x - α * period| ≤ ε * period) :
    |α - rotationNumber a b μ| ≤ ε := by
  rw [rotationNumber_eq_translationNumber, abs_le]
  have upper : (unitLift a b μ).translationNumber ≤ α + ε :=
    (unitLift a b μ).translationNumber_le_of_le_add fun x ↦ by
      rw [unitLift_apply, div_le_iff₀ period_pos]
      linarith only [(abs_le.mp (h (period * x))).2,
        show (x + (α + ε)) * period = period * x + α * period + ε * period by ring]
  have lower : α - ε ≤ (unitLift a b μ).translationNumber :=
    (unitLift a b μ).le_translationNumber_of_add_le fun x ↦ by
      rw [unitLift_apply, le_div_iff₀ period_pos]
      linarith only [(abs_le.mp (h (period * x))).1,
        show (x + (α - ε)) * period = period * x + α * period - ε * period by ring]
  constructor <;> linarith

theorem rotationNumber_eq_int_iff {a b μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    rotationNumber a b μ = (k : ℝ) ↔ ∃ x₀, Returns b μ k x₀ a := by
  rw [rotationNumber_eq_translationNumber, (unitLift a b μ).translationNumber_eq_int_iff
    (by
      change Continuous (fun t ↦ poincare a b μ (period * t) / period)
      exact ((continuous_poincare_phase hμ a b).comp
        (continuous_const.mul continuous_id)).div_const _)]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨period * x, ?_⟩
    rw [unitLift_apply, div_eq_iff period_pos.ne'] at hx
    unfold Returns
    rw [hx]
    ring
  · rintro ⟨x, hx⟩
    refine ⟨x / period, ?_⟩
    rw [unitLift_apply, mul_div_cancel₀ _ period_pos.ne', show poincare a b μ x =
      x + period * (k : ℝ) from hx, add_div]
    field_simp [period_pos.ne']

end Josephson

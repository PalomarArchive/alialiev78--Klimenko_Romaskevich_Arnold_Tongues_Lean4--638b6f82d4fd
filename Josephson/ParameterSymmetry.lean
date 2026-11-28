module

public import Josephson.Rotation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Symmetries under changes of sign of the forcing amplitude and the bias. -/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace Josephson

private theorem symmetry_rhs_lipschitz (a b μ t : ℝ) :
    LipschitzWith ⟨|1 / μ|, abs_nonneg _⟩ (rhs a b μ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show rhs a b μ t x - rhs a b μ t y = (1 / μ) * (cos x - cos y) by
    unfold rhs; ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (abs_nonneg _)

private theorem trajectories_agree_from {a b μ l r : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t ∈ Icc l r, HasDerivWithinAt x (rhs a b μ t (x t)) (Icc l r) t)
    (hy : ∀ t ∈ Icc l r, HasDerivWithinAt y (rhs a b μ t (y t)) (Icc l r) t)
    (hl : x l = y l) : EqOn x y (Icc l r) :=
  ODE_solution_unique (symmetry_rhs_lipschitz a b μ)
    (fun t ht ↦ (hx t ht).continuousWithinAt)
    (fun t ht ↦ (hx t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht ↦ (hy t ht).continuousWithinAt)
    (fun t ht ↦ (hy t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) hl

private noncomputable def trajectoryPath (a b μ u : ℝ) : ℝ → ℝ :=
  Classical.choose (exists_trajectory a b μ u)

private theorem trajectoryPath_spec (a b μ u : ℝ) :
    IsTrajectory a b μ (trajectoryPath a b μ u) ∧ trajectoryPath a b μ u 0 = u :=
  Classical.choose_spec (exists_trajectory a b μ u)

private noncomputable def halfReturn (a b μ u : ℝ) : ℝ :=
  trajectoryPath a b μ u π

private theorem pi_le_period : π ≤ period := by unfold period; linarith [pi_pos]

private theorem halfReturn_add_period (a b μ u : ℝ) :
    halfReturn a b μ (u + period) = halfReturn a b μ u + period := by
  obtain ⟨hx, hx₀⟩ := trajectoryPath_spec a b μ u
  obtain ⟨hy, hy₀⟩ := trajectoryPath_spec a b μ (u + period)
  have hw : IsTrajectory a b μ (fun t ↦ trajectoryPath a b μ u t + period) := by
    intro t ht
    simpa only [period, cos_add_two_pi] using (hx t ht).add_const period
  exact trajectory_unique hy hw (hy₀.trans (congrArg (· + period) hx₀).symm)
    ⟨pi_pos.le, pi_le_period⟩

private theorem halfReturn_strictMono (a b μ : ℝ) : StrictMono (halfReturn a b μ) := by
  intro u v huv
  let x := trajectoryPath a b μ u
  let y := trajectoryPath a b μ v
  obtain ⟨hx, hx₀⟩ := trajectoryPath_spec a b μ u
  obtain ⟨hy, hy₀⟩ := trajectoryPath_spec a b μ v
  change x π < y π
  by_contra! h
  have h₀ : x 0 - y 0 < 0 := by
    change trajectoryPath a b μ u 0 - trajectoryPath a b μ v 0 < 0
    rw [hx₀, hy₀]
    exact sub_neg.mpr huv
  have hc : ContinuousOn (fun t ↦ x t - y t) (Icc 0 π) :=
    (hx.continuousOn.sub hy.continuousOn).mono (Icc_subset_Icc_right pi_le_period)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc pi_pos.le hc
    (show (0 : ℝ) ∈ Icc (x 0 - y 0) (x π - y π) from ⟨h₀.le, sub_nonneg.mpr h⟩)
  have hsub : Icc s period ⊆ Icc 0 period := Icc_subset_Icc_left hs.1
  have hd := trajectories_agree_from
    (fun t ht ↦ (hx t (hsub ht)).mono hsub)
    (fun t ht ↦ (hy t (hsub ht)).mono hsub)
    (sub_eq_zero.mp he) (show period ∈ Icc s period from ⟨hs.2.trans pi_le_period, le_rfl⟩)
  have hp := poincare_strictMono a b μ huv
  rw [poincare_eq hx hx₀, poincare_eq hy hy₀] at hp
  exact hp.ne hd

private theorem poincare_halves (a b μ u : ℝ) :
    poincare a b μ u = halfReturn a (-b) μ (halfReturn a b μ u) := by
  let x := trajectoryPath a b μ u
  let y := trajectoryPath a (-b) μ (halfReturn a b μ u)
  obtain ⟨hx, hx₀⟩ := trajectoryPath_spec a b μ u
  obtain ⟨hy, hy₀⟩ := trajectoryPath_spec a (-b) μ (halfReturn a b μ u)
  have hmap : MapsTo (fun t ↦ t + π) (Icc 0 π) (Icc 0 period) := by
    intro t ht
    exact ⟨by linarith only [ht.1, pi_pos], by unfold period; linarith only [ht.2]⟩
  have hshift (t : ℝ) (ht : t ∈ Icc 0 π) :
      HasDerivWithinAt (fun v ↦ x (v + π)) (rhs a (-b) μ t (x (t + π))) (Icc 0 π) t := by
    have hdt : HasDerivWithinAt (fun v ↦ v + π) 1 (Icc 0 π) t :=
      ((hasDerivAt_id t).add_const π).hasDerivWithinAt
    have hx' : IsTrajectory a b μ x := hx
    simpa only [rhs, Function.comp_def, cos_add_pi, neg_div, mul_neg, neg_mul, mul_one] using
      (hx' (t + π) (hmap ht)).comp t hdt hmap
  have hsub : Icc 0 π ⊆ Icc 0 period := Icc_subset_Icc_right pi_le_period
  have hinit : x (0 + π) = y 0 := by
    rw [zero_add]
    exact hy₀.symm
  have heq := trajectories_agree_from hshift (fun t ht ↦ (hy t (hsub ht)).mono hsub) hinit
    (show π ∈ Icc 0 π from ⟨pi_pos.le, le_rfl⟩)
  change x (π + π) = y π at heq
  rw [show π + π = period by unfold period; ring] at heq
  rw [poincare_eq hx hx₀]
  exact heq

private noncomputable def halfLift (a b μ : ℝ) : CircleDeg1Lift where
  toFun t := halfReturn a b μ (period * t) / period
  monotone' := fun _ _ h ↦ div_le_div_of_nonneg_right
    ((halfReturn_strictMono a b μ).monotone (mul_le_mul_of_nonneg_left h period_pos.le))
      period_pos.le
  map_add_one' t := by rw [mul_add, mul_one, halfReturn_add_period, add_div, div_self period_pos.ne']

/-- A half-period shift reverses the forcing amplitude and preserves the rotation number. -/
theorem rotationNumber_neg_forcing (a b μ : ℝ) :
    rotationNumber a (-b) μ = rotationNumber a b μ := by
  have hs : Function.Semiconj (halfLift a b μ) (unitLift a b μ) (unitLift a (-b) μ) := by
    intro u
    change halfReturn a b μ (period * (poincare a b μ (period * u) / period)) / period =
      poincare a (-b) μ (period * (halfReturn a b μ (period * u) / period)) / period
    rw [mul_div_cancel₀ _ period_pos.ne', mul_div_cancel₀ _ period_pos.ne',
      poincare_halves a b μ (period * u), poincare_halves a (-b) μ _, neg_neg]
  rw [rotationNumber_eq_translationNumber, rotationNumber_eq_translationNumber]
  exact (CircleDeg1Lift.translationNumber_eq_of_semiconj hs).symm

/-- The phase reflection `u ↦ π - u` simultaneously reverses bias and forcing. -/
theorem poincare_neg_parameters (a b μ u : ℝ) :
    poincare (-a) (-b) μ (π - u) = π - poincare a b μ u := by
  obtain ⟨x, hx, h₀⟩ := exists_trajectory a b μ u
  have ht : IsTrajectory (-a) (-b) μ (fun t ↦ π - x t) := by
    intro t hmem
    change HasDerivWithinAt (fun t ↦ π - x t) ((-a) / μ + (-b) / μ * cos t +
      (1 / μ) * cos (π - x t)) (Icc 0 period) t
    rw [cos_pi_sub]
    convert ((hasDerivAt_const t π).hasDerivWithinAt.sub (hx t hmem)) using 1
    ring
  have h₁ : (fun t ↦ π - x t) 0 = π - u := congrArg (π - ·) h₀
  rw [poincare_eq ht h₁, poincare_eq hx h₀]

/-- The rotation number is odd in the bias. -/
theorem rotationNumber_neg_bias (a b μ : ℝ) :
    rotationNumber (-a) b μ = -rotationNumber a b μ := by
  rw [← rotationNumber_neg_forcing (-a) b μ]
  have hiter (n : ℕ) : (poincare (-a) (-b) μ)^[n] π =
      π - (poincare a b μ)^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, poincare_neg_parameters]
  apply tendsto_nhds_unique (rotationNumber_tendsto (-a) (-b) μ π)
  refine (rotationNumber_tendsto a b μ 0).neg.congr fun n ↦ ?_
  rw [hiter]
  ring

theorem phaseBias_neg_forcing_reflection {μ : ℝ} (hμ : 0 < μ) (b : ℝ) (k : ℤ) (u : ℝ) :
    phaseBias (-b) μ (-k) (π - u) = -phaseBias b μ k u := by
  apply (poincare_bias_strictMono hμ (-b) (π - u)).injective
  change poincare (phaseBias (-b) μ (-k) (π - u)) (-b) μ (π - u) =
    poincare (-phaseBias b μ k u) (-b) μ (π - u)
  rw [show poincare (phaseBias (-b) μ (-k) (π - u)) (-b) μ (π - u) =
    (π - u) + period * ((-k : ℤ) : ℝ) from phaseBias_returns hμ (-b) (-k) (π - u),
    poincare_neg_parameters,
    show poincare (phaseBias b μ k u) b μ u = u + period * (k : ℝ) from
      phaseBias_returns hμ b k u, Int.cast_neg]
  ring

end Josephson

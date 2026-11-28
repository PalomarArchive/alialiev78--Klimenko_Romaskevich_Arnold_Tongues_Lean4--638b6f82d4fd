module

public import Josephson.StationaryForcing
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! The stationary contribution is independent of the choice of representatives on the circle. -/

@[expose] public section

open Filter Function Real Set
open scoped BigOperators Interval NNReal Topology

namespace Josephson

/-- The stationary sum on the canonical half-open period equals the sum on an
interior shift whose endpoints are away from the zeros. -/
theorem stationaryBesselProfile_eq_shifted {g : ℝ → ℝ} (hg : Continuous g)
    (hgper : Periodic g period) (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (k : ℤ) (z : ℝ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) period) (hga : g a ≠ 0)
    {s s' : Finset ℝ} (hs : ∀ t, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0)
    (hs' : ∀ t, t ∈ s' ↔ t ∈ Ioo a (a + period) ∧ g t = 0) :
    stationaryBesselProfile g k s z = stationaryBesselProfile g k s' z := by
  classical
  let shift : ℝ → ℝ := fun t ↦ if t < a then t + period else t
  let unshift : ℝ → ℝ := fun t ↦ if period ≤ t then t - period else t
  have hforward (t : ℝ) (ht : t ∈ s) : shift t ∈ s' := by
    obtain ⟨ht, htz⟩ := (hs t).mp ht
    apply (hs' _).mpr
    by_cases h : t < a
    · simp only [shift, ite_eq_left h, hgper t, htz, and_true]
      exact ⟨by linarith only [ha.2, ht.1], by linarith only [h]⟩
    · simp only [shift, ite_eq_right h, htz, and_true]
      have hne : a ≠ t := fun e ↦ hga (e ▸ htz)
      exact ⟨lt_of_le_of_ne (le_of_not_gt h) hne, by linarith only [ht.2, ha.1]⟩
  have hbackward (t : ℝ) (ht : t ∈ s') : unshift t ∈ s := by
    obtain ⟨ht, htz⟩ := (hs' t).mp ht
    apply (hs _).mpr
    by_cases h : period ≤ t
    · simp only [unshift, ite_eq_left h]
      refine ⟨⟨sub_nonneg.mpr h, by linarith only [ht.2, ha.2]⟩, ?_⟩
      simpa only [sub_add_cancel, htz] using (hgper (t - period)).symm
    · simp only [unshift, ite_eq_right h, htz, and_true]
      exact ⟨ha.1.le.trans ht.1.le, lt_of_not_ge h⟩
  unfold stationaryBesselProfile
  refine Finset.sum_bij' (fun t _ ↦ shift t) (fun t _ ↦ unshift t) hforward hbackward ?_ ?_ ?_
  · intro t ht
    have ht' := ((hs t).mp ht).1
    by_cases h : t < a
    · have hT : period ≤ t + period := by linarith only [ht'.1]
      simp only [shift, ite_eq_left h, unshift, ite_eq_left hT, add_sub_cancel_right]
    · simp only [shift, ite_eq_right h, unshift, ite_eq_right ht'.2.not_ge]
  · intro t ht
    have ht' := ((hs' t).mp ht).1
    by_cases h : period ≤ t
    · have ha' : t - period < a := by linarith only [ht'.2]
      simp only [unshift, ite_eq_left h, shift, ite_eq_left ha', sub_add_cancel]
    · simp only [unshift, ite_eq_right h, shift, ite_eq_right ht'.1.not_gt]
  · intro t _
    by_cases h : t < a
    · have hd : deriv g (t + period) = deriv g t := by
        rw [← deriv_comp_add_const, show (fun y ↦ g (y + period)) = g from funext hgper]
      simp only [shift, ite_eq_left h, hd, responsePrimitive_periodic hg hgper hgzero t]
      rw [show z * responsePrimitive g t + (k : ℝ) * (t + period) + (π / ((4 : ℕ) : ℝ)) * sign (deriv g t) =
        (z * responsePrimitive g t + (k : ℝ) * t + (π / ((4 : ℕ) : ℝ)) * sign (deriv g t)) + (k : ℝ) * (2 * π)
        by unfold period; ring, cos_add_int_mul_two_pi]
    · simp only [shift, ite_eq_right h]

private theorem exists_canonical_zeros {g : ℝ → ℝ} (hg : Continuous g)
    (hsimple : ∀ t, g t = 0 → deriv g t ≠ 0) :
    ∃ s : Finset ℝ, ∀ t, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0 := by
  have hfinite := finite_simpleZeros_on_compact hg hsimple
    (isCompact_Icc (a := (0 : ℝ)) (b := period))
  have hhalf : {t : ℝ | t ∈ Ico 0 period ∧ g t = 0}.Finite :=
    hfinite.subset fun _ h ↦ ⟨Ico_subset_Icc_self h.1, h.2⟩
  exact ⟨hhalf.toFinset, fun _ ↦ hhalf.mem_toFinset⟩

/-- Equation (28) over the canonical half-open period, with an additive
little-o remainder. Each zero of the forcing on the circle contributes once. -/
theorem forcedBesselJ_stationary_phase_canonical {g : ℝ → ℝ} {L₀ L₃ : ℝ}
    (hg : ContDiff ℝ 3 g) (hgper : Periodic g period)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - stationaryBesselProfile g k s z)
        atTop (𝓝 0) := by
  have hsimple := simpleZeros_of_forcingSublevelBound h₀ h₃ hsub hgper (hg.differentiable (by decide))
  obtain ⟨s, hs⟩ := exists_canonical_zeros hg.continuous hsimple
  obtain ⟨a, ha, hga, s', hs', h⟩ :=
    forcedBesselJ_stationary_phase_of_sublevel hg hgper hgzero h₀ h₃ hsub k
  refine ⟨s, hs, ?_⟩
  simpa only [stationaryBesselProfile_eq_shifted hg.continuous hgper hgzero k _ ha hga hs hs'] using h

/-- The two normalized boundary biases have the stationary profiles on the
canonical half-open period at fixed positive damping. -/
theorem forcedPhaseBias_stationary_phase_canonical {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (hsmooth : ContDiff ℝ 3 g)
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k 0 / μ - (k : ℝ)) +
        (1 / μ) * stationaryBesselProfile g k s (b / μ)) atTop (𝓝 0) ∧
      Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k π / μ - (k : ℝ)) -
        (1 / μ) * stationaryBesselProfile g k s (b / μ)) atTop (𝓝 0) := by
  have hsimple := simpleZeros_of_forcingSublevelBound h₀ h₃ hsub hgper (hsmooth.differentiable (by decide))
  obtain ⟨s, hs⟩ := exists_canonical_zeros hsmooth.continuous hsimple
  obtain ⟨a, ha, hga, s', hs', h⟩ :=
    forcedPhaseBias_stationary_phase hsmooth h₀ h₁ h₂ h₃ hg hgper hgeven hgN hgzero hsub hμ k
  refine ⟨s, hs, ?_⟩
  simpa only [stationaryBesselProfile_eq_shifted hsmooth.continuous hgper hgzero k _ ha hga hs hs'] using h

end Josephson

module

public import Josephson.StationaryBesselProfile
public import Josephson.StationaryZeros
public import Josephson.ForcingSharpness
import Josephson.StationaryPhase
import Mathlib.Tactic

/-! Stationary phase for the generalized Bessel profile and the return biases. -/

@[expose] public section

open Filter Function Set Real
open scoped BigOperators Interval NNReal Topology

namespace Josephson

/-- Equation (28) in additive remainder form. The interval starts at any
nonzero value of the forcing. Its finitely many zeros supply the sum. -/
theorem forcedBesselJ_stationary_phase_at {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hgper : Periodic g period) (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (hsimple : ∀ t, g t = 0 → deriv g t ≠ 0) (k : ℤ) {a : ℝ} (ha : g a ≠ 0) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ioo a (a + period) ∧ g t = 0) ∧
      Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - stationaryBesselProfile g k s z)
        atTop (𝓝 0) := by
  have hb : g (a + period) ≠ 0 := by simpa only [hgper a] using ha
  have hab : a ≤ a + period := by linarith [period_pos]
  have H := finite_simpleZeros_on_compact hg.continuous hsimple
    (isCompact_Icc (a := a) (b := a + period))
  let s := H.toFinset
  have hs (t : ℝ) : t ∈ s ↔ t ∈ Icc a (a + period) ∧ g t = 0 := H.mem_toFinset
  have hint (t : ℝ) (ht : t ∈ s) : t ∈ Ioo a (a + period) := by
    obtain ⟨ht', hz⟩ := (hs t).1 ht
    exact ⟨lt_of_le_of_ne ht'.1 (fun h ↦ ha (h ▸ hz)),
      lt_of_le_of_ne ht'.2 (fun h ↦ hb (h ▸ hz))⟩
  have hderiv : deriv (responsePrimitive g) = g :=
    funext fun t ↦ (responsePrimitive_deriv hg.continuous t).deriv
  have hP : ContDiff ℝ 4 (responsePrimitive g) := contDiff_responsePrimitive (n := 3) hg
  have hA : ContDiff ℝ 1 (stationaryBesselAmplitude k) := by
    unfold stationaryBesselAmplitude
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))).cexp
  have hc := stationary_phase_interval hP hA s hab
    (fun t ↦ by rw [hderiv]; exact hs t) hint
    (fun t ht ↦ by rw [hderiv]; exact hsimple t ((hs t).1 ht).2)
  refine ⟨s, fun t ↦ ⟨fun ht ↦ ⟨hint t ht, ((hs t).1 ht).2⟩,
    fun ht ↦ (hs t).2 ⟨Ioo_subset_Icc_self ht.1, ht.2⟩⟩, ?_⟩
  simpa only [forcedBesselJ_eq_shifted_integral hg.continuous hgper hgzero k _ a]
    using stationaryBesselProfile_of_complex hg.continuous hab k s hc

/-- For a C³ periodic forcing, the paper's linear sublevel bound supplies
simple zeros and hence the leading term in (28). The remainder formulation
also applies at zeros of the leading oscillatory sum. -/
theorem forcedBesselJ_stationary_phase_of_sublevel {g : ℝ → ℝ} {L₀ L₃ : ℝ}
    (hg : ContDiff ℝ 3 g) (hgper : Periodic g period)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃) (k : ℤ) :
    ∃ a ∈ Ioo (0 : ℝ) period, g a ≠ 0 ∧
      ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ioo a (a + period) ∧ g t = 0) ∧
        Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - stationaryBesselProfile g k s z)
          atTop (𝓝 0) := by
  have hsimple := simpleZeros_of_forcingSublevelBound h₀ h₃ hsub hgper (hg.differentiable (by norm_num))
  obtain ⟨a, ha, hga, _⟩ := exists_nonzero_period_start hg.continuous hgper hsimple
  exact ⟨a, ha, hga, forcedBesselJ_stationary_phase_at hg hgper hgzero hsimple k hga⟩

/-- Leading trigonometric profiles of the two return biases for smooth even
forcing, with remainder little-o of the inverse square-root scale.
The damping is fixed. -/
theorem forcedPhaseBias_stationary_phase {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (hsmooth : ContDiff ℝ 3 g)
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) :
    ∃ a ∈ Ioo (0 : ℝ) period, g a ≠ 0 ∧
      ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ioo a (a + period) ∧ g t = 0) ∧
        Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k 0 / μ - (k : ℝ)) +
          (1 / μ) * stationaryBesselProfile g k s (b / μ)) atTop (𝓝 0) ∧
        Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k π / μ - (k : ℝ)) -
          (1 / μ) * stationaryBesselProfile g k s (b / μ)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hga, s, hcrit, hJ⟩ :=
    forcedBesselJ_stationary_phase_of_sublevel hsmooth hgper hgzero h₀ h₃ hsub k
  exact ⟨a, ha, hga, s, hcrit, forcedPhaseBias_profiles_of_forcedBesselJ
    h₀ h₁ h₂ h₃ hg hgper hgeven hgN hgzero hsub hμ k _ hJ⟩


end Josephson

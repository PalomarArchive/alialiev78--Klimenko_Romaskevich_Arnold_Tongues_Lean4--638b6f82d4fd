module

public import Josephson.StationaryPhaseGlobal
import Josephson.NonstationaryPhase
import Josephson.StationaryLocal
import Mathlib.Tactic

/-! Stationary phase on a compact interval with one critical endpoint. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Josephson

/-- When the left endpoint is the only critical point, its one-sided coefficient
gives the leading stationary-phase term on the full interval. -/
theorem stationary_phase_at_left_endpoint {P : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    (hP : ContDiff ℝ 4 P) (hA : ContDiff ℝ 1 A) (hab : a < b)
    (hcrit : deriv P a = 0) (hnon : deriv (deriv P) a ≠ 0)
    (haway : ∀ x ∈ Ioc a b, deriv P x ≠ 0) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      Complex.exp (Complex.I * ((z * P a : ℝ) : ℂ)) * stationaryHalfCoefficient P A a)
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hlocal⟩ := stationary_phase_right hP hA hcrit hnon
  obtain ⟨ε, hε, hεmin⟩ := exists_between (lt_min hδ (sub_pos.mpr hab))
  have hεδ : ε < δ := hεmin.trans_le (min_le_left _ _)
  have hcut : a + ε < b := by linarith only [hεmin.trans_le (min_le_right δ (b - a))]
  have hnear : Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P a : ℝ) : ℂ)) *
      scaledPhaseIntegral P A a (a + ε) z) atTop (𝓝 (stationaryHalfCoefficient P A a)) := by
    simpa only [scaledPhaseIntegral, stationaryHalfCoefficient, mul_assoc, mul_left_comm] using
      hlocal ε ⟨hε, hεδ⟩
  have hfar : Tendsto (scaledPhaseIntegral P A (a + ε) b) atTop (𝓝 0) := by
    unfold scaledPhaseIntegral
    simpa only [Complex.real_smul] using
      complex_nonstationary_phase_tendsto hcut.le (hP.of_le (by norm_num)) hA
        (fun x hx ↦ haway x ⟨(lt_add_of_pos_right a hε).trans_le hx.1, hx.2⟩)
  have hsum := (restore_phase hnear).add hfar
  rw [add_zero] at hsum
  refine hsum.congr (fun z ↦ ?_)
  rw [← scaledPhaseIntegral_add hP.continuous hA.continuous a (a + ε) b z]
  ring

/-- When the right endpoint is the only critical point, its one-sided coefficient
gives the leading stationary-phase term on the full interval. -/
theorem stationary_phase_at_right_endpoint {P : ℝ → ℝ} {A : ℝ → ℂ} {a b : ℝ}
    (hP : ContDiff ℝ 4 P) (hA : ContDiff ℝ 1 A) (hab : a < b)
    (hcrit : deriv P b = 0) (hnon : deriv (deriv P) b ≠ 0)
    (haway : ∀ x ∈ Ico a b, deriv P x ≠ 0) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      Complex.exp (Complex.I * ((z * P b : ℝ) : ℂ)) * stationaryHalfCoefficient P A b)
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hlocal⟩ := stationary_phase_left hP hA hcrit hnon
  obtain ⟨ε, hε, hεmin⟩ := exists_between (lt_min hδ (sub_pos.mpr hab))
  have hεδ : ε < δ := hεmin.trans_le (min_le_left _ _)
  have hcut : a < b - ε := by linarith only [hεmin.trans_le (min_le_right δ (b - a))]
  have hnear : Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P b : ℝ) : ℂ)) *
      scaledPhaseIntegral P A (b - ε) b z) atTop (𝓝 (stationaryHalfCoefficient P A b)) := by
    simpa only [scaledPhaseIntegral, stationaryHalfCoefficient, mul_assoc, mul_left_comm] using
      hlocal ε ⟨hε, hεδ⟩
  have hfar : Tendsto (scaledPhaseIntegral P A a (b - ε)) atTop (𝓝 0) := by
    unfold scaledPhaseIntegral
    simpa only [Complex.real_smul] using
      complex_nonstationary_phase_tendsto hcut.le (hP.of_le (by norm_num)) hA
        (fun x hx ↦ haway x ⟨hx.1, hx.2.trans_lt (sub_lt_self b hε)⟩)
  have hsum := hfar.add (restore_phase hnear)
  rw [zero_add] at hsum
  refine hsum.congr (fun z ↦ ?_)
  rw [← scaledPhaseIntegral_add hP.continuous hA.continuous a (b - ε) b z]
  ring

end Josephson

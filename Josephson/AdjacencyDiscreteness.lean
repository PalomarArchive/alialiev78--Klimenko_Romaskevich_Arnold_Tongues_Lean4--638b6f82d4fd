module

public import Josephson.AnalyticBias
public import Josephson.BoundaryConsequences
public import Josephson.BesselAmplitude
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-! Finiteness of the intersection of the two boundary curves on compact forcing ranges. -/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Josephson

/-- The coincidence set of the two return biases is closed and discrete for fixed
positive μ. In particular the set of positive adjacencies has no finite
accumulation point, including at zero. -/
theorem closed_discrete_boundary_coincidences {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    IsClosed {b : ℝ | phaseBias b μ k 0 = phaseBias b μ k π} ∧
      IsDiscrete {b : ℝ | phaseBias b μ k 0 = phaseBias b μ k π} := by
  let f : ℝ → ℝ := fun b ↦ phaseBias b μ k 0
  let g : ℝ → ℝ := fun b ↦ phaseBias b μ k π
  have hf : AnalyticOnNhd ℝ f univ := fun b _ ↦ analyticAt_phaseBias hμ k 0 b
  have hg : AnalyticOnNhd ℝ g univ := fun b _ ↦ analyticAt_phaseBias hμ k π b
  have hfg : f ≠ g := by
    obtain ⟨b, _, hb⟩ := (boundary_bias_signed_peaks hμ k
      (besselJ_negative_argument_signed_peaks k) 0).1
    exact fun h ↦ hb.ne (congrFun h b)
  apply isClosed_and_discrete_iff.mpr
  intro b
  apply disjoint_principal_right.mpr
  change ∀ᶠ x in 𝓝[≠] b, f x ≠ g x
  exact not_frequently.mp fun h ↦ hfg (hf.eq_of_frequently_eq hg h)

/-- Each compact forcing interval contains only finitely many boundary coincidences. -/
theorem finite_boundary_coincidences_on_compact {μ : ℝ} (hμ : 0 < μ) (k : ℤ)
    {K : Set ℝ} (hK : IsCompact K) :
    {b : ℝ | b ∈ K ∧ phaseBias b μ k 0 = phaseBias b μ k π}.Finite := by
  obtain ⟨hc, hd⟩ := closed_discrete_boundary_coincidences hμ k
  exact (hK.inter_right hc).finite (hd.mono inter_subset_right)

end Josephson

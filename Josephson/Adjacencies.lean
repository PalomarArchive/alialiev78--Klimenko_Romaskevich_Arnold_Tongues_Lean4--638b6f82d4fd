module

public import Josephson.BoundaryConsequences
public import Josephson.BiasRegularity
public import Josephson.BesselAmplitude
public import Josephson.PhaseLocking
import Mathlib.Tactic

/-!
# Adjacencies and nonempty integer tongues

The signed oscillations of the Bessel integral force the boundary biases to
cross arbitrarily far out in the forcing parameter. They also give open
pieces of the integer rotation levels.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace Josephson

/-- Every horizontal integer tongue has arbitrarily large adjacencies for
fixed positive μ. The return map at each such point is the identity modulo
one full turn. -/
theorem unbounded_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∀ R : ℝ, ∃ b > max R 0,
      phaseBias b μ k 0 = phaseBias b μ k π ∧
      ∀ x : ℝ, Returns b μ k x (phaseBias b μ k 0) :=
  adjacencies_of_boundary_signs hμ k (continuous_phaseBias hμ k 0)
    (continuous_phaseBias hμ k π)
    (boundary_bias_signed_peaks hμ k (besselJ_negative_argument_signed_peaks k))

/-- The set of positive forcing amplitudes at adjacencies is infinite. -/
theorem infinite_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    Set.Infinite {b : ℝ | 0 < b ∧ phaseBias b μ k 0 = phaseBias b μ k π} := by
  intro hfin
  obtain ⟨R, hR⟩ := hfin.bddAbove
  obtain ⟨b, hb, he, _⟩ := unbounded_adjacencies hμ k R
  exact (not_lt_of_ge (hR ⟨(le_max_right _ _).trans_lt hb, he⟩))
    ((le_max_left _ _).trans_lt hb)

/-- Every integer rotation level has nonempty interior in parameter space.
The witness can be chosen with any prescribed positive μ and arbitrarily
large positive forcing b. -/
theorem integer_rotation_level_interior {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (R : ℝ) :
    ∃ (a b : ℝ), max R 0 < b ∧
      (a, b, μ) ∈ interior {p : ℝ × ℝ × ℝ |
        0 < p.2.2 ∧ rotationNumber p.1 p.2.1 p.2.2 = (k : ℝ)} := by
  obtain ⟨b, hb, hab⟩ :=
    (boundary_bias_signed_peaks hμ k (besselJ_negative_argument_signed_peaks k) R).1
  let A₀ : ℝ × ℝ → ℝ := fun q ↦ phaseBias q.1 q.2 k 0
  let Aπ : ℝ × ℝ → ℝ := fun q ↦ phaseBias q.1 q.2 k π
  let S : Set (ℝ × ℝ) := {q | 0 < q.2}
  have hopen : IsOpen S := isOpen_lt continuous_const continuous_snd
  let a := (A₀ (b, μ) + Aπ (b, μ)) / 2
  have ha₀ : A₀ (b, μ) < a := by dsimp [a, A₀, Aπ]; linarith only [hab]
  have haπ : a < Aπ (b, μ) := by dsimp [a, A₀, Aπ]; linarith only [hab]
  let p : ℝ × ℝ × ℝ := (a, b, μ)
  have hp : p.2 ∈ S := hμ
  have hc₀ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ A₀ q.2) p :=
    ((continuousOn_phaseBias_parameters k 0).continuousAt (hopen.mem_nhds hp)).comp
      continuous_snd.continuousAt
  have hcπ : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Aπ q.2) p :=
    ((continuousOn_phaseBias_parameters k π).continuousAt (hopen.mem_nhds hp)).comp
      continuous_snd.continuousAt
  have hm : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2 ∈ S :=
    continuous_snd.continuousAt.eventually (hopen.mem_nhds hp)
  refine ⟨a, b, hb, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hm, hc₀.eventually_lt continuous_fst.continuousAt ha₀,
    ContinuousAt.eventually_lt continuous_fst.continuousAt hcπ haπ] with q hq hq₀ hqπ
  have hμq : 0 < q.2.2 := hq
  have hineq : A₀ q.2 ≤ Aπ q.2 := (hq₀.trans hqπ).le
  refine ⟨hμq, ?_⟩
  have hmem : q.1 ∈ Icc (min (phaseBias q.2.1 q.2.2 k 0) (phaseBias q.2.1 q.2.2 k π))
      (max (phaseBias q.2.1 q.2.2 k 0) (phaseBias q.2.1 q.2.2 k π)) := by
    change q.1 ∈ Icc (min (A₀ q.2) (Aπ q.2)) (max (A₀ q.2) (Aπ q.2))
    rw [min_eq_left hineq, max_eq_right hineq]
    exact ⟨hq₀.le, hqπ.le⟩
  rw [← integer_tongue_section hμq k] at hmem
  exact hmem

/-- Phase locking, defined by nonempty interior in the positive-μ parameter
domain, occurs exactly at integer rotation numbers. -/
theorem phase_lock_iff_integer (ρ : ℝ) :
    (interior {p : ℝ × ℝ × ℝ |
      0 < p.2.2 ∧ rotationNumber p.1 p.2.1 p.2.2 = ρ}).Nonempty ↔
      ∃ k : ℤ, ρ = (k : ℝ) := by
  constructor
  · intro h
    by_contra! hn
    rw [noninteger_rotation_level_interior_empty hn] at h
    exact Set.not_nonempty_empty h
  · rintro ⟨k, rfl⟩
    obtain ⟨a, b, _, hp⟩ := integer_rotation_level_interior (μ := 1) zero_lt_one k 0
    exact ⟨(a, b, 1), hp⟩

end Josephson

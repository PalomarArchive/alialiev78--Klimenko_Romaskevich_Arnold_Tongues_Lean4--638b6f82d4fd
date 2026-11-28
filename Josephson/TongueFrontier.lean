module

public import Josephson.BiasRegularity
public import Josephson.Tongues
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-!
# The frontier of an integer rotation level

The closed strip obtained from the sections has interior where both boundary
inequalities are strict. At an endpoint, changing only the bias moves out of
the strip in every neighborhood.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace Josephson

private theorem frontier_closed_strip {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    frontier {p : ℝ × X | min (f p.2) (g p.2) ≤ p.1 ∧ p.1 ≤ max (f p.2) (g p.2)} =
      {p : ℝ × X | p.1 = f p.2 ∨ p.1 = g p.2} := by
  let l : X → ℝ := fun x ↦ min (f x) (g x)
  let u : X → ℝ := fun x ↦ max (f x) (g x)
  let S : Set (ℝ × X) := {p | l p.2 ≤ p.1 ∧ p.1 ≤ u p.2}
  let V : Set (ℝ × X) := {p | l p.2 < p.1 ∧ p.1 < u p.2}
  have hl : Continuous l := hf.min hg
  have hu : Continuous u := hf.max hg
  have hS : IsClosed S := (isClosed_le (hl.comp continuous_snd) continuous_fst).inter
    (isClosed_le continuous_fst (hu.comp continuous_snd))
  have hV : IsOpen V := (isOpen_lt (hl.comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst (hu.comp continuous_snd))
  have hVi : V ⊆ interior S := interior_maximal
    (fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩) hV
  have hfront : frontier S = {p | p.1 = l p.2 ∨ p.1 = u p.2} := by
    rw [frontier, hS.closure_eq]
    ext p
    constructor
    · intro hp
      change p ∈ S ∧ p ∉ interior S at hp
      change p.1 = l p.2 ∨ p.1 = u p.2
      rcases hp.1.1.eq_or_lt with hlp | hlp
      · exact Or.inl hlp.symm
      rcases hp.1.2.eq_or_lt with hup | hup
      · exact Or.inr hup
      · exact (hp.2 (hVi ⟨hlp, hup⟩)).elim
    · intro hp
      change p.1 = l p.2 ∨ p.1 = u p.2 at hp
      change p ∈ S ∧ p ∉ interior S
      have hlu : l p.2 ≤ u p.2 := (min_le_left _ _).trans (le_max_left _ _)
      have hev : Continuous (fun a : ℝ ↦ (a, p.2)) := continuous_id.prodMk continuous_const
      rcases hp with hp | hp
      · refine ⟨⟨hp.ge, hp.le.trans hlu⟩, ?_⟩
        intro hpint
        have ht : ∀ᶠ a in 𝓝 p.1, (a, p.2) ∈ S :=
          (hev.tendsto p.1).eventually (mem_interior_iff_mem_nhds.mp hpint)
        have hI : Ici (l p.2) ∈ 𝓝 p.1 := by
          filter_upwards [ht] with a ha
          exact ha.1
        have hn : p.1 ∈ interior (Ici (l p.2)) := mem_interior_iff_mem_nhds.mpr hI
        rw [interior_Ici, mem_Ioi, hp] at hn
        exact (lt_irrefl _) hn
      · refine ⟨⟨hlu.trans hp.ge, hp.le⟩, ?_⟩
        intro hpint
        have ht : ∀ᶠ a in 𝓝 p.1, (a, p.2) ∈ S :=
          (hev.tendsto p.1).eventually (mem_interior_iff_mem_nhds.mp hpint)
        have hI : Iic (u p.2) ∈ 𝓝 p.1 := by
          filter_upwards [ht] with a ha
          exact ha.2
        have hn : p.1 ∈ interior (Iic (u p.2)) := mem_interior_iff_mem_nhds.mpr hI
        rw [interior_Iic, mem_Iio, hp] at hn
        exact (lt_irrefl _) hn
  change frontier S = _
  rw [hfront]
  ext p
  change p.1 = min (f p.2) (g p.2) ∨ p.1 = max (f p.2) (g p.2) ↔ _
  rcases le_total (f p.2) (g p.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
    rfl
  · rw [min_eq_right h, max_eq_left h]
    exact or_comm

/-- At fixed positive μ, the entire planar frontier is the union of the phase-zero
and phase-π return graphs. -/
theorem integer_tongue_frontier {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    frontier {p : ℝ × ℝ | rotationNumber p.1 p.2 μ = (k : ℝ)} =
      {p : ℝ × ℝ | p.1 = phaseBias p.2 μ k 0 ∨ p.1 = phaseBias p.2 μ k π} := by
  have hs : {p : ℝ × ℝ | rotationNumber p.1 p.2 μ = (k : ℝ)} =
      {p : ℝ × ℝ | min (phaseBias p.2 μ k 0) (phaseBias p.2 μ k π) ≤ p.1 ∧
        p.1 ≤ max (phaseBias p.2 μ k 0) (phaseBias p.2 μ k π)} := by
    ext p
    exact Set.ext_iff.mp (integer_tongue_section (b := p.2) hμ k) p.1
  rw [hs]
  exact frontier_closed_strip (continuous_phaseBias hμ k 0) (continuous_phaseBias hμ k π)

/-- The two graphs describe the frontier in the parameter space with μ > 0. The
subtype topology represents the open half-space of positive values of μ. -/
theorem integer_tongue_frontier_positive (k : ℤ) :
    frontier {p : ℝ × {q : ℝ × ℝ // 0 < q.2} |
      rotationNumber p.1 p.2.1.1 p.2.1.2 = (k : ℝ)} =
      {p : ℝ × {q : ℝ × ℝ // 0 < q.2} |
      p.1 = phaseBias p.2.1.1 p.2.1.2 k 0 ∨ p.1 = phaseBias p.2.1.1 p.2.1.2 k π} := by
  let X := {q : ℝ × ℝ // 0 < q.2}
  let f : X → ℝ := fun q ↦ phaseBias q.1.1 q.1.2 k 0
  let g : X → ℝ := fun q ↦ phaseBias q.1.1 q.1.2 k π
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (continuousOn_phaseBias_parameters k 0)
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp (continuousOn_phaseBias_parameters k π)
  change frontier {p : ℝ × X | rotationNumber p.1 p.2.1.1 p.2.1.2 = (k : ℝ)} = _
  have hs : {p : ℝ × X | rotationNumber p.1 p.2.1.1 p.2.1.2 = (k : ℝ)} =
      {p : ℝ × X | min (f p.2) (g p.2) ≤ p.1 ∧ p.1 ≤ max (f p.2) (g p.2)} := by
    ext p
    exact Set.ext_iff.mp (integer_tongue_section (b := p.2.1.1) p.2.2 k) p.1
  rw [hs]
  exact frontier_closed_strip hf hg

end Josephson

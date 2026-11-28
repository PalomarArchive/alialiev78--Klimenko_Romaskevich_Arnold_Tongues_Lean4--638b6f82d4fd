module

public import Josephson.SlowForcingModulatedLimit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# A global asymptotic from the modulated subsequential limits

The slow sine and the complex phase take values in a compact product.
Extracting a convergent subsequence of these two parameters lets the
subsequential stationary-phase formula control the full limit.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

/-- Compact parameters suffice to test a limit at infinity along sequences
on which the parameters converge. -/
theorem tendsto_atTop_of_compact_parameters {P Y : Type*}
    [TopologicalSpace P] [FirstCountableTopology P] [TopologicalSpace Y]
    {K : Set P} (hK : IsCompact K) {param : ℝ → P}
    (hparam : ∀ z > 0, param z ∈ K) {F : ℝ → Y} {L : Y}
    (hseq : ∀ (z : ℕ → ℝ) (p : P), p ∈ K → (∀ n, 0 < z n) → Tendsto z atTop atTop →
      Tendsto (fun n ↦ param (z n)) atTop (𝓝 p) →
      Tendsto (fun n ↦ F (z n)) atTop (𝓝 L)) :
    Tendsto F atTop (𝓝 L) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro z hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.eventually_gt_atTop (0 : ℝ))
  let z' : ℕ → ℝ := fun n ↦ z (n + N)
  have hz' (n : ℕ) : 0 < z' n := hN _ (Nat.le_add_left N n)
  have hadvance : Tendsto (fun n : ℕ ↦ n + N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n N) tendsto_id
  obtain ⟨p, hp, φ, hφ, hconv⟩ :=
    hK.tendsto_subseq (fun n ↦ hparam _ (hz' n))
  exact ⟨fun n ↦ φ n + N, hseq (z' ∘ φ) p hp (fun n ↦ hz' (φ n))
    ((hz.comp hadvance).comp hφ.tendsto_atTop) hconv⟩

/-- A subsequential stationary-phase formula with bounded modulation and unit
phase yields the corresponding modulated cosine asymptotic at infinity. -/
theorem tendsto_modulated_cosine_asymptotic {F v : ℝ → ℝ} (p q : ℝ)
    (hv : ∀ z > 0, v z ∈ Icc (-1 : ℝ) 1)
    (hseq : ∀ {z : ℕ → ℝ} {s : ℝ} {w : ℂ}, (∀ n, 0 < z n) → Tendsto z atTop atTop →
      Tendsto (fun n ↦ v (z n)) atTop (𝓝 s) →
      Tendsto (fun n ↦ Complex.exp (Complex.I * (↑(z n * p) : ℂ))) atTop (𝓝 w) →
      Tendsto (fun n ↦ F (z n)) atTop
        (𝓝 (√(2 / (π * (1 + s / 4))) * (w * Complex.exp (Complex.I * (q : ℂ))).re))) :
    Tendsto (fun z : ℝ ↦ F z - √(2 / (π * (1 + v z / 4))) * cos (z * p + q))
      atTop (𝓝 0) := by
  let phase : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * (↑(z * p) : ℂ))
  let param : ℝ → ℝ × ℂ := fun z ↦ (v z, phase z)
  let K : Set (ℝ × ℂ) := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hparam (z : ℝ) (hz : 0 < z) : param z ∈ K := by
    refine ⟨hv z hz, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_I_mul_ofReal]
  apply tendsto_atTop_of_compact_parameters hK hparam
  rintro z ⟨s, w⟩ hsw hz hzTop ht
  have hs : Tendsto (fun n ↦ v (z n)) atTop (𝓝 s) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hw : Tendsto (fun n ↦ phase (z n)) atTop (𝓝 w) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hf := hseq hz hzTop hs hw
  have hsLow : (-1 : ℝ) ≤ s := hsw.1.1
  have hden : 0 < π * (1 + s / 4) := mul_pos pi_pos (by linarith only [hsLow])
  have hdenT : Tendsto (fun n ↦ π * (1 + v (z n) / 4)) atTop (𝓝 (π * (1 + s / 4))) :=
    ((hs.div_const 4).const_add 1).const_mul π
  have henv : Tendsto (fun n ↦ √(2 / (π * (1 + v (z n) / 4))))
      atTop (𝓝 √(2 / (π * (1 + s / 4)))) :=
    continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (2 : ℝ))).div hdenT hden.ne')
  have hcos : Tendsto (fun n ↦ cos (z n * p + q)) atTop
      (𝓝 (w * Complex.exp (Complex.I * (q : ℂ))).re) := by
    have hr := Complex.continuous_re.continuousAt.tendsto.comp
      (hw.mul_const (Complex.exp (Complex.I * (q : ℂ))))
    refine hr.congr (fun n ↦ ?_)
    change (phase (z n) * Complex.exp (Complex.I * (q : ℂ))).re = _
    dsimp only [phase]
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  simpa only [sub_self] using hf.sub (henv.mul hcos)

/-- The modulated cosine gives the leading term of the scaled generalized
Bessel integral at every integer order, throughout the large-frequency limit. -/
theorem slowOscillatingForcing_modulated_bessel_asymptotic (k : ℤ) :
    Tendsto (fun z : ℝ ↦ √z * forcedBesselJ slowOscillatingForcing k (-z) -
      slowOscillatingEnvelope z *
        cos (z * responsePrimitive slowOscillatingForcing (π / 2) +
          (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0) := by
  have h := tendsto_modulated_cosine_asymptotic
    (F := fun z : ℝ ↦ √z * forcedBesselJ slowOscillatingForcing k (-z))
    (v := slowOscillatingModulation)
    (responsePrimitive slowOscillatingForcing (π / 2)) ((k : ℝ) * (π / 2) - π / 4)
    (fun z _ ↦ by unfold slowOscillatingModulation; exact sin_mem_Icc _)
    (fun hz hzTop hs hw ↦ slowOscillatingForcing_bessel_limit_of_modulation_and_phase k hz hzTop hs hw)
  simpa only [slowOscillatingEnvelope, Nat.cast_ofNat, ← add_sub_assoc] using h

end Josephson

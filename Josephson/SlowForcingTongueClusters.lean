module

public import Josephson.SlowForcingModulatedBoundaries
public import Josephson.SlowForcingFullCluster
public import Josephson.SlowForcingPhaseCluster
import Josephson.BoundarySubsequenceLimit
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Cluster sets of the physical tongue endpoints and width for the slow forcing. -/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace Josephson

private noncomputable def physicalEndpoint (μ : ℝ) (k : ℤ) (x z : ℝ) : ℝ :=
  √z * (forcedPhaseBias slowOscillatingForcing (μ * z) μ k x - (k : ℝ) * μ)

private noncomputable def physicalWidth (μ : ℝ) (k : ℤ) (z : ℝ) : ℝ :=
  let a₀ := forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0
  let aπ := forcedPhaseBias slowOscillatingForcing (μ * z) μ k π
  √z * (max a₀ aπ - min a₀ aπ)

private noncomputable def scaledBessel (k : ℤ) (z : ℝ) : ℝ :=
  √z * forcedBesselJ slowOscillatingForcing k (-z)

private theorem endpoint_residuals {μ : ℝ} (hμ : 0 < μ) (k : ℤ) {z : ℕ → ℝ}
    (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop) :
    Tendsto (fun n ↦ physicalEndpoint μ k 0 (z n) + scaledBessel k (z n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ physicalEndpoint μ k π (z n) - scaledBessel k (z n)) atTop (𝓝 0) := by
  have hbound (t : ℝ) : |slowOscillatingForcing t| ≤ 2 :=
    (slowOscillatingForcing_bound t).trans (by norm_num)
  obtain ⟨hleft, hright⟩ := section5_boundary_subsequence_residual
    (L₀ := 4) (L₁ := 2) (L₂ := 2) (L₃ := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    slowOscillatingForcing_lipschitz slowOscillatingForcing_periodic slowOscillatingForcing_even
    hbound slowOscillatingForcing_mean_zero slowOscillatingForcing_sublevel hμ k hz hzTop
  constructor
  · have h := hleft.const_mul μ
    rw [mul_zero] at h
    refine h.congr (fun n ↦ ?_)
    unfold physicalEndpoint scaledBessel
    field_simp [hμ.ne']
  · have h := hright.const_mul μ
    rw [mul_zero] at h
    refine h.congr (fun n ↦ ?_)
    unfold physicalEndpoint scaledBessel
    field_simp [hμ.ne']

private theorem endpoints_of_bessel_limit {μ c : ℝ} (hμ : 0 < μ) (k : ℤ) {z : ℕ → ℝ}
    (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hJ : Tendsto (fun n ↦ scaledBessel k (z n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ physicalEndpoint μ k 0 (z n)) atTop (𝓝 (-c)) ∧
      Tendsto (fun n ↦ physicalEndpoint μ k π (z n)) atTop (𝓝 c) := by
  obtain ⟨hleft, hright⟩ := endpoint_residuals hμ k hz hzTop
  have h₀ := hleft.sub hJ
  have hπ := hright.add hJ
  rw [zero_sub] at h₀
  rw [zero_add] at hπ
  exact ⟨h₀.congr (fun n ↦ add_sub_cancel_right _ _), hπ.congr (fun n ↦ sub_add_cancel _ _)⟩

private theorem bessel_of_endpoint_pair_limit {μ : ℝ} {p : ℝ × ℝ} (hμ : 0 < μ) (k : ℤ)
    {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (h : Tendsto (fun n ↦ (physicalEndpoint μ k 0 (z n), physicalEndpoint μ k π (z n)))
      atTop (𝓝 p)) :
    p.1 = -p.2 ∧ Tendsto (fun n ↦ scaledBessel k (z n)) atTop (𝓝 p.2) := by
  obtain ⟨_, hright⟩ := endpoint_residuals hμ k hz hzTop
  have h₀ := continuous_fst.continuousAt.tendsto.comp h
  have hπ := continuous_snd.continuousAt.tendsto.comp h
  have hJ := hπ.sub hright
  rw [sub_zero] at hJ
  have hB : Tendsto (fun n ↦ scaledBessel k (z n)) atTop (𝓝 p.2) :=
    hJ.congr (fun n ↦ sub_sub_cancel _ _)
  exact ⟨tendsto_nhds_unique h₀ (endpoints_of_bessel_limit hμ k hz hzTop hB).1, hB⟩

private theorem endpoint_limit_iff_bessel {μ x l : ℝ} (hμ : 0 < μ) (hx : x = 0 ∨ x = π) (k : ℤ)
    {z : ℕ → ℝ} (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop) :
    Tendsto (fun n ↦ physicalEndpoint μ k x (z n)) atTop (𝓝 l) ↔
      Tendsto (fun n ↦ scaledBessel k (z n)) atTop (𝓝 (if x = 0 then -l else l)) := by
  rcases hx with rfl | rfl
  · simp only [ite_true]
    constructor
    · intro h
      have hh := (endpoint_residuals hμ k hz hzTop).1.sub h
      rw [zero_sub] at hh
      exact hh.congr (fun _ ↦ add_sub_cancel_left _ _)
    · intro h
      simpa only [neg_neg] using (endpoints_of_bessel_limit hμ k hz hzTop h).1
  · simp only [pi_ne_zero, ite_false]
    constructor
    · intro h
      have hh := h.sub (endpoint_residuals hμ k hz hzTop).2
      rw [sub_zero] at hh
      exact hh.congr (fun _ ↦ sub_sub_cancel _ _)
    · intro h
      exact (endpoints_of_bessel_limit hμ k hz hzTop h).2

private theorem physical_width_eq_abs_gap (μ : ℝ) (k : ℤ) (z : ℝ) :
    physicalWidth μ k z = |physicalEndpoint μ k π z - physicalEndpoint μ k 0 z| := by
  let a₀ := forcedPhaseBias slowOscillatingForcing (μ * z) μ k 0
  let aπ := forcedPhaseBias slowOscillatingForcing (μ * z) μ k π
  change √z * (max a₀ aπ - min a₀ aπ) =
    |√z * (aπ - (k : ℝ) * μ) - √z * (a₀ - (k : ℝ) * μ)|
  have hgap : √z * (aπ - (k : ℝ) * μ) - √z * (a₀ - (k : ℝ) * μ) = √z * (aπ - a₀) := by ring
  rw [hgap, max_sub_min_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_sub_comm]

private theorem width_of_bessel_limit {μ c : ℝ} (hμ : 0 < μ) (k : ℤ) {z : ℕ → ℝ}
    (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop)
    (hJ : Tendsto (fun n ↦ scaledBessel k (z n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ physicalWidth μ k (z n)) atTop (𝓝 (2 * |c|)) := by
  obtain ⟨h₀, hπ⟩ := endpoints_of_bessel_limit hμ k hz hzTop hJ
  have hw := (hπ.sub h₀).abs
  rw [show c - -c = 2 * c by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hw
  exact hw.congr (fun n ↦ (physical_width_eq_abs_gap μ k (z n)).symm)

private theorem extract_bessel_limit (k : ℤ) {z : ℕ → ℝ}
    (hz : ∀ n, 0 < z n) (hzTop : Tendsto z atTop atTop) :
    ∃ (φ : ℕ → ℕ) (c : ℝ), Tendsto φ atTop atTop ∧
      Tendsto (fun n ↦ scaledBessel k (z (φ n))) atTop (𝓝 c) := by
  let v (n : ℕ) := slowOscillatingModulation (z n)
  let phase (n : ℕ) := Complex.exp (Complex.I *
    ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))
  let param (n : ℕ) := (v n, phase n)
  let K : Set (ℝ × ℂ) := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hmem (n : ℕ) : param n ∈ K := by
    refine ⟨sin_mem_Icc _, ?_⟩
    change Complex.exp (Complex.I *
      ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ)) ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_I_mul_ofReal]
  obtain ⟨⟨s, w⟩, _, φ, hφ, hconv⟩ := hK.tendsto_subseq hmem
  have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hs : Tendsto (fun n ↦ slowOscillatingModulation (z (φ n))) atTop (𝓝 s) :=
    continuous_fst.continuousAt.tendsto.comp hconv
  have hw : Tendsto (fun n ↦ phase (φ n)) atTop (𝓝 w) :=
    continuous_snd.continuousAt.tendsto.comp hconv
  have h := slowOscillatingForcing_bessel_limit_of_modulation_and_phase k (z := z ∘ φ)
    (fun n ↦ hz (φ n)) (hzTop.comp hφTop) hs hw
  exact ⟨φ, _, hφTop, h⟩

/-- The simultaneously scaled physical endpoint deviations have precisely the
limits `(-c,c)` with `c` in the full Bessel cluster interval. -/
theorem slowOscillatingForcing_physical_endpoint_cluster_iff {μ : ℝ} (hμ : 0 < μ)
    (k : ℤ) (p : ℝ × ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦
        (√(z n) * (forcedPhaseBias slowOscillatingForcing (μ * z n) μ k 0 - (k : ℝ) * μ),
         √(z n) * (forcedPhaseBias slowOscillatingForcing (μ * z n) μ k π - (k : ℝ) * μ)))
        atTop (𝓝 p)) ↔
      p.1 = -p.2 ∧ p.2 ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4)))) := by
  constructor
  · rintro ⟨z, hz, hzTop, hp⟩
    obtain ⟨heq, hJ⟩ := bessel_of_endpoint_pair_limit hμ k hz hzTop hp
    exact ⟨heq, (slowOscillatingForcing_bessel_cluster_iff k p.2).mp ⟨z, hz, hzTop, hJ⟩⟩
  · rintro ⟨heq, hp⟩
    obtain ⟨z, hz, hzTop, hJ⟩ := (slowOscillatingForcing_bessel_cluster_iff k p.2).mpr hp
    obtain ⟨h₀, hπ⟩ := endpoints_of_bessel_limit hμ k hz hzTop hJ
    exact ⟨z, hz, hzTop, (Prod.ext heq.symm rfl : (-p.2, p.2) = p) ▸ h₀.prodMk_nhds hπ⟩

/-- Each physical boundary deviation separately has the full symmetric cluster interval. -/
theorem slowOscillatingForcing_single_physical_endpoint_cluster_iff {μ x : ℝ} (hμ : 0 < μ)
    (hx : x = 0 ∨ x = π) (k : ℤ) (l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ √(z n) *
        (forcedPhaseBias slowOscillatingForcing (μ * z n) μ k x - (k : ℝ) * μ)) atTop (𝓝 l)) ↔
      l ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4)))) := by
  let B : ℝ := √(2 / (π * (3 / 4)))
  have hI : (if x = 0 then -l else l) ∈ Icc (-B) B ↔ l ∈ Icc (-B) B := by
    simp only [mem_Icc, ← abs_le]
    split <;> simp only [abs_neg]
  rw [← hI, ← slowOscillatingForcing_bessel_cluster_iff]
  constructor
  · rintro ⟨z, hz, hzTop, h⟩
    exact ⟨z, hz, hzTop, (endpoint_limit_iff_bessel hμ hx k hz hzTop).mp h⟩
  · rintro ⟨z, hz, hzTop, h⟩
    exact ⟨z, hz, hzTop, (endpoint_limit_iff_bessel hμ hx k hz hzTop).mpr h⟩

/-- The scaled physical width attains every limiting value from zero to twice
the maximal Bessel amplitude. -/
theorem slowOscillatingForcing_physical_width_cluster_iff {μ : ℝ} (hμ : 0 < μ)
    (k : ℤ) (l : ℝ) :
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦
        let a₀ := forcedPhaseBias slowOscillatingForcing (μ * z n) μ k 0
        let aπ := forcedPhaseBias slowOscillatingForcing (μ * z n) μ k π
        √(z n) * (max a₀ aπ - min a₀ aπ)) atTop (𝓝 l)) ↔
      l ∈ Icc 0 (2 * √(2 / (π * (3 / 4)))) := by
  let B : ℝ := √(2 / (π * (3 / 4)))
  constructor
  · rintro ⟨z, hz, hzTop, hl⟩
    obtain ⟨φ, c, hφTop, hJ⟩ := extract_bessel_limit k hz hzTop
    have hpos (n : ℕ) : 0 < (z ∘ φ) n := hz (φ n)
    have hTop := hzTop.comp hφTop
    have hl' : l = 2 * |c| :=
      tendsto_nhds_unique (hl.comp hφTop) (width_of_bessel_limit hμ k hpos hTop hJ)
    have hc : |c| ≤ B := abs_le.mpr
      ((slowOscillatingForcing_bessel_cluster_iff k c).mp ⟨z ∘ φ, hpos, hTop, hJ⟩)
    rw [hl']
    exact ⟨by positivity, by linarith only [hc]⟩
  · intro hl
    have hc : l / 2 ∈ Icc (-B) B := by
      have hB : 0 ≤ B := sqrt_nonneg _
      exact ⟨by linarith only [hl.1, hB], by linarith only [hl.2]⟩
    obtain ⟨z, hz, hzTop, hJ⟩ := (slowOscillatingForcing_bessel_cluster_iff k (l / 2)).mpr hc
    have h := width_of_bessel_limit hμ k hz hzTop hJ
    rw [abs_of_nonneg (div_nonneg hl.1 (by norm_num)), show 2 * (l / 2) = l by ring] at h
    exact ⟨z, hz, hzTop, h⟩

private theorem double_abs_mul_interval_iff {a b C l : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∃ c ∈ Icc (min (a * C) (b * C)) (max (a * C) (b * C)), 2 * |c| = l) ↔
      l ∈ Icc (2 * a * |C|) (2 * b * |C|) := by
  rcases le_total 0 C with hC | hC
  · have hle := mul_le_mul_of_nonneg_right hab hC
    simp only [min_eq_left hle, max_eq_right hle, abs_of_nonneg hC]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [abs_of_nonneg ((mul_nonneg ha hC).trans hc.1)]
      exact ⟨by nlinarith only [hc.1], by nlinarith only [hc.2]⟩
    · intro hl
      have hl₀ := (mul_nonneg (by positivity : 0 ≤ 2 * a) hC).trans hl.1
      refine ⟨l / 2, ⟨by nlinarith only [hl.1], by nlinarith only [hl.2]⟩, ?_⟩
      rw [abs_of_nonneg (div_nonneg hl₀ (by norm_num))]
      ring
  · have hle := mul_le_mul_of_nonpos_right hab hC
    simp only [min_eq_right hle, max_eq_left hle, abs_of_nonpos hC]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [abs_of_nonpos (hc.2.trans (mul_nonpos_of_nonneg_of_nonpos ha hC))]
      exact ⟨by nlinarith only [hc.2], by nlinarith only [hc.1]⟩
    · intro hl
      have hl₀ := (mul_nonneg (by positivity : 0 ≤ 2 * a) (neg_nonneg.mpr hC)).trans hl.1
      refine ⟨-(l / 2), ⟨by nlinarith only [hl.2], by nlinarith only [hl.1]⟩, ?_⟩
      rw [abs_neg, abs_of_nonneg (div_nonneg hl₀ (by norm_num))]
      ring

/-- Fixing a limiting central phase multiplies the amplitude interval by the
corresponding cosine, once for each endpoint with opposite signs. -/
theorem slowOscillatingForcing_physical_endpoint_phase_cluster_iff {μ : ℝ} (hμ : 0 < μ)
    (k : ℤ) (θ : ℝ) (p : ℝ × ℝ) :
    let A : ℝ := √(2 / (π * (5 / 4)))
    let B : ℝ := √(2 / (π * (3 / 4)))
    let C := cos (θ + (k : ℝ) * (π / 2) - π / 4)
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) ∧
      Tendsto (fun n ↦
        (√(z n) * (forcedPhaseBias slowOscillatingForcing (μ * z n) μ k 0 - (k : ℝ) * μ),
         √(z n) * (forcedPhaseBias slowOscillatingForcing (μ * z n) μ k π - (k : ℝ) * μ)))
        atTop (𝓝 p)) ↔ p.1 = -p.2 ∧ p.2 ∈ Icc (min (A * C) (B * C)) (max (A * C) (B * C)) := by
  dsimp only
  constructor
  · rintro ⟨z, hz, hzTop, hphase, hp⟩
    obtain ⟨heq, hJ⟩ := bessel_of_endpoint_pair_limit hμ k hz hzTop hp
    exact ⟨heq, (slowOscillatingForcing_bessel_phase_cluster_iff k θ p.2).mp ⟨z, hz, hzTop, hphase, hJ⟩⟩
  · rintro ⟨heq, hp⟩
    obtain ⟨z, hz, hzTop, hphase, hJ⟩ := (slowOscillatingForcing_bessel_phase_cluster_iff k θ p.2).mpr hp
    obtain ⟨h₀, hπ⟩ := endpoints_of_bessel_limit hμ k hz hzTop hJ
    exact ⟨z, hz, hzTop, hphase, (Prod.ext heq.symm rfl : (-p.2, p.2) = p) ▸ h₀.prodMk_nhds hπ⟩

/-- At a prescribed limiting phase the width interval scales by twice the
absolute value of the corresponding cosine. -/
theorem slowOscillatingForcing_physical_width_phase_cluster_iff {μ : ℝ} (hμ : 0 < μ)
    (k : ℤ) (θ l : ℝ) :
    let A : ℝ := √(2 / (π * (5 / 4)))
    let B : ℝ := √(2 / (π * (3 / 4)))
    let C := cos (θ + (k : ℝ) * (π / 2) - π / 4)
    (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
      Tendsto (fun n ↦ Complex.exp (Complex.I *
        ((z n * responsePrimitive slowOscillatingForcing (π / 2) : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) ∧
      Tendsto (fun n ↦
        let a₀ := forcedPhaseBias slowOscillatingForcing (μ * z n) μ k 0
        let aπ := forcedPhaseBias slowOscillatingForcing (μ * z n) μ k π
        √(z n) * (max a₀ aπ - min a₀ aπ)) atTop (𝓝 l)) ↔
      l ∈ Icc (2 * A * |C|) (2 * B * |C|) := by
  let A : ℝ := √(2 / (π * (5 / 4)))
  let B : ℝ := √(2 / (π * (3 / 4)))
  let C := cos (θ + (k : ℝ) * (π / 2) - π / 4)
  have hAB : A ≤ B := by
    apply sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by norm_num) pi_pos.le)
  dsimp only
  change _ ↔ l ∈ Icc (2 * A * |C|) (2 * B * |C|)
  rw [← double_abs_mul_interval_iff (sqrt_nonneg _) hAB]
  constructor
  · rintro ⟨z, hz, hzTop, hphase, hl⟩
    obtain ⟨φ, c, hφTop, hJ⟩ := extract_bessel_limit k hz hzTop
    have hpos (n : ℕ) : 0 < (z ∘ φ) n := hz (φ n)
    have hTop := hzTop.comp hφTop
    exact ⟨c, (slowOscillatingForcing_bessel_phase_cluster_iff k θ c).mp
      ⟨z ∘ φ, hpos, hTop, hphase.comp hφTop, hJ⟩,
      tendsto_nhds_unique (width_of_bessel_limit hμ k hpos hTop hJ) (hl.comp hφTop)⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨z, hz, hzTop, hphase, hJ⟩ := (slowOscillatingForcing_bessel_phase_cluster_iff k θ c).mpr hc
    exact ⟨z, hz, hzTop, hphase, width_of_bessel_limit hμ k hz hzTop hJ⟩

end Josephson

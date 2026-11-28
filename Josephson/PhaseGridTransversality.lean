module

public import Josephson.PhaseGridZeros
import Josephson.SlowForcingBesselRoots
import Josephson.SlowForcingGridLocalization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Simple zeros of a real function with value and slope asymptotics. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

private theorem phase_cell_index_eq_of_near {θ : ℝ} {m n : ℕ}
    (hm : |θ - ((m : ℝ) * π + π / 2)| < π / 3)
    (hn : |θ - ((n : ℝ) * π + π / 2)| ≤ π / 2) : m = n := by
  let center (j : ℕ) := (j : ℝ) * π + π / 2
  have hdist : |center m - center n| < π := by
    calc
      _ ≤ |center m - θ| + |θ - center n| := abs_sub_le ..
      _ < π := by rw [abs_sub_comm (center m) θ]; linarith only [hm, hn, pi_pos]
  have hseparation {i j : ℕ} (hij : i < j) : center i + π ≤ center j := by
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hmul := mul_le_mul_of_nonneg_right hcast pi_pos.le
    rw [add_mul, one_mul] at hmul
    unfold center
    linarith only [hmul]
  rcases lt_trichotomy m n with hlt | heq | hgt
  · linarith only [hseparation hlt, (abs_lt.mp hdist).1]
  · exact heq
  · linarith only [hseparation hgt, (abs_lt.mp hdist).2]

/-- A positive cosine envelope and an associated sine slope profile
force exactly one simple zero in each sufficiently late phase cell. -/
theorem unique_simple_zeros_of_cosine_profile {D A : ℝ → ℝ} {p q c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hA : ∀ z, c ≤ A z) (hD : Differentiable ℝ D)
    (hvalue : Tendsto (fun z ↦ √z * D z - 2 * A z * cos (z * p + q)) atTop (𝓝 0))
    (hderiv : Tendsto (fun z ↦ √z * deriv D z + 2 * p * A z * sin (z * p + q)) atTop (𝓝 0)) :
    ∃ T > 0, (∀ z ≥ T, D z = 0 → deriv D z ≠ 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
        z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
          D z = 0 := by
  let phase (z : ℝ) := z * p + q
  let left (n : ℕ) := ((n : ℝ) * π - q) / p
  let center (n : ℕ) := (n : ℝ) * π + π / 2
  have hslope : ∀ᶠ z in atTop,
      |√z * deriv D z + 2 * p * A z * sin (phase z)| < p * c / 2 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hderiv _ (by positivity)
  have hsmall : ∀ᶠ z in atTop, |√z * D z - 2 * A z * cos (phase z)| < c := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hvalue _ hc
  have hphaseTop : Tendsto phase atTop atTop :=
    tendsto_atTop_add_const_right _ q
      ((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_mul_const hp)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((hphaseTop.eventually (eventually_ge_atTop 0)).and (hsmall.and hslope))
  let T : ℝ := max 1 R
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hnear {z : ℝ} (hz : T ≤ z) (hzero : D z = 0) :
      ∃ n : ℕ, |phase z - center n| < π / 3 := by
    obtain ⟨hphase, hval, _⟩ := hR z ((le_max_right _ _).trans hz)
    have hpos : 0 < 2 * A z := mul_pos two_pos (hc.trans_le (hA z))
    rw [hzero, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hpos] at hval
    have hcos : |cos (phase z)| < (1 : ℝ) / 2 := by
      apply (mul_lt_mul_iff_right₀ (mul_pos two_pos hc)).mp
      calc
        _ ≤ (2 * A z) * |cos (phase z)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA z) two_pos.le)
            (abs_nonneg _)
        _ < c := hval
        _ = _ := by ring
    obtain ⟨n, hn⟩ := exists_nat_cosine_zero_near hphase
    refine ⟨n, hn.trans_lt ?_⟩
    linarith only [mul_lt_mul_of_pos_left hcos pi_div_two_pos, pi_pos]
  have hdirection (n : ℕ) {z : ℝ} (hz : T ≤ z) (hnear : |phase z - center n| ≤ π / 3) :
      0 < -((-1 : ℝ) ^ n) * deriv D z := by
    let σ : ℝ := (-1) ^ n
    have hσ : |σ| = 1 := by simp [σ, abs_pow]
    have hsin : (1 : ℝ) / 2 ≤ σ * sin (phase z) :=
      signed_sin_ge_half_of_phase_near n hnear
    have hmodel : p * c ≤ σ * (2 * p * A z * sin (phase z)) := by
      calc
        _ ≤ p * A z := mul_le_mul_of_nonneg_left (hA z) hp.le
        _ = (2 * p * A z) * (1 / 2) := by ring
        _ ≤ (2 * p * A z) * (σ * sin (phase z)) :=
          mul_le_mul_of_nonneg_left hsin
            (mul_nonneg (mul_nonneg two_pos.le hp.le) (hc.le.trans (hA z)))
        _ = _ := by ring
    have hscaled : |σ * (√z * deriv D z + 2 * p * A z * sin (phase z))| < p * c / 2 := by
      rw [abs_mul, hσ, one_mul]
      exact (hR z ((le_max_right _ _).trans hz)).2.2
    have he := (abs_lt.mp hscaled).2
    rw [mul_add] at he
    have hpos : 0 < √z * (-σ * deriv D z) := by
      rw [show √z * (-σ * deriv D z) = -(σ * (√z * deriv D z)) by ring]
      linarith only [he, hmodel, mul_pos hp hc]
    exact pos_of_mul_pos_right hpos (sqrt_nonneg z)
  refine ⟨T, hT, ?_, ?_⟩
  · intro z hz hzero hderiv_zero
    obtain ⟨n, hn⟩ := hnear hz hzero
    have h := hdirection n hz hn.le
    simp only [hderiv_zero, mul_zero, lt_irrefl] at h
  have hleftTop : Tendsto left atTop atTop :=
    (tendsto_atTop_add_const_right _ (-q) <|
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pi_pos).atTop_div_const hp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hleftTop.eventually (eventually_ge_atTop T))
  have hexist := exists_zero_near_cosine_grid (continuous_sqrt.mul hD.continuous) hp hc
    (show 0 < π / 3 by positivity)
    (show ∀ z, c ≤ 2 * A z from fun z ↦ by linarith only [hA z, hc]) hvalue
  obtain ⟨N₂, hN₂⟩ := hexist
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ := (le_max_left N₁ N₂).trans hn
  have hn₂ := (le_max_right N₁ N₂).trans hn
  have htail {z : ℝ} (hz : z ∈ Icc (left n) (left (n + 1))) : T ≤ z := (hN₁ n hn₁).trans hz.1
  have hcellPhase {z : ℝ} : z ∈ Icc (left n) (left (n + 1)) ↔ |phase z - center n| ≤ π / 2 := by
    simp only [mem_Icc, left, div_le_iff₀ hp, le_div_iff₀ hp, Nat.cast_add, Nat.cast_one,
      abs_le, phase, center]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  let lo := (center n - π / 3 - q) / p
  let hi := (center n + π / 3 - q) / p
  have hwindow {z : ℝ} : z ∈ Icc lo hi ↔ |phase z - center n| ≤ π / 3 := by
    simp only [mem_Icc, lo, hi, div_le_iff₀ hp, le_div_iff₀ hp, abs_le, phase]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hroot_window {z : ℝ} (hz : z ∈ Icc (left n) (left (n + 1))) (hzero : D z = 0) :
      z ∈ Icc lo hi := by
    obtain ⟨m, hm⟩ := hnear (htail hz) hzero
    have heq := phase_cell_index_eq_of_near hm (hcellPhase.mp hz)
    exact hwindow.mpr (heq ▸ hm.le)
  have hπ : π / 3 ≤ π / 2 := by linarith only [pi_pos]
  let η : ℝ := -((-1 : ℝ) ^ n)
  have hmon : StrictMonoOn (fun z ↦ η * D z) (Icc lo hi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi)
      (continuous_const.mul hD.continuous).continuousOn (fun z hz ↦ ?_)
    have hφ := hwindow.mp (interior_subset hz)
    have hzcell := hcellPhase.mpr (hφ.trans hπ)
    rw [((hD z).hasDerivAt.const_mul η).deriv]
    exact hdirection n (htail hzcell) hφ
  obtain ⟨z, hzpos, hzscaled, hzNear⟩ := hN₂ n hn₂
  have hzD : D z = 0 := (mul_eq_zero.mp hzscaled).resolve_left (sqrt_pos.mpr hzpos).ne'
  have hzφ : |phase z - center n| ≤ π / 3 := hzNear.le
  have hzcell := hcellPhase.mpr (hzφ.trans hπ)
  refine ⟨z, ⟨hzcell, hzD⟩, ?_⟩
  rintro w ⟨hwcell, hwD⟩
  exact hmon.injOn (hroot_window hwcell hwD) (hwindow.mpr hzφ) (by rw [hwD, hzD])

end Josephson

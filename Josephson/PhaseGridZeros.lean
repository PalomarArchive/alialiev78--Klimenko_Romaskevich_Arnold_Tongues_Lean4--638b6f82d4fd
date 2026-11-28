module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Selecting zeros of continuous functions with an asymptotically cosine-shaped gap. -/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Josephson

/-- A continuous gap with a positive cosine envelope and a vanishing remainder has an
increasing sequence of zeros, one in each sufficiently late phase cell. The selected
zeros approach the centers of their cells, and their successive gaps tend to `π / p`. -/
theorem exists_strictMono_phase_grid_zeros {F A : ℝ → ℝ} {a p c : ℝ}
    (hF : Continuous F) (hp : 0 < p) (ha : 0 < a) (hA : ∀ᶠ t in atTop, a ≤ A t)
    (herror : Tendsto (fun t ↦ F t - A t * cos (p * t + c)) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ x : ℕ → ℝ, StrictMono x ∧ Tendsto x atTop atTop ∧
      (∀ n, F (x n) = 0 ∧ ((↑(n + N) : ℝ) * π - c) / p < x n ∧
        x n < ((↑(n + 1 + N) : ℝ) * π - c) / p) ∧
      Tendsto (fun n ↦ x n - (((↑(n + N) : ℝ) * π + π / 2 - c) / p)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 (π / p)) := by
  let E : ℝ → ℝ := fun t ↦ F t - A t * cos (p * t + c)
  have herr : ∀ᶠ t in atTop, |E t| < a := by
    simpa only [E, Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 herror a ha
  obtain ⟨B, htail⟩ := eventually_atTop.mp (hA.and herr)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B * p + c) / π)
  let left (n : ℕ) : ℝ := ((↑(n + N) : ℝ) * π - c) / p
  let center (n : ℕ) : ℝ := ((↑(n + N) : ℝ) * π + π / 2 - c) / p
  have hleftStep (n : ℕ) : left (n + 1) = left n + π / p := by
    simp only [left, Nat.cast_add, Nat.cast_one]
    ring
  have hleftMono : StrictMono left := strictMono_nat_of_lt_succ (fun n ↦ by
    rw [hleftStep]
    exact lt_add_of_pos_right _ (div_pos pi_pos hp))
  have hleftLarge (n : ℕ) : B ≤ left n := by
    have hN' := (div_lt_iff₀ pi_pos).mp hN
    have hbase : B ≤ left 0 := by
      apply (le_div_iff₀ hp).mpr
      apply le_sub_iff_add_le.mpr
      simpa only [Nat.zero_add] using hN'.le
    exact hbase.trans (hleftMono.monotone (Nat.zero_le n))
  have hleftPhase (n : ℕ) : p * left n + c = (↑(n + N) : ℝ) * π := by
    unfold left
    rw [mul_comm p, div_mul_cancel₀ _ hp.ne', sub_add_cancel]
  let σ (n : ℕ) : ℝ := (-1) ^ (n + N)
  have habsσ (n : ℕ) : |σ n| = 1 := by simp [σ, abs_pow]
  have hsqσ (n : ℕ) : σ n * σ n = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) (habsσ n)
    rwa [sq_abs, one_pow, pow_two] at h
  have hσ (n : ℕ) : σ n ≠ 0 := by
    intro hz
    simpa [hz] using habsσ n
  have hsign (n : ℕ) : 0 < σ n * F (left n) := by
    have hEnv := (htail _ (hleftLarge n)).1
    have hErr := (htail _ (hleftLarge n)).2
    have hcos : cos (p * left n + c) = σ n := by
      rw [hleftPhase, cos_nat_mul_pi]
    have he : |σ n * E (left n)| < a := by
      rwa [abs_mul, habsσ n, one_mul]
    have hidentity : σ n * E (left n) = σ n * F (left n) - A (left n) := by
      unfold E
      rw [hcos, mul_sub, mul_left_comm (σ n), hsqσ, mul_one]
    rw [hidentity] at he
    linarith only [(abs_lt.mp he).1, hEnv]
  have hright (n : ℕ) : σ n * F (left (n + 1)) < 0 := by
    have h := hsign (n + 1)
    have hs : σ (n + 1) = -σ n := by
      unfold σ
      rw [show n + 1 + N = n + N + 1 by omega, pow_succ, mul_neg_one]
    rw [hs, neg_mul] at h
    exact neg_pos.mp h
  have hexists (n : ℕ) : ∃ t ∈ Ioo (left n) (left (n + 1)), F t = 0 := by
    have hc : Continuous (fun t ↦ σ n * F t) := continuous_const.mul hF
    obtain ⟨t, ht, htF⟩ := intermediate_value_Icc' (hleftMono (Nat.lt_succ_self n)).le
      hc.continuousOn (show (0 : ℝ) ∈ Icc (σ n * F (left (n + 1))) (σ n * F (left n)) from
        ⟨(hright n).le, (hsign n).le⟩)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩,
      (mul_eq_zero.mp htF).resolve_left (hσ n)⟩
    · intro he
      rw [← he] at htF
      exact (hsign n).ne' htF
    · intro he
      rw [he] at htF
      exact (hright n).ne htF
  choose x hxcell hxzero using hexists
  have hxMono : StrictMono x := strictMono_nat_of_lt_succ (fun n ↦
    (hxcell n).2.trans (hxcell (n + 1)).1)
  have hleftTop : Tendsto left atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ π * (n : ℝ) + ((N : ℝ) * π - c)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop pi_pos)
    refine (hlin.atTop_div_const hp).congr (fun n ↦ ?_)
    simp only [left, Nat.cast_add]
    ring
  have hxTop : Tendsto x atTop atTop := tendsto_atTop_mono (fun n ↦ (hxcell n).1.le) hleftTop
  let e (n : ℕ) : ℝ := x n - center n
  let K : ℝ := a * (2 / π) * p
  have hK : 0 < K := by unfold K; positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n ↦ |E (x n)| / K)
    · exact Eventually.of_forall fun n ↦ by
        let phase : ℝ := p * x n + c
        let target : ℝ := (↑(n + N) : ℝ) * π + π / 2
        have hupper : p * left (n + 1) + c = (↑(n + N) : ℝ) * π + π := by
          rw [hleftPhase]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        have hlow := mul_lt_mul_of_pos_left (hxcell n).1 hp
        have hhigh := mul_lt_mul_of_pos_left (hxcell n).2 hp
        have hd : |phase - target| ≤ π / 2 := by
          apply abs_le.mpr
          dsimp only [phase, target]
          exact ⟨by linarith only [hlow, hleftPhase n], by linarith only [hhigh, hupper]⟩
        have hsin : |sin (phase - target)| = |cos phase| := by
          rw [show phase - target = (phase - π / 2) - (↑(n + N) : ℝ) * π by unfold target; ring,
            sin_sub_nat_mul_pi, sin_sub_pi_div_two, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_neg]
        have henv := (htail _ ((hleftLarge n).trans (hxcell n).1.le)).1
        have hcos : a * |cos phase| ≤ |E (x n)| := by
          rw [show E (x n) = -(A (x n) * cos phase) by simp only [E, hxzero, zero_sub, phase],
            abs_neg, abs_mul, abs_of_pos (ha.trans_le henv)]
          exact mul_le_mul_of_nonneg_right henv (abs_nonneg _)
        have hphase : p * e n = phase - target := by
          change p * (x n - center n) = phase - target
          rw [mul_sub, mul_comm p (center n)]
          unfold center
          rw [div_mul_cancel₀ _ hp.ne']
          unfold phase target
          ring
        have hsmall := (mul_le_mul_of_nonneg_left ((mul_abs_le_abs_sin hd).trans_eq hsin) ha.le).trans hcos
        rw [← hphase, abs_mul, abs_of_pos hp] at hsmall
        apply (le_div_iff₀ hK).mpr
        rw [norm_eq_abs]
        exact le_of_eq_of_le (by unfold K; ring) hsmall
    · simpa only [E, Function.comp_def, abs_zero, zero_div] using ((herror.comp hxTop).abs.div_const K)
  refine ⟨N, x, hxMono, hxTop, fun n ↦ ⟨hxzero n, (hxcell n).1, (hxcell n).2⟩, he, ?_⟩
  have hshift : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id
  have hspacing := ((he.comp hshift).sub he).add_const (π / p)
  rw [sub_zero, zero_add] at hspacing
  refine hspacing.congr (fun n ↦ ?_)
  have hcenterStep : center (n + 1) = center n + π / p := by
    simp only [center, Nat.cast_add, Nat.cast_one]
    ring
  change e (n + 1) - e n + π / p = x (n + 1) - x n
  unfold e
  linarith only [hcenterStep]

/-- Every sufficiently late center of the cosine phase grid has a positive zero
of the gap within any prescribed phase tolerance. -/
theorem exists_zero_near_cosine_grid {H A : ℝ → ℝ} {p q c ε : ℝ}
    (hH : Continuous H) (hp : 0 < p) (hc : 0 < c) (hε : 0 < ε) (hA : ∀ z : ℝ, c ≤ A z)
    (hlim : Tendsto (fun z : ℝ ↦ H z - A z * cos (z * p + q)) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℝ,
      0 < z ∧ H z = 0 ∧ |z * p + q - ((n : ℝ) * π + π / 2)| < ε := by
  have hlim' : Tendsto (fun z : ℝ ↦ H z - A z * cos (p * z + q)) atTop (𝓝 0) := by
    simpa only [mul_comm p] using hlim
  obtain ⟨M, x, _, hx, hcell, hcenter, _⟩ :=
    exists_strictMono_phase_grid_zeros hH hp hc (Eventually.of_forall hA) hlim'
  have hphase : Tendsto (fun m ↦ x m * p + q - ((↑(m + M) : ℝ) * π + π / 2)) atTop (𝓝 0) := by
    have h := hcenter.const_mul p
    rw [mul_zero] at h
    refine h.congr (fun m ↦ ?_)
    rw [mul_sub, mul_comm p (_ / p), div_mul_cancel₀ _ hp.ne']
    ring
  have hnear : ∀ᶠ m in atTop, |x m * p + q - ((↑(m + M) : ℝ) * π + π / 2)| < ε := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 hphase ε hε
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((hx.eventually (eventually_gt_atTop 0)).and hnear)
  refine ⟨D + M, fun n hn ↦ ?_⟩
  let m := n - M
  have hm : D ≤ m := by omega
  have hmn : m + M = n := by omega
  obtain ⟨hpos, hclose⟩ := hD m hm
  exact ⟨x m, hpos, (hcell m).1, by simpa only [hmn] using hclose⟩

end Josephson

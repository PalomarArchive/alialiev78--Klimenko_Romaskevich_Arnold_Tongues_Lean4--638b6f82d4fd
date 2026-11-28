module

public import Josephson.ForcingKernels
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! A linear sublevel bound limits the number of zeros of a Lipschitz forcing. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Josephson

/-- A finite family of distinct zeros in a half-open period has cardinality at most
the product of the sublevel bound constant and one plus the Lipschitz constant. -/
theorem card_forcingZeros_le {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (hsub : ForcingSublevelBound g L₀ L₃)
    (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ {t | t ∈ Ico 0 period ∧ g t = 0}) :
    (s.card : ℝ) ≤ L₃ * ((L : ℝ) + 1) := by
  let c : ℝ := (L : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, r < (1 / L₀) / c :=
    gt_mem_nhds (div_pos (one_div_pos.mpr h₀) hc)
  have hperiod : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, r < period - t :=
    s.eventually_all.mpr fun t ht ↦ gt_mem_nhds (sub_pos.mpr (hs ht).1.2)
  have hseparate : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, ∀ u ∈ s, t ≠ u → r < |t - u| := by
    apply s.eventually_all.mpr
    intro t _
    apply s.eventually_all.mpr
    intro u _
    by_cases htu : t = u
    · simp [htu]
    · have htupos : 0 < |t - u| := abs_pos.mpr (sub_ne_zero.mpr htu)
      filter_upwards [gt_mem_nhds htupos] with r hr using fun _ ↦ hr
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrsmall, hrperiod, hrsep⟩ := (hpos.and
    ((hsmall.and (hperiod.and hseparate)).filter_mono nhdsWithin_le_nhds)).exists
  let intervals : ℝ → Set ℝ := fun t ↦ Ioo t (t + r)
  have hdisjoint : PairwiseDisjoint (s : Set ℝ) intervals := by
    intro t ht u hu htu
    refine Set.disjoint_left.mpr (fun y hyt hyu ↦ ?_)
    have hyt' : t < y ∧ y < t + r := hyt
    have hyu' : u < y ∧ y < u + r := hyu
    have h : |t - u| < r := abs_lt.mpr
      ⟨by linarith only [hyt'.2, hyu'.1], by linarith only [hyu'.2, hyt'.1]⟩
    exact h.not_gt (hrsep t ht u hu htu)
  let low : Set ℝ := {y : ℝ | |g y| < c * r}
  have hsubset : (⋃ t ∈ s, intervals t) ⊆ low ∩ Ioc 0 period := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    obtain ⟨htperiod, htz⟩ := hs ht
    have hyt' : t < y ∧ y < t + r := hyt
    have hdist := hg.dist_le_mul y t
    rw [Real.dist_eq, Real.dist_eq, htz, sub_zero, abs_of_pos (sub_pos.mpr hyt'.1)] at hdist
    have hle : |g y| ≤ (L : ℝ) * r := hdist.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hyt'.2]) L.coe_nonneg)
    have hlt : (L : ℝ) * r < c * r :=
      mul_lt_mul_of_pos_right (show (L : ℝ) < c by dsimp [c]; linarith) hr
    exact ⟨hle.trans_lt hlt, htperiod.1.trans_lt hyt'.1,
      le_of_lt (hyt'.2.trans (by linarith only [hrperiod t ht]))⟩
  have hvolume : volume.real (⋃ t ∈ s, intervals t) = (s.card : ℝ) * r := by
    rw [measureReal_biUnion_finset hdisjoint (fun _ _ ↦ measurableSet_Ioo)
      (fun _ _ ↦ by simp [intervals, Real.volume_Ioo])]
    simp [intervals, Real.volume_real_Ioo_of_le (le_add_of_nonneg_right hr.le), nsmul_eq_mul]
  have hfinite : volume (low ∩ Ioc 0 period) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioc]))
  have hcover := measureReal_mono hsubset hfinite
  rw [hvolume, ← measureReal_restrict_apply' measurableSet_Ioc] at hcover
  have hle := hcover.trans (hsub (c * r) (mul_pos hc hr) ((lt_div_iff₀' hc).mp hrsmall))
  rw [← mul_assoc] at hle
  exact (mul_le_mul_iff_left₀ hr).mp hle

/-- A Lipschitz forcing with a linear sublevel bound has only finitely many zeros
in the closed fundamental period. -/
theorem finite_forcingZeros_of_forcingSublevelBound {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (hsub : ForcingSublevelBound g L₀ L₃) :
    {t : ℝ | t ∈ Icc 0 period ∧ g t = 0}.Finite := by
  let zeros : Set ℝ := {t | t ∈ Ico 0 period ∧ g t = 0}
  have hfinite : zeros.Finite := by
    by_contra h
    have hinfinite : zeros.Infinite := h
    obtain ⟨n, hn⟩ := exists_nat_gt (L₃ * ((L : ℝ) + 1))
    obtain ⟨s, hs, hcard⟩ := hinfinite.exists_subset_card_eq n
    have hle := card_forcingZeros_le hg h₀ hsub s hs
    rw [hcard] at hle
    exact hn.not_ge hle
  refine (hfinite.insert period).subset ?_
  intro t ht
  rcases ht.1.2.lt_or_eq with hlt | heq
  · exact mem_insert_of_mem _ ⟨⟨ht.1.1, hlt⟩, ht.2⟩
  · exact heq ▸ mem_insert _ _

end Josephson

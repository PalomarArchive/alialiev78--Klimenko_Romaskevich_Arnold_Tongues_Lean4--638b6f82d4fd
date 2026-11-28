module

public import Josephson.OneSidedForcingZeros
import Josephson.OneSidedBesselProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! A linear sublevel bound controls the sum of reciprocal one-sided slopes. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators Interval NNReal Topology

namespace Josephson

private theorem abs_le_slope_add_near_zero {g : ℝ → ℝ} {t m η : ℝ} {U : Set ℝ}
    (hη : 0 < η) (hz : g t = 0) (hd : HasDerivWithinAt g m U t) :
    ∃ r > 0, ∀ y ∈ U, |y - t| < r → |g y| ≤ (|m| + η) * |y - t| := by
  have hbound : ∀ᶠ y in 𝓝[U] t, |g y| ≤ (|m| + η) * |y - t| := by
    filter_upwards [hd.isLittleO.bound hη] with y hy
    have hy' : |g y - (y - t) * m| ≤ η * |y - t| := by
      simpa only [hz, sub_zero, smul_eq_mul, Real.norm_eq_abs] using hy
    calc
      |g y| = |(g y - (y - t) * m) + (y - t) * m| := by rw [sub_add_cancel]
      _ ≤ |g y - (y - t) * m| + |(y - t) * m| := abs_add_le _ _
      _ ≤ η * |y - t| + |y - t| * |m| := by
        rw [abs_mul]
        exact add_le_add_left hy' _
      _ = (|m| + η) * |y - t| := by ring
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hbound
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨r, hr, fun y hy hdy ↦ hsub ⟨hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hdy), hy⟩⟩

private theorem sum_regularized_invSlope_le {g mL mR : ℝ → ℝ} {L₀ L₃ η a b : ℝ}
    (h₀ : 0 < L₀) (hsub : ∀ ε : ℝ, 0 < ε → ε < 1 / L₀ →
      (volume.restrict (Ioc a b)).real {t : ℝ | |g t| < ε} ≤ L₃ * ε) (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ Ioo a b ∧ g t = 0)
    (hL : ∀ t ∈ s, HasDerivWithinAt g (mL t) (Iic t) t)
    (hR : ∀ t ∈ s, HasDerivWithinAt g (mR t) (Ici t) t)
    (hη : 0 < η) : (∑ t ∈ s, ((|mL t| + η)⁻¹ + (|mR t| + η)⁻¹)) ≤ L₃ := by
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, r < (1 / L₀) / η :=
    gt_mem_nhds (div_pos (one_div_pos.mpr h₀) hη)
  have hends : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, r < t - a ∧ r < b - t :=
    s.eventually_all.mpr fun t ht ↦
      (gt_mem_nhds (sub_pos.mpr (hs t ht).1.1)).and (gt_mem_nhds (sub_pos.mpr (hs t ht).1.2))
  have hseparate : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, ∀ u ∈ s, t ≠ u → r < |t - u| / 2 := by
    apply s.eventually_all.mpr
    intro t _
    apply s.eventually_all.mpr
    intro u _
    by_cases htu : t = u
    · simp [htu]
    · have hdist : 0 < |t - u| / 2 := by positivity
      filter_upwards [gt_mem_nhds hdist] with r hr using fun _ ↦ hr
  have hcontrol : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, ∀ y, |y - t| < r →
      (y ≤ t → |g y| ≤ (|mL t| + η) * |y - t|) ∧
      (t ≤ y → |g y| ≤ (|mR t| + η) * |y - t|) := by
    apply s.eventually_all.mpr
    intro t ht
    obtain ⟨dL, hdL, hleft⟩ := abs_le_slope_add_near_zero hη (hs t ht).2 (hL t ht)
    obtain ⟨dR, hdR, hright⟩ := abs_le_slope_add_near_zero hη (hs t ht).2 (hR t ht)
    filter_upwards [gt_mem_nhds hdL, gt_mem_nhds hdR] with r hrL hrR
    intro y hy
    exact ⟨fun hyt ↦ hleft y hyt (hy.trans hrL), fun hty ↦ hright y hty (hy.trans hrR)⟩
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrsmall, hrends, hrsep, hrcontrol⟩ := (hpos.and
    ((hsmall.and (hends.and (hseparate.and hcontrol))).filter_mono nhdsWithin_le_nhds)).exists
  let ε := r * η
  have hε : 0 < ε := mul_pos hr hη
  have hεmax : ε < 1 / L₀ := (lt_div_iff₀ hη).mp hrsmall
  have hdenom (m : ℝ) : 0 < |m| + η := by positivity
  have hwidth (m : ℝ) : 0 < ε / (|m| + η) ∧ ε / (|m| + η) ≤ r := by
    refine ⟨div_pos hε (hdenom m), (div_le_iff₀ (hdenom m)).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg m)) hr.le
  let window : ℝ → Set ℝ := fun t ↦ Ioo (t - ε / (|mL t| + η)) (t + ε / (|mR t| + η))
  have hwindow (t y : ℝ) (hy : y ∈ window t) : |y - t| < r := by
    obtain ⟨hy₁, hy₂⟩ := hy
    exact abs_lt.mpr ⟨by linarith only [hy₁, (hwidth (mL t)).2],
      by linarith only [hy₂, (hwidth (mR t)).2]⟩
  have hdisjoint : PairwiseDisjoint (s : Set ℝ) window := by
    intro t ht u hu htu
    refine Set.disjoint_left.mpr (fun y hyt hyu ↦ ?_)
    have hgap := hrsep t ht u hu htu
    have htriangle := abs_add_le (t - y) (y - u)
    rw [show t - y + (y - u) = t - u by ring, abs_sub_comm t y] at htriangle
    linarith only [hgap, htriangle, hwindow t y hyt, hwindow u y hyu]
  let low : Set ℝ := {y : ℝ | |g y| < ε}
  have hsubset : (⋃ t ∈ s, window t) ⊆ low ∩ Ioc a b := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    have hd := hwindow t y hyt
    obtain ⟨hyL, hyR⟩ := abs_lt.mp hd
    obtain ⟨hL', hR'⟩ := hrcontrol t ht y hd
    refine ⟨?_, ⟨by linarith only [hyL, (hrends t ht).1],
      by linarith only [hyR, (hrends t ht).2]⟩⟩
    obtain ⟨hy₁, hy₂⟩ := hyt
    rcases le_total y t with h | h
    · have hdist : |y - t| < ε / (|mL t| + η) := by
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [hy₁]
      exact (hL' h).trans_lt ((lt_div_iff₀' (hdenom (mL t))).mp hdist)
    · have hdist : |y - t| < ε / (|mR t| + η) := by
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [hy₂]
      exact (hR' h).trans_lt ((lt_div_iff₀' (hdenom (mR t))).mp hdist)
  have hvolume : volume.real (⋃ t ∈ s, window t) =
      ε * ∑ t ∈ s, ((|mL t| + η)⁻¹ + (|mR t| + η)⁻¹) := by
    rw [measureReal_biUnion_finset hdisjoint (fun _ _ ↦ measurableSet_Ioo)
      (fun _ _ ↦ by simp [window, Real.volume_Ioo]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    unfold window
    rw [Real.volume_real_Ioo_of_le (by linarith only [(hwidth (mL t)).1, (hwidth (mR t)).1])]
    simp only [div_eq_mul_inv]
    ring
  have hfinite : volume (low ∩ Ioc a b) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioc]))
  have hcover := measureReal_mono hsubset hfinite
  rw [hvolume, ← measureReal_restrict_apply' measurableSet_Ioc] at hcover
  exact (mul_le_mul_iff_right₀ hε).mp (hcover.trans (by
    simpa only [mul_comm L₃ ε] using hsub ε hε hεmax))

private theorem sum_oneSided_invSlope_le_of_local_sublevel {g mL mR : ℝ → ℝ} {L₀ L₃ a b : ℝ}
    (h₀ : 0 < L₀) (hsub : ∀ ε : ℝ, 0 < ε → ε < 1 / L₀ →
      (volume.restrict (Ioc a b)).real {t : ℝ | |g t| < ε} ≤ L₃ * ε) (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ Ioo a b ∧ g t = 0)
    (hL : ∀ t ∈ s, HasDerivWithinAt g (mL t) (Iic t) t)
    (hR : ∀ t ∈ s, HasDerivWithinAt g (mR t) (Ici t) t)
    (hL₀ : ∀ t ∈ s, mL t ≠ 0) (hR₀ : ∀ t ∈ s, mR t ≠ 0) :
    (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹)) ≤ L₃ := by
  have hlim : Tendsto (fun η : ℝ ↦ ∑ t ∈ s, ((|mL t| + η)⁻¹ + (|mR t| + η)⁻¹))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹))) := by
    apply tendsto_finsetSum
    intro t ht
    have hcont (x : ℝ) (hx : x ≠ 0) : ContinuousAt (fun η : ℝ ↦ (|x| + η)⁻¹) 0 := by
      have hc : ContinuousAt (fun η : ℝ ↦ |x| + η) 0 := continuousAt_const.add continuousAt_id
      exact hc.inv₀ (by simpa only [add_zero, abs_ne_zero] using hx)
    have hc : ContinuousWithinAt (fun η : ℝ ↦ (|mL t| + η)⁻¹ + (|mR t| + η)⁻¹) (Ioi 0) 0 :=
      ((hcont _ (hL₀ t ht)).add (hcont _ (hR₀ t ht))).continuousWithinAt
    simpa only [add_zero] using hc.tendsto
  apply le_of_tendsto hlim
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  exact hpos.mono fun η hη ↦ sum_regularized_invSlope_le h₀ hsub s hs hL hR (η := η) hη

/-- The reciprocal left and right slopes at any finite set of interior zeros
sum to at most the constant in the linear sublevel estimate. -/
theorem sum_oneSided_invSlope_le_of_sublevel {g mL mR : ℝ → ℝ} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ Ioo (0 : ℝ) period ∧ g t = 0)
    (hL : ∀ t ∈ s, HasDerivWithinAt g (mL t) (Iic t) t)
    (hR : ∀ t ∈ s, HasDerivWithinAt g (mR t) (Ici t) t) :
    (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹)) ≤ L₃ :=
  sum_oneSided_invSlope_le_of_local_sublevel h₀ hsub s hs hL hR
    (fun t ht ↦ forcing_left_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper (hs t ht).2 (hL t ht))
    (fun t ht ↦ forcing_right_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper (hs t ht).2 (hR t ht))

private theorem shifted_forcingSublevelBound {g : ℝ → ℝ} {L₀ L₃ : ℝ}
    (hg : Continuous g) (hgper : Periodic g period) (hsub : ForcingSublevelBound g L₀ L₃)
    (a ε : ℝ) (hε : 0 < ε) (hεmax : ε < 1 / L₀) :
    (volume.restrict (Ioc a (a + period))).real {t : ℝ | |g t| < ε} ≤ L₃ * ε := by
  let low : Set ℝ := {t : ℝ | |g t| < ε}
  have hlow : MeasurableSet low := measurableSet_lt hg.abs.measurable measurable_const
  let f : ℝ → ℝ := low.indicator fun _ ↦ 1
  have hf : Periodic f period := by
    intro t
    have ht : (t + period ∈ low) ↔ t ∈ low := by simp only [low, mem_ofPred_eq, hgper t]
    simp only [f, indicator, ht]
  have heq {u v : ℝ} (huv : u ≤ v) :
      (∫ t in u..v, f t) = (volume.restrict (Ioc u v)).real low := by
    rw [intervalIntegral.integral_of_le huv]
    unfold f
    rw [integral_indicator hlow, setIntegral_const, smul_eq_mul, mul_one]
  have hEq : (volume.restrict (Ioc a (a + period))).real low =
      (volume.restrict (Ioc 0 period)).real low := by
    rw [← heq (le_add_of_nonneg_right period_pos.le), ← heq period_pos.le]
    simpa only [zero_add] using hf.intervalIntegral_add_eq a 0
  exact hEq.le.trans (hsub ε hε hεmax)

/-- Over the canonical half-open period, both one-sided slopes contribute at every
zero, including at the seam. -/
theorem oneSided_forcingSlopeMass_le_of_sublevel {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hg : LipschitzWith L g)
    (hsub : ForcingSublevelBound g L₀ L₃) (hgper : Periodic g period) (s : Finset ℝ)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0)
    (hL : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t)
    (hR : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Ici t) t) :
    (∑ t ∈ s, ((|derivWithin g (Iic t) t|)⁻¹ + (|derivWithin g (Ici t) t|)⁻¹)) ≤ L₃ := by
  obtain ⟨a, ha, hga, _⟩ := exists_nonzero_period_start_of_sublevel hg h₀ hsub hgper
  obtain ⟨s', _, hs'⟩ := exists_forcingZeros_shifted_finset hg h₀ hsub hgper (Ioo_subset_Icc_self ha) hga
  let mL : ℝ → ℝ := fun t ↦ derivWithin g (Iic t) t
  let mR : ℝ → ℝ := fun t ↦ derivWithin g (Ici t) t
  have hDL (t : ℝ) (ht : t ∈ s') : HasDerivWithinAt g (mL t) (Iic t) t :=
    (hL t ((hs' t).mp ht).2).hasDerivWithinAt
  have hDR (t : ℝ) (ht : t ∈ s') : HasDerivWithinAt g (mR t) (Ici t) t :=
    (hR t ((hs' t).mp ht).2).hasDerivWithinAt
  have hp : Periodic (fun t ↦ (|mL t|)⁻¹ + (|mR t|)⁻¹) period := by
    intro t
    simp only [mL, mR, periodic_derivWithin_Iic hgper t, periodic_derivWithin_Ici hgper t]
  change (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹)) ≤ L₃
  rw [sum_periodic_forcingZeros_eq_shifted hgper hp ha hga hs hs']
  exact sum_oneSided_invSlope_le_of_local_sublevel h₀
    (shifted_forcingSublevelBound hg.continuous hgper hsub a) s' (fun t ht ↦ (hs' t).mp ht) hDL hDR
    (fun t ht ↦ forcing_left_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper ((hs' t).mp ht).2 (hDL t ht))
    (fun t ht ↦ forcing_right_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper ((hs' t).mp ht).2 (hDR t ht))

end Josephson

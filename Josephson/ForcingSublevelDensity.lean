module

public import Josephson.ForcingSlopeMass
import Josephson.OneSidedBesselProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-!
# The exact linear coefficient of a small sublevel set

Near each zero, the distance from the zero is comparable to the function
value with constants approaching the corresponding one-sided slope.
The compact complement of the neighborhoods has a positive gap from zero.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators Interval NNReal Topology

namespace Josephson

private theorem slope_bounds_near_zero {g : ℝ → ℝ} {t m η : ℝ} {U : Set ℝ}
    (hη : 0 < η) (hz : g t = 0) (hd : HasDerivWithinAt g m U t) :
    ∃ r > 0, ∀ y ∈ U, |y - t| < r →
      (|m| - η) * |y - t| ≤ |g y| ∧ |g y| ≤ (|m| + η) * |y - t| := by
  have hbound : ∀ᶠ y in 𝓝[U] t,
      (|m| - η) * |y - t| ≤ |g y| ∧ |g y| ≤ (|m| + η) * |y - t| := by
    filter_upwards [hd.isLittleO.bound hη] with y hy
    have herror : |g y - (y - t) * m| ≤ η * |y - t| := by
      simpa only [hz, sub_zero, smul_eq_mul, Real.norm_eq_abs] using hy
    have hupper := abs_add_le (g y - (y - t) * m) ((y - t) * m)
    rw [sub_add_cancel, abs_mul] at hupper
    have hlower := abs_add_le (-(g y - (y - t) * m)) (g y)
    rw [neg_sub, sub_add_cancel, abs_mul] at hlower
    rw [abs_sub_comm ((y - t) * m) (g y)] at hlower
    constructor <;> nlinarith only [herror, hupper, hlower]
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hbound
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨r, hr, fun y hy hdy ↦
    hsub ⟨hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hdy), hy⟩⟩

private noncomputable def sublevelWindow (dL dR : ℝ → ℝ) (δ t : ℝ) : Set ℝ :=
  Ioo (t - δ / dL t) (t + δ / dR t)

private theorem sublevelWindow_dist {dL dR : ℝ → ℝ} {δ t y r : ℝ}
    (hL : δ / dL t ≤ r) (hR : δ / dR t ≤ r) (hy : y ∈ sublevelWindow dL dR δ t) :
    |y - t| < r := by
  obtain ⟨hyL, hyR⟩ := hy
  exact abs_lt.mpr ⟨by linarith only [hyL, hL], by linarith only [hyR, hR]⟩

private theorem volume_sublevelWindows {dL dR : ℝ → ℝ} {δ r : ℝ}
    (s : Finset ℝ) (hδ : 0 < δ)
    (hsep : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → r < |t - u| / 2)
    (hd : ∀ t ∈ s, 0 < dL t ∧ 0 < dR t)
    (hsmall : ∀ t ∈ s, δ / dL t ≤ r ∧ δ / dR t ≤ r) :
    volume.real (⋃ t ∈ s, sublevelWindow dL dR δ t) =
      δ * ∑ t ∈ s, ((dL t)⁻¹ + (dR t)⁻¹) := by
  have hpair : PairwiseDisjoint (s : Set ℝ) (sublevelWindow dL dR δ) := by
    intro t ht u hu htu
    refine Set.disjoint_left.mpr (fun y hyt hyu ↦ ?_)
    have hdistL := sublevelWindow_dist (hsmall t ht).1 (hsmall t ht).2 hyt
    have hdistR := sublevelWindow_dist (hsmall u hu).1 (hsmall u hu).2 hyu
    have htriangle := abs_add_le (t - y) (y - u)
    rw [show t - y + (y - u) = t - u by ring, abs_sub_comm t y] at htriangle
    linarith only [htriangle, hsep t ht u hu htu, hdistL, hdistR]
  rw [measureReal_biUnion_finset hpair (fun _ _ ↦ measurableSet_Ioo)
    (fun _ _ ↦ by simp [sublevelWindow, Real.volume_Ioo]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hL := div_pos hδ (hd t ht).1
  have hR := div_pos hδ (hd t ht).2
  unfold sublevelWindow
  rw [Real.volume_real_Ioo_of_le (by linarith only [hL, hR])]
  simp only [div_eq_mul_inv]
  ring

private theorem zero_gap_off_windows {g : ℝ → ℝ} {a b r : ℝ}
    (hg : ContinuousOn g (Icc a b)) (s : Finset ℝ) (hr : 0 < r)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ g t = 0) :
    ∃ d > 0, ∀ y ∈ Icc a b, |g y| < d → ∃ t ∈ s, |y - t| < r := by
  let U := ⋃ t ∈ s, Metric.ball (t : ℝ) r
  let K := Icc a b \ U
  have hU : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hK : IsCompact K := isCompact_Icc.diff hU
  have hn (y : ℝ) (hy : y ∈ K) : g y ≠ 0 := by
    intro hyz
    have hmem := (hs y).mpr ⟨hy.1, hyz⟩
    exact hy.2 (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hmem, Metric.mem_ball_self hr⟩⟩)
  have hd : ∃ d > 0, ∀ y ∈ K, d ≤ |g y| := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, zero_lt_one, by simp [h]⟩
    · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn h (hg.abs.mono sdiff_subset)
      exact ⟨|g y|, abs_pos.mpr (hn y hy), fun x hx ↦ hmin hx⟩
  obtain ⟨d, hd, hcontrol⟩ := hd
  refine ⟨d, hd, fun y hy hsmall ↦ ?_⟩
  have hyU : y ∈ U := by
    by_contra hnot
    exact (not_lt_of_ge (hcontrol y ⟨hy, hnot⟩)) hsmall
  simp only [U, mem_iUnion, Metric.mem_ball, Real.dist_eq] at hyU
  obtain ⟨t, ht, hyt⟩ := hyU
  exact ⟨t, ht, hyt⟩

private theorem eventual_sublevel_volume_bracket {g mL mR : ℝ → ℝ} {a b η : ℝ}
    (hg : ContinuousOn g (Icc a b)) (s : Finset ℝ)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ g t = 0)
    (hint : ∀ t ∈ s, t ∈ Ioo a b)
    (hL : ∀ t ∈ s, HasDerivWithinAt g (mL t) (Iic t) t)
    (hR : ∀ t ∈ s, HasDerivWithinAt g (mR t) (Ici t) t)
    (hη : 0 < η) (hηsmall : ∀ t ∈ s, η < |mL t| ∧ η < |mR t|) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (∑ t ∈ s, ((|mL t| + η)⁻¹ + (|mR t| + η)⁻¹)) ≤
        (volume {y : ℝ | y ∈ Icc a b ∧ |g y| < δ}).toReal / δ ∧
      (volume {y : ℝ | y ∈ Icc a b ∧ |g y| < δ}).toReal / δ ≤
        ∑ t ∈ s, ((|mL t| - η)⁻¹ + (|mR t| - η)⁻¹) := by
  have hends : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, r < t - a ∧ r < b - t :=
    s.eventually_all.mpr fun t ht ↦
      (gt_mem_nhds (sub_pos.mpr (hint t ht).1)).and (gt_mem_nhds (sub_pos.mpr (hint t ht).2))
  have hseparate : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, ∀ u ∈ s, t ≠ u → r < |t - u| / 2 := by
    apply s.eventually_all.mpr
    intro t _
    apply s.eventually_all.mpr
    intro u _
    by_cases htu : t = u
    · simp [htu]
    · have hdist : 0 < |t - u| / 2 := by positivity
      exact (gt_mem_nhds hdist).mono fun _ hr _ ↦ hr
  have hcontrol : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ s, ∀ y, |y - t| < r →
      (y ≤ t → (|mL t| - η) * |y - t| ≤ |g y| ∧ |g y| ≤ (|mL t| + η) * |y - t|) ∧
      (t ≤ y → (|mR t| - η) * |y - t| ≤ |g y| ∧ |g y| ≤ (|mR t| + η) * |y - t|) := by
    apply s.eventually_all.mpr
    intro t ht
    obtain ⟨dL, hdL, hleft⟩ := slope_bounds_near_zero hη ((hs t).mp ht).2 (hL t ht)
    obtain ⟨dR, hdR, hright⟩ := slope_bounds_near_zero hη ((hs t).mp ht).2 (hR t ht)
    filter_upwards [gt_mem_nhds hdL, gt_mem_nhds hdR] with r hrL hrR
    intro y hy
    exact ⟨fun hyt ↦ hleft y hyt (hy.trans hrL), fun hty ↦ hright y hty (hy.trans hrR)⟩
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrends, hrsep, hrcontrol⟩ :=
    (hpos.and ((hends.and (hseparate.and hcontrol)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨gap, hgap, hLocalization⟩ := zero_gap_off_windows hg s hr hs
  let dLminus : ℝ → ℝ := fun t ↦ |mL t| - η
  let dRminus : ℝ → ℝ := fun t ↦ |mR t| - η
  let dLplus : ℝ → ℝ := fun t ↦ |mL t| + η
  let dRplus : ℝ → ℝ := fun t ↦ |mR t| + η
  have hMinusPos (t : ℝ) (ht : t ∈ s) : 0 < dLminus t ∧ 0 < dRminus t :=
    ⟨sub_pos.mpr (hηsmall t ht).1, sub_pos.mpr (hηsmall t ht).2⟩
  have hPlusPos (t : ℝ) : 0 < dLplus t ∧ 0 < dRplus t :=
    ⟨add_pos_of_nonneg_of_pos (abs_nonneg _) hη, add_pos_of_nonneg_of_pos (abs_nonneg _) hη⟩
  have hMinusWidth : ∀ᶠ δ : ℝ in 𝓝 0, ∀ t ∈ s, δ / dLminus t ≤ r ∧ δ / dRminus t ≤ r := by
    apply s.eventually_all.mpr
    intro t ht
    have hL' := gt_mem_nhds (mul_pos hr (hMinusPos t ht).1)
    have hR' := gt_mem_nhds (mul_pos hr (hMinusPos t ht).2)
    filter_upwards [hL', hR'] with δ hδL hδR using
      ⟨(div_le_iff₀ (hMinusPos t ht).1).mpr hδL.le, (div_le_iff₀ (hMinusPos t ht).2).mpr hδR.le⟩
  filter_upwards [hpos, (gt_mem_nhds hgap).filter_mono nhdsWithin_le_nhds,
    hMinusWidth.filter_mono nhdsWithin_le_nhds] with δ hδ hδgap hwidthMinus
  have hwidthPlus (t : ℝ) (ht : t ∈ s) : δ / dLplus t ≤ r ∧ δ / dRplus t ≤ r :=
    ⟨(div_le_div_of_nonneg_left hδ.le (hMinusPos t ht).1 (by dsimp [dLplus, dLminus]; linarith)).trans
        (hwidthMinus t ht).1,
      (div_le_div_of_nonneg_left hδ.le (hMinusPos t ht).2 (by dsimp [dRplus, dRminus]; linarith)).trans
        (hwidthMinus t ht).2⟩
  have hIcc (t y : ℝ) (ht : t ∈ s) (hy : |y - t| < r) : y ∈ Icc a b := by
    obtain ⟨hyL, hyR⟩ := abs_lt.mp hy
    exact ⟨by linarith only [hyL, (hrends t ht).1], by linarith only [hyR, (hrends t ht).2]⟩
  let S : Set ℝ := {y : ℝ | y ∈ Icc a b ∧ |g y| < δ}
  have hLow : (⋃ t ∈ s, sublevelWindow dLplus dRplus δ t) ⊆ S := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    have hyDist := sublevelWindow_dist (hwidthPlus t ht).1 (hwidthPlus t ht).2 hyt
    refine ⟨hIcc t y ht hyDist, ?_⟩
    obtain ⟨hyL, hyR⟩ := hyt
    rcases le_total y t with h | h
    · have hdist : |y - t| < δ / dLplus t := by
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [hyL]
      exact ((hrcontrol t ht y hyDist).1 h).2.trans_lt
        ((lt_div_iff₀' (hPlusPos t).1).mp hdist)
    · have hdist : |y - t| < δ / dRplus t := by
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith only [hyR]
      exact ((hrcontrol t ht y hyDist).2 h).2.trans_lt
        ((lt_div_iff₀' (hPlusPos t).2).mp hdist)
  have hHigh : S ⊆ ⋃ t ∈ s, sublevelWindow dLminus dRminus δ t := by
    rintro y ⟨hyIcc, hy⟩
    obtain ⟨t, ht, hyDist⟩ := hLocalization y hyIcc (hy.trans hδgap)
    simp only [mem_iUnion]
    refine ⟨t, ht, ?_⟩
    change t - δ / dLminus t < y ∧ y < t + δ / dRminus t
    rcases le_total y t with h | h
    · have hdist : |y - t| < δ / dLminus t :=
        (lt_div_iff₀' (hMinusPos t ht).1).mpr (((hrcontrol t ht y hyDist).1 h).1.trans_lt hy)
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdist
      exact ⟨by linarith only [hdist], h.trans_lt (lt_add_of_pos_right _
        (div_pos hδ (hMinusPos t ht).2))⟩
    · have hdist : |y - t| < δ / dRminus t :=
        (lt_div_iff₀' (hMinusPos t ht).2).mpr (((hrcontrol t ht y hyDist).2 h).1.trans_lt hy)
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
      exact ⟨(sub_lt_self _ (div_pos hδ (hMinusPos t ht).1)).trans_le h, by linarith only [hdist]⟩
  have hHighBound : (⋃ t ∈ s, sublevelWindow dLminus dRminus δ t) ⊆ Icc a b := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    exact hIcc t y ht (sublevelWindow_dist (hwidthMinus t ht).1 (hwidthMinus t ht).2 hyt)
  have hfinite (T : Set ℝ) (hT : T ⊆ Icc a b) : volume T ≠ ⊤ :=
    ne_of_lt ((measure_mono hT).trans_lt (by simp [Real.volume_Icc]))
  have hlowMeasure := measureReal_mono hLow (hfinite S (fun _ hy ↦ hy.1))
  have hhighMeasure := measureReal_mono hHigh (hfinite _ hHighBound)
  rw [volume_sublevelWindows s hδ hrsep (fun t _ ↦ hPlusPos t) hwidthPlus] at hlowMeasure
  rw [volume_sublevelWindows s hδ hrsep hMinusPos hwidthMinus] at hhighMeasure
  exact ⟨(le_div_iff₀ hδ).mpr (by
    simpa only [mul_comm, Measure.real, S, dLplus, dRplus] using hlowMeasure),
    (div_le_iff₀ hδ).mpr (by
      simpa only [mul_comm, Measure.real, S, dLminus, dRminus] using hhighMeasure)⟩

private theorem tendsto_regularized_slope_mass {mL mR : ℝ → ℝ} (s : Finset ℝ)
    (hL₀ : ∀ t ∈ s, mL t ≠ 0) (hR₀ : ∀ t ∈ s, mR t ≠ 0) :
    Tendsto (fun η : ℝ ↦ ∑ t ∈ s, ((|mL t| + η)⁻¹ + (|mR t| + η)⁻¹))
      (𝓝 (0 : ℝ)) (𝓝 (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹))) := by
  apply tendsto_finsetSum
  intro t ht
  have hc (m : ℝ) (hm : m ≠ 0) : Tendsto (fun η : ℝ ↦ (|m| + η)⁻¹) (𝓝 0) (𝓝 |m|⁻¹) := by
    have h : ContinuousAt (fun η : ℝ ↦ (|m| + η)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by
        simpa only [Pi.add_apply, id_eq, add_zero, abs_ne_zero] using hm)
    simpa only [add_zero] using h.tendsto
  exact (hc _ (hL₀ t ht)).add (hc _ (hR₀ t ht))

/-- The measure of a small open sublevel set in a compact interval, divided by
its threshold, converges to the sum of the reciprocal absolute one-sided
slopes at its interior zeros. -/
theorem tendsto_sublevel_volume_div {g mL mR : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (s : Finset ℝ)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ g t = 0)
    (hint : ∀ t ∈ s, t ∈ Ioo a b)
    (hL : ∀ t ∈ s, HasDerivWithinAt g (mL t) (Iic t) t)
    (hR : ∀ t ∈ s, HasDerivWithinAt g (mR t) (Ici t) t)
    (hL₀ : ∀ t ∈ s, mL t ≠ 0) (hR₀ : ∀ t ∈ s, mR t ≠ 0) :
    Tendsto (fun δ : ℝ ↦ (volume {y : ℝ | y ∈ Icc a b ∧ |g y| < δ}).toReal / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹))) := by
  let M : ℝ := ∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹)
  have hLo := tendsto_regularized_slope_mass s hL₀ hR₀
  have hHi : Tendsto (fun η : ℝ ↦ ∑ t ∈ s, ((|mL t| - η)⁻¹ + (|mR t| - η)⁻¹))
      (𝓝 (0 : ℝ)) (𝓝 M) := by
    have hneg : Tendsto (fun η : ℝ ↦ -η) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    exact (hLo.comp hneg).congr (fun η ↦ by simp only [Function.comp_apply, sub_eq_add_neg])
  have hsmall : ∀ᶠ η : ℝ in 𝓝 0, ∀ t ∈ s, η < |mL t| ∧ η < |mR t| :=
    s.eventually_all.mpr fun t ht ↦
      (gt_mem_nhds (abs_pos.mpr (hL₀ t ht))).and (gt_mem_nhds (abs_pos.mpr (hR₀ t ht)))
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo : ∀ᶠ η : ℝ in 𝓝 0, M - ε < ∑ t ∈ s, ((|mL t| + η)⁻¹ + (|mR t| + η)⁻¹) :=
    hLo.eventually (lt_mem_nhds (sub_lt_self _ hε))
  have hhi : ∀ᶠ η : ℝ in 𝓝 0, (∑ t ∈ s, ((|mL t| - η)⁻¹ + (|mR t| - η)⁻¹)) < M + ε :=
    hHi.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨η, hη, hηsmall, hloη, hhiη⟩ :=
    (hpos.and ((hsmall.and (hlo.and hhi)).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_sublevel_volume_bracket hg s hs hint hL hR hη hηsmall] with δ hδ
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hloη, hδ.1], by linarith only [hhiη, hδ.2]⟩

/-- The real measure of a periodic sublevel set over one period is invariant
under translation of the endpoints. Adding an endpoint leaves the measure
unchanged. -/
theorem forcing_sublevel_measure_eq_shifted {g : ℝ → ℝ} (hg : Continuous g)
    (hgper : Periodic g period) (a δ : ℝ) :
    (volume.restrict (Ioc (0 : ℝ) period)).real {t : ℝ | |g t| < δ} =
      (volume {t : ℝ | t ∈ Icc a (a + period) ∧ |g t| < δ}).toReal := by
  let low : Set ℝ := {t : ℝ | |g t| < δ}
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
  have hEq : (volume.restrict (Ioc (0 : ℝ) period)).real low =
      (volume.restrict (Ioc a (a + period))).real low := by
    rw [← heq period_pos.le, ← heq (le_add_of_nonneg_right period_pos.le)]
    simpa only [zero_add] using (hf.intervalIntegral_add_eq a 0).symm
  rw [hEq, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    measureReal_restrict_apply' measurableSet_Icc, inter_comm]
  rfl

/-- In a full period, both one-sided slopes contribute at every zero,
including at the initial point when it is a zero. The linear sublevel bound
forces every existing one-sided slope to be nonzero. -/
theorem tendsto_oneSided_forcing_sublevel_density {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hg : LipschitzWith L g)
    (hsub : ForcingSublevelBound g L₀ L₃) (hgper : Periodic g period) (s : Finset ℝ)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0)
    (hL : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t)
    (hR : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Ici t) t) :
    Tendsto (fun δ : ℝ ↦ (volume.restrict (Ioc (0 : ℝ) period)).real
      {t : ℝ | |g t| < δ} / δ) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ t ∈ s, ((|derivWithin g (Iic t) t|)⁻¹ + (|derivWithin g (Ici t) t|)⁻¹))) := by
  obtain ⟨a, ha, hga, _⟩ := exists_nonzero_period_start_of_sublevel hg h₀ hsub hgper
  obtain ⟨s', hsIcc, hsIoo⟩ :=
    exists_forcingZeros_shifted_finset hg h₀ hsub hgper (Ioo_subset_Icc_self ha) hga
  let mL : ℝ → ℝ := fun t ↦ derivWithin g (Iic t) t
  let mR : ℝ → ℝ := fun t ↦ derivWithin g (Ici t) t
  have hDL (t : ℝ) (ht : t ∈ s') : HasDerivWithinAt g (mL t) (Iic t) t :=
    (hL t ((hsIcc t).mp ht).2).hasDerivWithinAt
  have hDR (t : ℝ) (ht : t ∈ s') : HasDerivWithinAt g (mR t) (Ici t) t :=
    (hR t ((hsIcc t).mp ht).2).hasDerivWithinAt
  have hL₀ (t : ℝ) (ht : t ∈ s') : mL t ≠ 0 :=
    forcing_left_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper ((hsIcc t).mp ht).2 (hDL t ht)
  have hR₀ (t : ℝ) (ht : t ∈ s') : mR t ≠ 0 :=
    forcing_right_derivative_ne_zero_of_sublevel h₀ h₃ hsub hgper ((hsIcc t).mp ht).2 (hDR t ht)
  have hmass : Periodic (fun t ↦ (|mL t|)⁻¹ + (|mR t|)⁻¹) period := by
    intro t
    simp only [mL, mR, periodic_derivWithin_Iic hgper t, periodic_derivWithin_Ici hgper t]
  change Tendsto _ _ (𝓝 (∑ t ∈ s, ((|mL t|)⁻¹ + (|mR t|)⁻¹)))
  rw [sum_periodic_forcingZeros_eq_shifted hgper hmass ha hga hs hsIoo]
  refine (tendsto_sublevel_volume_div hg.continuous.continuousOn s' hsIcc
    (fun t ht ↦ ((hsIoo t).mp ht).1) hDL hDR hL₀ hR₀).congr (fun δ ↦ ?_)
  rw [forcing_sublevel_measure_eq_shifted hg.continuous hgper a δ]

end Josephson

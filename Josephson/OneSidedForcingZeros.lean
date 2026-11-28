module

public import Josephson.ForcingZeroFiniteness
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! Period representatives for the zeros of a Lipschitz forcing. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Josephson

/-- A period can start away from the zeros using only the Lipschitz and sublevel bounds. -/
theorem exists_nonzero_period_start_of_sublevel {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) :
    ∃ a ∈ Ioo (0 : ℝ) period, g a ≠ 0 ∧ g (a + period) ≠ 0 := by
  have hfinite := finite_forcingZeros_of_forcingSublevelBound hg h₀ hsub
  obtain ⟨a, ha, hna⟩ := (Ioo_infinite period_pos).exists_notMem_finite hfinite
  have hga : g a ≠ 0 := fun hz ↦ hna ⟨Ioo_subset_Icc_self ha, hz⟩
  exact ⟨a, ha, hga, by simpa only [hgper a] using hga⟩

/-- The canonical half-open period contains a finite set of zeros. -/
theorem exists_forcingZeros_canonical_finset {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (hsub : ForcingSublevelBound g L₀ L₃) :
    ∃ s : Finset ℝ, ∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0 := by
  have hfinite := finite_forcingZeros_of_forcingSublevelBound hg h₀ hsub
  have hhalf : {t : ℝ | t ∈ Ico 0 period ∧ g t = 0}.Finite :=
    hfinite.subset fun _ h ↦ ⟨Ico_subset_Icc_self h.1, h.2⟩
  exact ⟨hhalf.toFinset, fun _ ↦ hhalf.mem_toFinset⟩

/-- A translated period with initial point in the canonical period has finitely many zeros. -/
theorem finite_forcingZeros_shifted_period {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ a : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (ha : a ∈ Icc (0 : ℝ) period) :
    {t : ℝ | t ∈ Icc a (a + period) ∧ g t = 0}.Finite := by
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) period ∧ g t = 0}
  have hS : S.Finite := finite_forcingZeros_of_forcingSublevelBound hg h₀ hsub
  refine (hS.union (hS.image (fun t : ℝ ↦ t + period))).subset ?_
  rintro t ⟨ht, htz⟩
  by_cases htT : t ≤ period
  · exact Or.inl ⟨⟨ha.1.trans ht.1, htT⟩, htz⟩
  · refine Or.inr ⟨t - period, ⟨⟨sub_nonneg.mpr (le_of_not_ge htT), ?_⟩, ?_⟩,
      sub_add_cancel _ _⟩
    · exact (sub_le_iff_le_add.mpr ht.2).trans ha.2
    · simpa only [sub_add_cancel, htz] using (hgper (t - period)).symm

/-- The closed and open period have the same finite zero set when the endpoints are nonzero. -/
theorem exists_forcingZeros_shifted_finset {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ a : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (ha : a ∈ Icc (0 : ℝ) period) (hga : g a ≠ 0) :
    ∃ s : Finset ℝ,
      (∀ t : ℝ, t ∈ s ↔ t ∈ Icc a (a + period) ∧ g t = 0) ∧
      (∀ t : ℝ, t ∈ s ↔ t ∈ Ioo a (a + period) ∧ g t = 0) := by
  have hfinite := finite_forcingZeros_shifted_period hg h₀ hsub hgper ha
  have hgb : g (a + period) ≠ 0 := by simpa only [hgper a] using hga
  refine ⟨hfinite.toFinset, fun _ ↦ hfinite.mem_toFinset, fun t ↦ ?_⟩
  rw [hfinite.mem_toFinset]
  constructor
  · rintro ⟨ht, hz⟩
    exact ⟨⟨lt_of_le_of_ne ht.1 (fun h ↦ hga (h ▸ hz)),
      lt_of_le_of_ne ht.2 (fun h ↦ hgb (h ▸ hz))⟩, hz⟩
  · rintro ⟨ht, hz⟩
    exact ⟨Ioo_subset_Icc_self ht, hz⟩

/-- Summing a periodic function over the zeros gives the same result on the canonical
period and on a shifted period whose endpoints are away from the zeros. -/
theorem sum_periodic_forcingZeros_eq_shifted {M : Type*} [AddCommMonoid M]
    {g : ℝ → ℝ} {f : ℝ → M} (hgper : Periodic g period) (hfper : Periodic f period)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) period) (hga : g a ≠ 0)
    {s s' : Finset ℝ} (hs : ∀ t, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0)
    (hs' : ∀ t, t ∈ s' ↔ t ∈ Ioo a (a + period) ∧ g t = 0) :
    (∑ t ∈ s, f t) = ∑ t ∈ s', f t := by
  classical
  let shift : ℝ → ℝ := fun t ↦ if t < a then t + period else t
  let unshift : ℝ → ℝ := fun t ↦ if period ≤ t then t - period else t
  have hforward (t : ℝ) (ht : t ∈ s) : shift t ∈ s' := by
    obtain ⟨ht, htz⟩ := (hs t).mp ht
    apply (hs' _).mpr
    by_cases h : t < a
    · simp only [shift, ite_eq_left h, hgper t, htz, and_true]
      exact ⟨by linarith only [ha.2, ht.1], by linarith only [h]⟩
    · simp only [shift, ite_eq_right h, htz, and_true]
      have hne : a ≠ t := fun e ↦ hga (e ▸ htz)
      exact ⟨lt_of_le_of_ne (le_of_not_gt h) hne, by linarith only [ht.2, ha.1]⟩
  have hbackward (t : ℝ) (ht : t ∈ s') : unshift t ∈ s := by
    obtain ⟨ht, htz⟩ := (hs' t).mp ht
    apply (hs _).mpr
    by_cases h : period ≤ t
    · simp only [unshift, ite_eq_left h]
      refine ⟨⟨sub_nonneg.mpr h, by linarith only [ht.2, ha.2]⟩, ?_⟩
      simpa only [sub_add_cancel, htz] using (hgper (t - period)).symm
    · simp only [unshift, ite_eq_right h, htz, and_true]
      exact ⟨ha.1.le.trans ht.1.le, lt_of_not_ge h⟩
  refine Finset.sum_bij' (fun t _ ↦ shift t) (fun t _ ↦ unshift t) hforward hbackward ?_ ?_ ?_
  · intro t ht
    have ht' := ((hs t).mp ht).1
    by_cases h : t < a
    · have hT : period ≤ t + period := by linarith only [ht'.1]
      simp only [shift, ite_eq_left h, unshift, ite_eq_left hT, add_sub_cancel_right]
    · simp only [shift, ite_eq_right h, unshift, ite_eq_right ht'.2.not_ge]
  · intro t ht
    have ht' := ((hs' t).mp ht).1
    by_cases h : period ≤ t
    · have ha' : t - period < a := by linarith only [ht'.2]
      simp only [unshift, ite_eq_left h, shift, ite_eq_left ha', sub_add_cancel]
    · simp only [unshift, ite_eq_right h, shift, ite_eq_right ht'.1.not_gt]
  · intro t _
    by_cases h : t < a
    · simp only [shift, ite_eq_left h, hfper t]
    · simp only [shift, ite_eq_right h]

private theorem abs_slope_ge_of_window {g : ℝ → ℝ} {L₀ L₃ t m d : ℝ} {U : Set ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hd : 0 < d) (hz : g t = 0) (hderiv : HasDerivWithinAt g m U t)
    (hwindow : ∀ r : ℝ, 0 < r → r < d → ∃ l u : ℝ, u - l = r ∧
      ∀ y ∈ Ioo l u, y ∈ U ∧ y ∈ Ioc 0 period ∧ |y - t| < r) :
    1 / L₃ ≤ |m| := by
  by_contra! hm
  obtain ⟨η, hηm, hη₃⟩ := exists_between hm
  have hη := (abs_nonneg m).trans_lt hηm
  have hsmall : ∀ᶠ y in 𝓝[U] t, |g y| ≤ η * |y - t| := by
    filter_upwards [hderiv.isLittleO.bound (sub_pos.mpr hηm)] with y hy
    have hy' : |g y - (y - t) * m| ≤ (η - |m|) * |y - t| := by
      simpa only [hz, sub_zero, smul_eq_mul, Real.norm_eq_abs] using hy
    calc
      |g y| = |(g y - (y - t) * m) + (y - t) * m| := by rw [sub_add_cancel]
      _ ≤ |g y - (y - t) * m| + |(y - t) * m| := abs_add_le _ _
      _ ≤ (η - |m|) * |y - t| + |y - t| * |m| := by
        rw [abs_mul]
        exact add_le_add_left hy' _
      _ = η * |y - t| := by ring
  obtain ⟨V, hV, hsmallV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hsmall
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r, hr, hrmin⟩ := exists_between
    (show 0 < min δ (min d ((1 / L₀) / η)) by positivity)
  have hrδ := hrmin.trans_le (min_le_left _ _)
  have hrd := hrmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : η * r < 1 / L₀ := (lt_div_iff₀' hη).mp
    (hrmin.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨l, u, hlu, hwin⟩ := hwindow r hr hrd
  let low : Set ℝ := {y : ℝ | |g y| < η * r}
  have hle : Ioo l u ⊆ low ∩ Ioc 0 period := by
    intro y hy
    obtain ⟨hyU, hyI, hyd⟩ := hwin y hy
    have hyB : y ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hyd.trans hrδ
    have hgy : |g y| ≤ η * |y - t| := hsmallV ⟨hball hyB, hyU⟩
    exact ⟨hgy.trans_lt (mul_lt_mul_of_pos_left hyd hη), hyI⟩
  have hfinite : volume (low ∩ Ioc 0 period) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioc]))
  have hlower := measureReal_mono hle hfinite
  rw [Real.volume_real_Ioo_of_le (by linarith only [hlu, hr]), hlu,
    ← measureReal_restrict_apply' measurableSet_Ioc] at hlower
  have hrle := hlower.trans (hsub (η * r) (mul_pos hη hr) hrε)
  have hcoef : L₃ * η < 1 := (lt_div_iff₀' h₃).mp hη₃
  have hcontra := mul_lt_mul_of_pos_right hcoef hr
  rw [mul_assoc, one_mul] at hcontra
  exact hrle.not_gt hcontra

private theorem shift_derivative_to_period {g : ℝ → ℝ} {U : ℝ → Set ℝ} {t m : ℝ}
    (hgper : Periodic g period) (hmap : ∀ x c, MapsTo (fun y ↦ y + c) (U x) (U (x + c)))
    (n : ℤ) (hz : g t = 0) (hderiv : HasDerivWithinAt g m (U t) t) :
    g (t - (n : ℝ) * period) = 0 ∧
      HasDerivWithinAt g m (U (t - (n : ℝ) * period)) (t - (n : ℝ) * period) := by
  let c := (n : ℝ) * period
  let r := t - c
  have hrt : t = r + c := (sub_add_cancel _ _).symm
  have hper (y : ℝ) : g (y + c) = g y := (hgper.int_mul n) y
  have hrg : g r = 0 := by rw [← hper r, ← hrt, hz]
  have hderiv' := hderiv.comp_of_eq r ((hasDerivAt_id' r).add_const c).hasDerivWithinAt
    (hrt ▸ hmap r c) hrt
  have heq : g ∘ (fun y : ℝ ↦ y + c) = g := funext hper
  exact ⟨hrg, by simpa only [heq, mul_one] using hderiv'⟩

/-- At a zero, a right derivative has magnitude at least the reciprocal
of the linear sublevel constant. -/
theorem forcing_right_derivative_abs_ge_of_sublevel {g : ℝ → ℝ} {L₀ L₃ t m : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (hz : g t = 0) (hderiv : HasDerivWithinAt g m (Ici t) t) :
    1 / L₃ ≤ |m| := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico period_pos t (0 : ℝ)
  let x := t - (n : ℝ) * period
  have hx : x ∈ Ico (0 : ℝ) period := by simpa only [x, zsmul_eq_mul, zero_add] using hn
  obtain ⟨hzero, hderiv'⟩ := shift_derivative_to_period (U := Ici) hgper
    (fun _ _ _ hy ↦ add_le_add_left hy _) n hz hderiv
  refine abs_slope_ge_of_window h₀ h₃ hsub (sub_pos.mpr hx.2) hzero hderiv' ?_
  intro r _ hrd
  refine ⟨x, x + r, add_sub_cancel_left _ _, fun y hy ↦ ?_⟩
  have hyx : 0 < y - x := sub_pos.mpr hy.1
  refine ⟨hy.1.le, ⟨hx.1.trans_lt hy.1, ?_⟩, ?_⟩
  · linarith only [hy.2, hrd]
  · rw [abs_of_pos hyx]
    linarith only [hy.2]

/-- At a zero, a left derivative has magnitude at least the reciprocal
of the linear sublevel constant. -/
theorem forcing_left_derivative_abs_ge_of_sublevel {g : ℝ → ℝ} {L₀ L₃ t m : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (hz : g t = 0) (hderiv : HasDerivWithinAt g m (Iic t) t) :
    1 / L₃ ≤ |m| := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ioc period_pos t (0 : ℝ)
  let x := t - (n : ℝ) * period
  have hx : x ∈ Ioc (0 : ℝ) period := by simpa only [x, zsmul_eq_mul, zero_add] using hn
  obtain ⟨hzero, hderiv'⟩ := shift_derivative_to_period (U := Iic) hgper
    (fun _ _ _ hy ↦ add_le_add_left hy _) n hz hderiv
  refine abs_slope_ge_of_window h₀ h₃ hsub hx.1 hzero hderiv' ?_
  intro r _ hrd
  refine ⟨x - r, x, by ring, fun y hy ↦ ?_⟩
  have hyx : y - x < 0 := sub_neg.mpr hy.2
  refine ⟨hy.2.le, ⟨by linarith only [hy.1, hrd], hy.2.le.trans hx.2⟩, ?_⟩
  rw [abs_of_neg hyx]
  linarith only [hy.1]

/-- An existing right derivative at a zero cannot vanish under the sublevel bound. -/
theorem forcing_right_derivative_ne_zero_of_sublevel {g : ℝ → ℝ} {L₀ L₃ t m : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (hz : g t = 0) (hderiv : HasDerivWithinAt g m (Ici t) t) : m ≠ 0 := by
  exact abs_pos.mp ((one_div_pos.mpr h₃).trans_le
    (forcing_right_derivative_abs_ge_of_sublevel h₀ h₃ hsub hgper hz hderiv))

/-- An existing left derivative at a zero cannot vanish under the sublevel bound. -/
theorem forcing_left_derivative_ne_zero_of_sublevel {g : ℝ → ℝ} {L₀ L₃ t m : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hgper : Periodic g period) (hz : g t = 0) (hderiv : HasDerivWithinAt g m (Iic t) t) : m ≠ 0 := by
  exact abs_pos.mp ((one_div_pos.mpr h₃).trans_le
    (forcing_left_derivative_abs_ge_of_sublevel h₀ h₃ hsub hgper hz hderiv))

end Josephson

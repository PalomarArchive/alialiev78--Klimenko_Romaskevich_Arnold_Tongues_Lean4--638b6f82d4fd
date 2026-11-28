module

public import Josephson.Rotation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The two boundary phases

The relative sine of two trajectories satisfies a scalar linear equation.
Its multiplicative law gives the projective cross-ratio comparison on an
arc between two fixed points. Time reversal then singles out 0 and π.
-/

@[expose] public section

open Real Set Function intervalIntegral
open scoped Interval Topology

namespace Josephson

private noncomputable def path (a b μ x₀ : ℝ) : ℝ → ℝ :=
  Classical.choose (exists_trajectory a b μ x₀)

private theorem path_spec (a b μ x₀ : ℝ) :
    IsTrajectory a b μ (path a b μ x₀) ∧ path a b μ x₀ 0 = x₀ :=
  Classical.choose_spec (exists_trajectory a b μ x₀)

private theorem path_shift (a b μ x₀ : ℝ) :
    EqOn (path a b μ (x₀ + period)) (fun t ↦ path a b μ x₀ t + period) (Icc 0 period) := by
  obtain ⟨hx, hx₀⟩ := path_spec a b μ x₀
  obtain ⟨hy, hy₀⟩ := path_spec a b μ (x₀ + period)
  have hw : IsTrajectory a b μ (fun t ↦ path a b μ x₀ t + period) := by
    intro t ht
    simpa only [period, cos_add_two_pi] using (hx t ht).add_const period
  exact trajectory_unique hy hw (hy₀.trans (congrArg (· + period) hx₀).symm)

noncomputable def sineWeight (a b μ x₀ : ℝ) : ℝ :=
  exp (-(1 / (2 * μ)) * ∫ t in (0 : ℝ)..period,
    sin (Classical.choose (exists_trajectory a b μ x₀) t))

theorem sineWeight_shift (a b μ x₀ : ℝ) :
    sineWeight a b μ (x₀ + period) = sineWeight a b μ x₀ := by
  unfold sineWeight
  congr 2
  apply integral_congr
  intro t ht
  rw [uIcc_of_le period_pos.le] at ht
  change sin (path a b μ (x₀ + period) t) = sin (path a b μ x₀ t)
  rw [path_shift a b μ x₀ ht]
  exact sin_add_two_pi _

theorem sin_difference (a b μ x₀ y₀ : ℝ) :
    sin ((poincare a b μ x₀ - poincare a b μ y₀) / 2) =
      sineWeight a b μ x₀ * sineWeight a b μ y₀ * sin ((x₀ - y₀) / 2) := by
  let x := path a b μ x₀
  let y := path a b μ y₀
  obtain ⟨hx, hx₀⟩ := path_spec a b μ x₀
  obtain ⟨hy, hy₀⟩ := path_spec a b μ y₀
  let A : ℝ → ℝ := fun t ↦ (1 / (2 * μ)) * (sin (x t) + sin (y t))
  let B : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, A s
  let S : ℝ → ℝ := fun t ↦ sin ((x t - y t) / 2)
  have hAc : ContinuousOn A (Icc 0 period) :=
    continuousOn_const.mul ((continuous_sin.comp_continuousOn hx.continuousOn).add
      (continuous_sin.comp_continuousOn hy.continuousOn))
  have hI : IntervalIntegrable A MeasureTheory.volume 0 period :=
    hAc.intervalIntegrable_of_Icc period_pos.le
  have hSc : ContinuousOn S (Icc 0 period) :=
    continuous_sin.comp_continuousOn ((hx.continuousOn.sub hy.continuousOn).div_const 2)
  have hB (t : ℝ) (ht : t ∈ Ioo 0 period) : HasDerivAt B (A t) t := by
    have hAt : ContinuousAt A t :=
      (hAc t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact integral_hasDerivAt_right (hI.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le period_pos.le]; exact Ioo_subset_Icc_self ht)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hAc.mono Ioo_subset_Icc_self) t ht) hAt
  have hS (t : ℝ) (ht : t ∈ Ioo 0 period) : HasDerivAt S (-(A t) * S t) t := by
    have h₁ := (hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h₂ := (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert (((h₁.sub h₂).div_const 2).sin) using 1
    have e₁ : sin (x t) + sin (y t) =
        2 * sin ((x t + y t) / 2) * cos ((x t - y t) / 2) := sin_add_sin ..
    have e₂ : cos (x t) - cos (y t) =
        -2 * sin ((x t + y t) / 2) * sin ((x t - y t) / 2) := cos_sub_cos ..
    change -(A t) * S t = _
    dsimp only [A, S]
    change -(1 / (2 * μ) * (sin (x t) + sin (y t))) * sin ((x t - y t) / 2) =
      cos ((x t - y t) / 2) *
        ((a / μ + b / μ * cos t + (1 / μ) * cos (x t) -
          (a / μ + b / μ * cos t + (1 / μ) * cos (y t))) / 2)
    rw [e₁, show a / μ + b / μ * cos t + 1 / μ * cos (x t) -
        (a / μ + b / μ * cos t + 1 / μ * cos (y t)) =
          (1 / μ) * (cos (x t) - cos (y t)) by ring, e₂]
    by_cases hμ : μ = 0
    · simp [hμ]
    · field_simp
  have hprod : (∫ _ in (0 : ℝ)..period, (0 : ℝ)) = exp (B period) * S period - exp (B 0) * S 0 := by
    have hBc : ContinuousOn B (Icc 0 period) := by
      rw [← uIcc_of_le period_pos.le]
      exact continuousOn_primitive_interval' hI left_mem_uIcc
    apply integral_eq_sub_of_hasDerivAt_of_le (f := fun t ↦ exp (B t) * S t)
      (f' := fun _ ↦ (0 : ℝ)) period_pos.le
      ((continuous_exp.comp_continuousOn hBc).mul hSc)
      (hint := continuous_const.intervalIntegrable _ _)
    intro t ht
    convert ((hB t ht).exp.mul (hS t ht)) using 1
    ring
  rw [integral_zero, show B 0 = 0 by simp [B], exp_zero, one_mul] at hprod
  have hxT := poincare_eq hx hx₀
  have hyT := poincare_eq hy hy₀
  have hst : S period = exp (-B period) * S 0 := by
    rw [mul_comm, exp_neg, ← div_eq_mul_inv]
    apply (eq_div_iff (exp_pos (B period)).ne').mpr
    rw [mul_comm]
    exact sub_eq_zero.mp hprod.symm
  have hBw : exp (-B period) = sineWeight a b μ x₀ * sineWeight a b μ y₀ := by
    have ix : IntervalIntegrable (fun t ↦ sin (x t)) MeasureTheory.volume 0 period :=
      (continuous_sin.comp_continuousOn hx.continuousOn).intervalIntegrable_of_Icc period_pos.le
    have iy : IntervalIntegrable (fun t ↦ sin (y t)) MeasureTheory.volume 0 period :=
      (continuous_sin.comp_continuousOn hy.continuousOn).intervalIntegrable_of_Icc period_pos.le
    unfold B A sineWeight
    rw [integral_const_mul, integral_add ix iy, ← exp_add]
    congr 1
    change -(1 / (2 * μ) * ((∫ t in (0 : ℝ)..period, sin (x t)) +
      (∫ t in (0 : ℝ)..period, sin (y t)))) =
      -(1 / (2 * μ)) * (∫ t in (0 : ℝ)..period, sin (x t)) +
        -(1 / (2 * μ)) * (∫ t in (0 : ℝ)..period, sin (y t))
    ring
  have hxP : x period = poincare a b μ x₀ := hxT.symm
  have hyP : y period = poincare a b μ y₀ := hyT.symm
  change sin ((x period - y period) / 2) =
    exp (-B period) * sin ((path a b μ x₀ 0 - path a b μ y₀ 0) / 2) at hst
  rwa [hxP, hyP, hx₀, hy₀, hBw] at hst

private theorem returns_reflect {a b μ x₀ : ℝ} {k : ℤ} (h : Returns b μ k x₀ a) :
    Returns b μ k (-x₀) a := by
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  have hxT : x period = x₀ + period * (k : ℝ) := (poincare_eq hx hx₀).symm.trans h
  let f : ℝ → ℝ := fun t ↦ period - t
  let y : ℝ → ℝ := fun t ↦ period * (k : ℝ) - x (f t)
  have hmap : MapsTo f (Icc 0 period) (Icc 0 period) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, by dsimp [f]; linarith [ht.1]⟩
  have hy : IsTrajectory a b μ y := by
    intro t ht
    have hf : HasDerivWithinAt f (-1) (Icc 0 period) t :=
      ((hasDerivAt_id t).const_sub period).hasDerivWithinAt
    have hdc := ((hx (f t) (hmap ht)).comp t hf hmap).const_sub (period * (k : ℝ))
    have hcos (u : ℝ) : cos (period * (k : ℝ) - u) = cos u := by
      rw [show period * (k : ℝ) - u = -u + (k : ℝ) * (2 * π) by unfold period; ring,
        cos_add_int_mul_two_pi, cos_neg]
    change HasDerivWithinAt y (a / μ + b / μ * cos t +
      1 / μ * cos (period * (k : ℝ) - x (f t))) (Icc 0 period) t
    rw [hcos]
    simpa only [y, f, period, Function.comp_apply, cos_two_pi_sub, mul_neg, mul_one, neg_neg] using hdc
  have hy₀ : y 0 = -x₀ := by
    dsimp [y, f]
    rw [sub_zero, hxT]
    ring
  unfold Returns
  rw [poincare_eq hy hy₀]
  dsimp [y, f]
  rw [sub_self, hx₀]
  ring

private theorem shift_return {a b μ x₀ : ℝ} {k : ℤ} (h : Returns b μ k x₀ a) (n : ℤ) :
    Returns b μ k (x₀ + (n : ℝ) * period) a := by
  let D : ℝ → ℝ := fun y ↦ poincare a b μ y - y
  have hd : Periodic D period := by
    intro y
    dsimp [D]
    rw [poincare_add_period]
    ring
  have hd' : D x₀ = period * (k : ℝ) := by change poincare a b μ x₀ - x₀ = _; rw [h]; ring
  unfold Returns
  have hper := (hd.int_mul n) x₀
  change poincare a b μ (x₀ + (n : ℝ) * period) - (x₀ + (n : ℝ) * period) = D x₀ at hper
  rw [hd'] at hper
  linarith

private theorem arc_displacement {a b μ α β y : ℝ} {k : ℤ}
    (ha : Returns b μ k α a) (hb : Returns b μ k β a)
    (hspan : β < α + period) (hy₁ : α < y) (hy₂ : y < β) :
    (poincare a b μ y > y + period * (k : ℝ) →
      sineWeight a b μ β < sineWeight a b μ α) ∧
    (poincare a b μ y < y + period * (k : ℝ) →
      sineWeight a b μ α < sineWeight a b μ β) := by
  let Y := poincare a b μ y - period * (k : ℝ)
  let S := sineWeight a b μ
  have hY₁ : α < Y := by
    have h := poincare_strictMono a b μ hy₁
    change poincare a b μ α = α + period * (k : ℝ) at ha
    rw [ha] at h
    unfold Y
    linarith
  have hY₂ : Y < β := by
    have h := poincare_strictMono a b μ hy₂
    change poincare a b μ β = β + period * (k : ℝ) at hb
    rw [hb] at h
    unfold Y
    linarith
  have hA : sin ((Y - α) / 2) = S y * S α * sin ((y - α) / 2) := by
    have h := sin_difference a b μ y α
    change poincare a b μ α = α + period * (k : ℝ) at ha
    rw [ha, show poincare a b μ y - (α + period * (k : ℝ)) = Y - α by unfold Y; ring] at h
    exact h
  have hB : sin ((β - Y) / 2) = S β * S y * sin ((β - y) / 2) := by
    have h := sin_difference a b μ β y
    change poincare a b μ β = β + period * (k : ℝ) at hb
    rw [hb, show β + period * (k : ℝ) - poincare a b μ y = β - Y by unfold Y; ring] at h
    exact h
  have hi : sin ((Y - y) / 2) * sin ((β - α) / 2) =
      sin ((Y - α) / 2) * sin ((β - y) / 2) -
      sin ((y - α) / 2) * sin ((β - Y) / 2) := by
    rw [show (β - α) / 2 = (y - α) / 2 + (β - y) / 2 by ring,
      show (Y - α) / 2 = (Y - y) / 2 + (y - α) / 2 by ring,
      show (β - Y) / 2 = (β - y) / 2 - (Y - y) / 2 by ring,
      sin_add, sin_add, sin_sub]
    ring
  rw [hA, hB] at hi
  have hbnd : β - α < 2 * π := by unfold period at hspan; linarith
  have hpos (u : ℝ) (h₁ : 0 < u) (h₂ : u < β - α ∨ u = β - α) :
      0 < sin (u / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by rcases h₂ with h | h <;> linarith)
  have H₁ := hpos (β - α) (by linarith) (Or.inr rfl)
  have H₂ := hpos (y - α) (by linarith) (Or.inl (by linarith))
  have H₃ := hpos (β - y) (by linarith) (Or.inl (by linarith))
  have H₄ : 0 < S y := exp_pos _
  have he : sin ((Y - y) / 2) * sin ((β - α) / 2) =
      (S α - S β) * (S y * sin ((y - α) / 2) * sin ((β - y) / 2)) := by
    rw [hi]
    ring
  have H : 0 < S y * sin ((y - α) / 2) * sin ((β - y) / 2) := by positivity
  constructor
  · intro hh
    have hsin := hpos (Y - y) (by unfold Y; linarith) (Or.inl (by linarith))
    have hm := mul_pos hsin H₁
    rw [he] at hm
    exact sub_pos.mp (pos_of_mul_pos_left hm H.le)
  · intro hh
    have hsin : sin ((Y - y) / 2) < 0 := sin_neg_of_neg_of_neg_pi_lt
      (by unfold Y; linarith) (by linarith)
    have hm := mul_neg_of_neg_of_pos hsin H₁
    rw [he] at hm
    exact sub_neg.mp (neg_of_mul_neg_left hm H.le)

private theorem return_window {a b μ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (h : ∃ x₀, Returns b μ k x₀ a) :
    a ∈ Icc (min (phaseBias b μ k 0) (phaseBias b μ k π))
      (max (phaseBias b μ k 0) (phaseBias b μ k π)) := by
  obtain ⟨x, hx⟩ := h
  let X := x - (⌊x / period⌋ : ℝ) * period
  have hX : Returns b μ k X a := by
    simpa [X, sub_eq_add_neg] using shift_return hx (-⌊x / period⌋)
  have hX₀ : 0 ≤ X := Int.sub_floor_div_mul_nonneg x period_pos
  have hXT : X < period := Int.sub_floor_div_mul_lt x period_pos
  let A₀ := phaseBias b μ k 0
  let Aπ := phaseBias b μ k π
  have ha₀ : Returns b μ k 0 A₀ := phaseBias_returns hμ b k 0
  have haπ : Returns b μ k π Aπ := phaseBias_returns hμ b k π
  have phase_unique {y : ℝ} (hy : Returns b μ k y a) :
      a = phaseBias b μ k y := by
    apply (poincare_bias_strictMono hμ b y).injective
    exact hy.trans (phaseBias_returns hμ b k y).symm
  rcases eq_or_lt_of_le hX₀ with h₀ | h₀
  · rw [← h₀] at hX
    rw [phase_unique hX]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  by_cases he : X = π
  · rw [he] at hX
    rw [phase_unique hX]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hreflect {z : ℝ} (h : Returns b μ k z a) : Returns b μ k (period - z) a := by
    simpa only [Int.cast_one, one_mul, ← sub_eq_neg_add] using shift_return (returns_reflect h) 1
  let α := min X (period - X)
  have hα : 0 < α := lt_min h₀ (sub_pos.mpr hXT)
  have hαπ : α < π := by
    unfold α
    rcases lt_or_gt_of_ne he with hl | hr
    · exact (min_le_left _ _).trans_lt hl
    · exact (min_le_right _ _).trans_lt (by unfold period; linarith)
  have hretα : Returns b μ k α a := by
    unfold α
    rcases lt_or_gt_of_ne he with hl | hr
    · rw [min_eq_left (by unfold period; linarith)]
      exact hX
    · rw [min_eq_right (by unfold period; linarith)]
      exact hreflect hX
  let β := period - α
  have hretβ := hreflect hretα
  have hβπ : π < β := by unfold β period; linarith
  have hβT : β < period := by unfold β; linarith
  have h₁ := arc_displacement hretα hretβ (show β < α + period by unfold β; linarith) hαπ hβπ
  have hshift : Returns b μ k (α + period) a := by
    simpa using shift_return hretα 1
  have h₂ := arc_displacement hretβ hshift
    (show α + period < β + period by linarith) hβT (show period < α + period by linarith)
  have hp := poincare_add_period a b μ 0
  rw [zero_add] at hp
  rw [sineWeight_shift, hp] at h₂
  change min A₀ Aπ ≤ a ∧ a ≤ max A₀ Aπ
  constructor
  · by_contra! hh
    have hs₀ := (poincare_bias_strictMono hμ b 0) (hh.trans_le (min_le_left _ _))
    have hsπ := (poincare_bias_strictMono hμ b π) (hh.trans_le (min_le_right _ _))
    change poincare a b μ 0 < poincare A₀ b μ 0 at hs₀
    change poincare a b μ π < poincare Aπ b μ π at hsπ
    change poincare A₀ b μ 0 = 0 + period * (k : ℝ) at ha₀
    change poincare Aπ b μ π = π + period * (k : ℝ) at haπ
    rw [ha₀] at hs₀
    rw [haπ] at hsπ
    exact (not_lt_of_ge (h₁.2 hsπ).le) (h₂.2 (by linarith))
  · by_contra! hh
    have hs₀ := (poincare_bias_strictMono hμ b 0) ((le_max_left _ _).trans_lt hh)
    have hsπ := (poincare_bias_strictMono hμ b π) ((le_max_right _ _).trans_lt hh)
    change poincare A₀ b μ 0 < poincare a b μ 0 at hs₀
    change poincare Aπ b μ π < poincare a b μ π at hsπ
    change poincare A₀ b μ 0 = 0 + period * (k : ℝ) at ha₀
    change poincare Aπ b μ π = π + period * (k : ℝ) at haπ
    rw [ha₀] at hs₀
    rw [haπ] at hsπ
    exact (not_lt_of_ge (h₁.1 hsπ).le) (h₂.1 (by linarith))

/-- A horizontal integer rotation level is the interval bounded by the
two return biases at phases 0 and π. -/
theorem integer_tongue_section {b μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    {a : ℝ | rotationNumber a b μ = (k : ℝ)} =
      Icc (min (phaseBias b μ k 0) (phaseBias b μ k π))
        (max (phaseBias b μ k 0) (phaseBias b μ k π)) := by
  ext a
  change rotationNumber a b μ = (k : ℝ) ↔ _
  rw [rotationNumber_eq_int_iff hμ]
  refine ⟨return_window hμ, ?_⟩
  intro h
  let f : ℝ → ℝ := fun x ↦ poincare a b μ x - x - period * (k : ℝ)
  have hc : Continuous f := ((continuous_poincare_phase hμ a b).sub continuous_id).sub continuous_const
  have hsign (x : ℝ) : (f x ≤ 0 ↔ a ≤ phaseBias b μ k x) ∧
      (0 ≤ f x ↔ phaseBias b μ k x ≤ a) := by
    have hx := phaseBias_returns hμ b k x
    change poincare (phaseBias b μ k x) b μ x = x + period * (k : ℝ) at hx
    have ha := (poincare_bias_strictMono hμ b x).le_iff_le
      (a := a) (b := phaseBias b μ k x)
    have hb := (poincare_bias_strictMono hμ b x).le_iff_le
      (a := phaseBias b μ k x) (b := a)
    rw [hx] at ha hb
    unfold f
    constructor
    · exact (by constructor <;> intro h <;> linarith :
        poincare a b μ x - x - period * (k : ℝ) ≤ 0 ↔
          poincare a b μ x ≤ x + period * (k : ℝ)).trans ha
    · exact (by constructor <;> intro h <;> linarith :
        0 ≤ poincare a b μ x - x - period * (k : ℝ) ↔
          x + period * (k : ℝ) ≤ poincare a b μ x).trans hb
  have ht : 0 ∈ f '' Icc 0 π := by
    rcases le_total (phaseBias b μ k 0) (phaseBias b μ k π) with hh | hh
    · rw [min_eq_left hh, max_eq_right hh] at h
      exact intermediate_value_Icc' pi_pos.le hc.continuousOn
        ⟨(hsign π).1.mpr h.2, (hsign 0).2.mpr h.1⟩
    · rw [min_eq_right hh, max_eq_left hh] at h
      exact intermediate_value_Icc pi_pos.le hc.continuousOn
        ⟨(hsign 0).1.mpr h.2, (hsign π).2.mpr h.1⟩
  obtain ⟨x, _, hx⟩ := ht
  refine ⟨x, ?_⟩
  unfold Returns
  dsimp [f] at hx
  linarith

/-- At a coincidence of the boundary biases, the lifted Poincaré map is
translation by exactly `k` full turns. -/
theorem coincident_bias_translation {b μ : ℝ} (hμ : 0 < μ) (k : ℤ)
    (h : phaseBias b μ k 0 = phaseBias b μ k π) :
    ∀ x, Returns b μ k x (phaseBias b μ k 0) := by
  intro x
  have hx := phaseBias_returns hμ b k x
  have hi := return_window hμ ⟨x, hx⟩
  rw [← h, min_self, max_self, Icc_self] at hi
  rwa [mem_singleton_iff.mp hi] at hx

end Josephson

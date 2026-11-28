module

public import Josephson.Model
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Existence, uniqueness, order and parameter dependence for the Josephson flow. -/

@[expose] public section

open Real Function Set Metric intervalIntegral
open scoped Interval NNReal

namespace Josephson

theorem period_pos : 0 < period := by simp [period, pi_pos]

theorem four_lt_period : 4 < period := by unfold period; linarith [pi_gt_three]

theorem period_lt_eight : period < 8 := by unfold period; linarith [pi_lt_four]

noncomputable def rhs (a b μ t x : ℝ) : ℝ :=
  a / μ + b / μ * cos t + (1 / μ) * cos x

private theorem rhs_lipschitz (a b μ t : ℝ) :
    LipschitzWith ⟨|1 / μ|, abs_nonneg _⟩ (rhs a b μ t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show rhs a b μ t x - rhs a b μ t y = (1 / μ) * (cos x - cos y) by
    unfold rhs; ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (abs_nonneg _)

theorem exists_trajectory (a b μ x₀ : ℝ) :
    ∃ x : ℝ → ℝ, IsTrajectory a b μ x ∧ x 0 = x₀ := by
  let q : ℝ≥0 := ⟨|1 / μ|, abs_nonneg _⟩
  let L : ℝ≥0 := ⟨|a / μ| + |b / μ| + |1 / μ|, by positivity⟩
  let T : ℝ≥0 := ⟨period, period_pos.le⟩
  let t₀ : Icc (0 : ℝ) period := ⟨0, ⟨le_rfl, period_pos.le⟩⟩
  have hPL : IsPicardLindelof (rhs a b μ) t₀ x₀ (L * T) 0 L q := by
    constructor
    · exact fun t _ ↦ (rhs_lipschitz a b μ t).lipschitzOnWith
    · intro y _
      exact ((continuous_const.add (continuous_const.mul continuous_cos)).add
        continuous_const).continuousOn
    · intro t _ y _
      rw [Real.norm_eq_abs]
      change |a / μ + b / μ * cos t + (1 / μ) * cos y| ≤ _
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
      · rw [abs_mul]
        exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) _
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · change _ * max (period - 0) (0 - 0) ≤ _ * period - 0
      simp [max_eq_left period_pos.le]
  obtain ⟨x, h₀, hx⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x, hx, h₀⟩

theorem IsTrajectory.continuousOn {a b μ : ℝ} {x : ℝ → ℝ} (hx : IsTrajectory a b μ x) :
    ContinuousOn x (Icc 0 period) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

private theorem IsTrajectory.rightDeriv {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsTrajectory a b μ x) {t : ℝ} (ht : t ∈ Ico 0 period) :
    HasDerivWithinAt x (rhs a b μ t (x t)) (Ici t) t :=
  (hx t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

theorem trajectory_unique {a b μ : ℝ} {x y : ℝ → ℝ} (hx : IsTrajectory a b μ x)
    (hy : IsTrajectory a b μ y) (h₀ : x 0 = y 0) : EqOn x y (Icc 0 period) :=
  ODE_solution_unique (rhs_lipschitz a b μ) hx.continuousOn (fun _ ht ↦ hx.rightDeriv ht)
    hy.continuousOn (fun _ ht ↦ hy.rightDeriv ht) h₀

theorem poincare_eq {a b μ x₀ : ℝ} {x : ℝ → ℝ} (hx : IsTrajectory a b μ x)
    (h₀ : x 0 = x₀) : poincare a b μ x₀ = x period := by
  unfold poincare
  have hset : {y : ℝ | ∃ u, IsTrajectory a b μ u ∧ u 0 = x₀ ∧ u period = y} =
      {x period} := by
    ext y
    constructor
    · rintro ⟨u, hu, hux, rfl⟩
      exact trajectory_unique hu hx (hux.trans h₀.symm) ⟨period_pos.le, le_rfl⟩
    · intro hy
      exact ⟨x, hx, h₀, (mem_singleton_iff.mp hy).symm⟩
  rw [hset, csInf_singleton]

theorem poincare_add_period (a b μ x₀ : ℝ) :
    poincare a b μ (x₀ + period) = poincare a b μ x₀ + period := by
  obtain ⟨x, hx, h₀⟩ := exists_trajectory a b μ x₀
  have hy : IsTrajectory a b μ (fun t ↦ x t + period) := by
    intro t ht
    simpa only [cos_add_two_pi, period] using (hx t ht).add_const period
  rw [poincare_eq hy (congrArg (· + period) h₀), poincare_eq hx h₀]

theorem poincare_strictMono (a b μ : ℝ) : StrictMono (poincare a b μ) := by
  intro x₀ y₀ hxy
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_trajectory a b μ y₀
  rw [poincare_eq hx hx₀, poincare_eq hy hy₀]
  by_contra! h
  have h₀ : x 0 - y 0 < 0 := by linarith
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc period_pos.le
    (hx.continuousOn.sub hy.continuousOn) (show (0 : ℝ) ∈ Icc (x 0 - y 0)
      (x period - y period) from ⟨h₀.le, sub_nonneg.mpr h⟩)
  have hleft {u : ℝ → ℝ} (hu : IsTrajectory a b μ u) (t : ℝ) (ht : t ∈ Ioc 0 s) :
      HasDerivWithinAt u (rhs a b μ t (u t)) (Iic t) t :=
    (hu t ⟨ht.1.le, ht.2.trans hs.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans hs.2⟩)
  have heq : EqOn x y (Icc 0 s) := ODE_solution_unique_of_mem_Icc_left
    (s := fun _ ↦ univ) (fun t _ ↦ (rhs_lipschitz a b μ t).lipschitzOnWith)
    (hx.continuousOn.mono (Icc_subset_Icc_right hs.2)) (hleft hx) (fun _ _ ↦ trivial)
    (hy.continuousOn.mono (Icc_subset_Icc_right hs.2)) (hleft hy) (fun _ _ ↦ trivial)
    (sub_eq_zero.mp hst)
  exact (ne_of_lt h₀) (sub_eq_zero.mpr (heq ⟨le_rfl, hs.1⟩))

theorem poincare_dist_le {μ : ℝ} (hμ : 0 < μ) (a a' b x₀ y₀ : ℝ) :
    dist (poincare a b μ x₀) (poincare a' b μ y₀) ≤
      exp ((1 / μ) * period) * dist x₀ y₀ +
        (exp ((1 / μ) * period) - 1) * dist a a' := by
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_trajectory a' b μ y₀
  let q : ℝ := 1 / μ
  have hq : 0 < q := by positivity
  let K : ℝ≥0 := ⟨|1 / μ|, abs_nonneg _⟩
  have hK : (K : ℝ) = q := abs_of_pos hq
  have hb (t : ℝ) :
      dist (rhs a' b μ t (y t)) (rhs a b μ t (y t)) ≤ q * dist a a' := by
    simp only [Real.dist_eq]
    rw [show rhs a' b μ t (y t) - rhs a b μ t (y t) = q * (a' - a) by
      unfold rhs q; ring, abs_mul, abs_of_pos hq, abs_sub_comm a' a]
  have h := dist_le_of_approx_trajectories_ODE (K := K) (v := rhs a b μ)
    (δ := dist x₀ y₀) (εf := 0) (εg := q * dist a a')
    (rhs_lipschitz a b μ) hx.continuousOn (fun _ ht ↦ hx.rightDeriv ht)
    (fun _ _ ↦ by simp) hy.continuousOn (fun _ ht ↦ hy.rightDeriv ht) (fun t _ ↦ hb t)
    (by rw [hx₀, hy₀]) period ⟨period_pos.le, le_rfl⟩
  rw [← poincare_eq hx hx₀, ← poincare_eq hy hy₀, hK, sub_zero, zero_add,
    gronwallBound_of_K_ne_0 hq.ne'] at h
  rw [mul_div_cancel_left₀ _ hq.ne'] at h
  simpa only [q, mul_comm (dist x₀ y₀), mul_comm (dist a a')] using h

theorem continuous_poincare_phase {μ : ℝ} (hμ : 0 < μ) (a b : ℝ) :
    Continuous (poincare a b μ) := by
  let L : ℝ≥0 := ⟨exp ((1 / μ) * period), (exp_pos _).le⟩
  refine (LipschitzWith.of_dist_le_mul (K := L) fun x y ↦ ?_).continuous
  change _ ≤ exp (1 / μ * period) * dist x y
  simpa using poincare_dist_le hμ a a b x y

theorem continuous_poincare_bias {μ : ℝ} (hμ : 0 < μ) (b x₀ : ℝ) :
    Continuous (fun a ↦ poincare a b μ x₀) := by
  let L : ℝ≥0 := ⟨exp ((1 / μ) * period) - 1, sub_nonneg.mpr
    (one_le_exp (mul_nonneg (one_div_pos.mpr hμ).le period_pos.le))⟩
  refine (LipschitzWith.of_dist_le_mul (K := L)
    (f := fun a ↦ poincare a b μ x₀) fun a a' ↦ ?_).continuous
  change _ ≤ (exp (1 / μ * period) - 1) * dist a a'
  simpa using poincare_dist_le hμ a a' b x₀ x₀

theorem poincare_bias_strictMono {μ : ℝ} (hμ : 0 < μ) (b x₀ : ℝ) :
    StrictMono (fun a ↦ poincare a b μ x₀) := by
  intro a a' haa
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_trajectory a' b μ x₀
  let q := 1 / μ
  let d := (a' - a) / μ
  have hq : 0 < q := by positivity
  have hd : 0 < d := div_pos (sub_pos.mpr haa) hμ
  let c := d / (2 * (1 + q * period))
  have hqp := mul_nonneg hq.le period_pos.le
  have hc : 0 < c := div_pos hd (by linarith)
  have hc' : c * (1 + q * period) < d := by
    unfold c
    have h : 1 + q * period ≠ 0 := by linarith
    field_simp
    nlinarith
  have hbarrier := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t ↦ x t - y t) (B := fun t ↦ -c * t) (B' := fun _ ↦ -c)
    (hx.continuousOn.sub hy.continuousOn) (fun _ ht ↦ (hx.rightDeriv ht).sub (hy.rightDeriv ht))
    (by simp [hx₀, hy₀]) (fun t ↦ by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-c)) ?_
  · change poincare a b μ x₀ < poincare a' b μ x₀
    rw [poincare_eq hx hx₀, poincare_eq hy hy₀]
    have h := hbarrier (x := period) ⟨period_pos.le, le_rfl⟩
    nlinarith [mul_pos hc period_pos]
  · intro t ht heq
    have ht₀ := ht.1
    have htd := mul_nonneg hc.le ht₀
    have ht' : |x t - y t| = c * t := by
      rw [show x t - y t = -c * t from heq, neg_mul, abs_neg, abs_of_nonneg htd]
    have hcos := (le_abs_self (cos (x t) - cos (y t))).trans
      ((abs_cos_sub_cos_le (x t) (y t)).trans_eq ht')
    have hbound := mul_le_mul_of_nonneg_left hcos hq.le
    have htime := mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hq.le hc.le)
    have hdif : rhs a b μ t (x t) - rhs a' b μ t (y t) =
        -d + q * (cos (x t) - cos (y t)) := by unfold rhs d q; ring
    rw [hdif]
    nlinarith only [hc', hbound, htime]

theorem trajectory_integral {a b μ : ℝ} {x : ℝ → ℝ} (hx : IsTrajectory a b μ x)
    {T : ℝ} (hT : T ∈ Icc 0 period) :
    x T - x 0 = (a / μ) * T + (b / μ) * sin T +
      (1 / μ) * ∫ t in (0 : ℝ)..T, cos (x t) := by
  have hsub : Icc 0 T ⊆ Icc 0 period := Icc_subset_Icc_right hT.2
  have hc : ContinuousOn (fun t ↦ cos (x t)) (Icc 0 T) :=
    continuous_cos.comp_continuousOn (hx.continuousOn.mono hsub)
  have hi : IntervalIntegrable (fun t ↦ cos (x t)) MeasureTheory.volume 0 T :=
    hc.intervalIntegrable_of_Icc hT.1
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ a / μ) MeasureTheory.volume 0 T :=
    continuous_const.intervalIntegrable _ _
  have hforcing : IntervalIntegrable (fun t ↦ b / μ * cos t) MeasureTheory.volume 0 T :=
    (continuous_const.mul continuous_cos).intervalIntegrable _ _
  have hr := integral_eq_sub_of_hasDerivAt_of_le hT.1 (hx.continuousOn.mono hsub)
    (f' := fun t ↦ a / μ + b / μ * cos t + (1 / μ) * cos (x t))
    (fun t ht ↦ (hx t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
       (Icc_mem_nhds ht.1 (ht.2.trans_le hT.2)))
    ((hconst.add hforcing).add (hi.const_mul _))
  rw [integral_add (hconst.add hforcing) (hi.const_mul _), integral_add hconst hforcing,
    integral_const_mul, integral_const_mul, integral_cos, integral_const] at hr
  simpa only [sub_zero, smul_eq_mul, mul_comm T, sin_zero] using hr.symm

theorem poincare_displacement {a b μ x₀ : ℝ} :
    poincare a b μ x₀ - x₀ =
      (a / μ) * period + (1 / μ) *
        (∫ t in (0 : ℝ)..period, cos ((Classical.choose (exists_trajectory a b μ x₀)) t)) := by
  let x := Classical.choose (exists_trajectory a b μ x₀)
  obtain ⟨hx, h₀⟩ := Classical.choose_spec (exists_trajectory a b μ x₀)
  have h := trajectory_integral hx (show period ∈ Icc 0 period from ⟨period_pos.le, le_rfl⟩)
  rw [← poincare_eq hx h₀, h₀, show sin period = 0 from sin_two_pi, mul_zero, add_zero] at h
  exact h

theorem poincare_coarse_bound {a b μ x₀ : ℝ} (hμ : 0 < μ) :
    |poincare a b μ x₀ - x₀ - (a / μ) * period| ≤ (1 / μ) * period := by
  rw [poincare_displacement, add_sub_cancel_left, abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
  gcongr
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period)
    (f := fun t ↦ cos ((Classical.choose (exists_trajectory a b μ x₀)) t))
    (C := 1) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  simpa [abs_of_pos period_pos] using h

theorem existsUnique_return {μ : ℝ} (hμ : 0 < μ) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    ∃! a, Returns b μ k x₀ a := by
  let left := (k : ℝ) * μ - 1
  let right := (k : ℝ) * μ + 1
  have hleft := (abs_le.mp (poincare_coarse_bound (a := left) (b := b) (x₀ := x₀) hμ)).2
  have hright := (abs_le.mp (poincare_coarse_bound (a := right) (b := b) (x₀ := x₀) hμ)).1
  have hinterval : x₀ + period * (k : ℝ) ∈ Icc (poincare left b μ x₀)
      (poincare right b μ x₀) := by
    constructor
    · have hh : left / μ = (k : ℝ) - 1 / μ := by unfold left; field_simp
      rw [hh] at hleft
      linarith
    · have hh : right / μ = (k : ℝ) + 1 / μ := by unfold right; field_simp
      rw [hh] at hright
      linarith
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (show left ≤ right by dsimp [left, right]; linarith)
    (continuous_poincare_bias hμ b x₀).continuousOn hinterval
  exact ⟨a, ha, fun r hr ↦ (poincare_bias_strictMono hμ b x₀).injective
    (show poincare r b μ x₀ = poincare a b μ x₀ from hr.trans ha.symm)⟩

theorem phaseBias_returns {μ : ℝ} (hμ : 0 < μ) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    Returns b μ k x₀ (phaseBias b μ k x₀) := by
  obtain ⟨a, ha, hu⟩ := existsUnique_return hμ b k x₀
  unfold phaseBias
  have hs : {a' : ℝ | Returns b μ k x₀ a'} = {a} := by
    ext a'
    exact ⟨fun h ↦ hu a' h, fun h ↦ (mem_singleton_iff.mp h).symm ▸ ha⟩
  rw [hs, csInf_singleton]
  exact ha

end Josephson

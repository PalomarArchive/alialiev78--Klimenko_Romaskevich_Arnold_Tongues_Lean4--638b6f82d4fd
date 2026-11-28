module

public import Josephson.GeneralizedForcing
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! The unique bias at a prescribed phase and turn count for a continuous mean-zero forcing. -/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval NNReal

namespace Josephson

/-- Return at a prescribed phase modulo an integer number of turns. -/
def ForcedReturns (g : ℝ → ℝ) (b μ : ℝ) (k : ℤ) (x₀ a : ℝ) : Prop :=
  forcedPoincare cos g a b μ x₀ = x₀ + period * (k : ℝ)

/-- The bias where the solution starting at the given phase returns with turn count `k`. -/
noncomputable def forcedPhaseBias (g : ℝ → ℝ) (b μ : ℝ) (k : ℤ) (x₀ : ℝ) : ℝ :=
  sInf {a : ℝ | ForcedReturns g b μ k x₀ a}

/-- The bias where the solution starting at phase zero returns after one period. -/
noncomputable def forcedZeroReturnBias (g : ℝ → ℝ) (b μ : ℝ) : ℝ :=
  sInf {a : ℝ | forcedPoincare cos g a b μ 0 = 0}

theorem forcedPhaseBias_zero_zero (g : ℝ → ℝ) (b μ : ℝ) :
    forcedPhaseBias g b μ 0 0 = forcedZeroReturnBias g b μ := by
  simp [forcedPhaseBias, forcedZeroReturnBias, ForcedReturns]

/-- The return bias specializes to the original Josephson model. -/
theorem forcedPhaseBias_cos (b μ : ℝ) (k : ℤ) (x₀ : ℝ) :
    forcedPhaseBias cos b μ k x₀ = phaseBias b μ k x₀ := rfl

/-- The endpoint is jointly continuous in the bias and forcing amplitude. -/
theorem continuous_forcedPoincare_parameters {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (x₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ forcedPoincare cos g p.1 p.2 μ x₀) := by
  let q := 1 / μ
  have hq : 0 < q := by positivity
  have hN : 0 ≤ N := (abs_nonneg _).trans (hgN 0)
  have hE : 0 ≤ exp (q * period) - 1 :=
    sub_nonneg.mpr (one_le_exp (mul_nonneg hq.le period_pos.le))
  let C : ℝ≥0 := ⟨(exp (q * period) - 1) * (1 + N), by positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K := C)
    (f := fun p : ℝ × ℝ ↦ forcedPoincare cos g p.1 p.2 μ x₀) ?_).continuous
  intro p p'
  obtain ⟨x, hx, hx₀⟩ :=
    exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN p.1 p.2 μ x₀
  obtain ⟨y, hy, hy₀⟩ :=
    exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN p'.1 p'.2 μ x₀
  let K : ℝ≥0 := ⟨|1 / μ|, abs_nonneg _⟩
  let D := dist p.1 p'.1 + N * dist p.2 p'.2
  have hK : (K : ℝ) = q := abs_of_pos hq
  have hL (t : ℝ) : LipschitzWith K (forcedRhs cos g p.1 p.2 μ t) := by
    have hl := forcedRhs_lipschitz Real.lipschitzWith_cos g p.1 p.2 μ t
    change LipschitzWith (K * 1) (forcedRhs cos g p.1 p.2 μ t) at hl
    rwa [mul_one] at hl
  have he (t : ℝ) :
      dist (forcedRhs cos g p'.1 p'.2 μ t (y t)) (forcedRhs cos g p.1 p.2 μ t (y t)) ≤ q * D := by
    simp only [Real.dist_eq]
    rw [show forcedRhs cos g p'.1 p'.2 μ t (y t) - forcedRhs cos g p.1 p.2 μ t (y t) =
      q * ((p'.1 - p.1) + (p'.2 - p.2) * g t) by unfold forcedRhs q; ring,
      abs_mul, abs_of_pos hq]
    apply mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) hq.le
    unfold D
    rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_sub_comm p'.1 p.1, abs_sub_comm p'.2 p.2,
      mul_comm N]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgN t) (abs_nonneg _))
  have h := dist_le_of_approx_trajectories_ODE (K := K) (v := forcedRhs cos g p.1 p.2 μ)
    (δ := 0) (εf := 0) (εg := q * D)
    hL hx.continuousOn (fun _ ht ↦ hx.rightDeriv ht) (fun _ _ ↦ by simp)
    hy.continuousOn (fun _ ht ↦ hy.rightDeriv ht) (fun t _ ↦ he t)
    (by simp only [hx₀, hy₀, dist_self, le_refl]) period ⟨period_pos.le, le_rfl⟩
  rw [← forcedPoincare_eq Real.lipschitzWith_cos hx hx₀,
    ← forcedPoincare_eq Real.lipschitzWith_cos hy hy₀, hK, sub_zero, zero_add,
    gronwallBound_of_K_ne_0 hq.ne', mul_div_cancel_left₀ _ hq.ne'] at h
  simp only [zero_mul, zero_add, mul_comm D] at h
  have hD : D ≤ (1 + N) * dist p p' := by
    unfold D
    rw [add_mul, one_mul, Prod.dist_eq]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hN)
  change _ ≤ ((exp (q * period) - 1) * (1 + N)) * dist p p'
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hD hE)

theorem continuous_forcedPoincare_bias {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (b x₀ : ℝ) :
    Continuous (fun a ↦ forcedPoincare cos g a b μ x₀) :=
  (continuous_forcedPoincare_parameters hμ hg hgN x₀).comp
    (continuous_id.prodMk continuous_const)

/-- A positive lower Lipschitz bound for the endpoint as the constant bias varies. -/
theorem forcedPoincare_bias_sub_lower {g : ℝ → ℝ} {N μ a a' b x₀ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (haa' : a ≤ a') :
    (period / μ / (2 * (1 + (1 / μ) * period))) * (a' - a) ≤
      forcedPoincare cos g a' b μ x₀ - forcedPoincare cos g a b μ x₀ := by
  rcases haa'.eq_or_lt with rfl | haa
  · simp
  obtain ⟨x, hx, hx₀⟩ := exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN a' b μ x₀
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
  have hb := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t ↦ x t - y t) (B := fun t ↦ -c * t) (B' := fun _ ↦ -c)
    (hx.continuousOn.sub hy.continuousOn) (fun _ ht ↦ (hx.rightDeriv ht).sub (hy.rightDeriv ht))
    (by simp [hx₀, hy₀]) (fun t ↦ by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-c)) ?_
  · rw [forcedPoincare_eq Real.lipschitzWith_cos hx hx₀,
      forcedPoincare_eq Real.lipschitzWith_cos hy hy₀]
    have h := hb (x := period) ⟨period_pos.le, le_rfl⟩
    calc
      _ = c * period := by unfold c d q; ring
      _ ≤ y period - x period := by linarith only [h]
  · intro t ht heq
    have ht' : |x t - y t| = c * t := by
      rw [show x t - y t = -c * t from heq, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg hc.le ht.1)]
    have hcos := (le_abs_self (cos (x t) - cos (y t))).trans
      ((abs_cos_sub_cos_le (x t) (y t)).trans_eq ht')
    have hbound := mul_le_mul_of_nonneg_left hcos hq.le
    have htime := mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hq.le hc.le)
    have hdif : forcedRhs cos g a b μ t (x t) - forcedRhs cos g a' b μ t (y t) =
        -d + q * (cos (x t) - cos (y t)) := by unfold forcedRhs d q; ring
    rw [hdif]
    nlinarith only [hc', hbound, htime]

theorem forcedPoincare_bias_strictMono {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (b x₀ : ℝ) :
    StrictMono (fun a ↦ forcedPoincare cos g a b μ x₀) := by
  intro a a' haa
  have hq : 0 < (1 : ℝ) / μ := one_div_pos.mpr hμ
  have hC : 0 < period / μ / (2 * (1 + (1 / μ) * period)) :=
    div_pos (div_pos period_pos hμ)
      (mul_pos (by norm_num) (by linarith only [mul_pos hq period_pos]))
  exact sub_pos.mp ((mul_pos hC (sub_pos.mpr haa)).trans_le
    (forcedPoincare_bias_sub_lower hμ hg hgN haa.le))

private theorem forcedPoincare_bias_bound {g : ℝ → ℝ} {N a b μ x₀ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) :
    |forcedPoincare cos g a b μ x₀ - x₀ - (a / μ) * period| ≤ (1 / μ) * period := by
  obtain ⟨x, hx, hx₀⟩ := exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN a b μ x₀
  have h := forcedTrajectory_displacement hx continuous_cos hg hgzero
  rw [hx₀] at h
  rw [forcedPoincare_eq Real.lipschitzWith_cos hx hx₀, h, abs_mul,
    abs_of_pos (one_div_pos.mpr hμ)]
  have hh := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := period)
    (f := fun t ↦ cos (x t)) (C := 1) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hh' : |∫ t in (0 : ℝ)..period, cos (x t)| ≤ period := by
    simpa [Real.norm_eq_abs, abs_of_pos period_pos] using hh
  exact mul_le_mul_of_nonneg_left hh' (one_div_pos.mpr hμ).le

theorem existsUnique_forcedPhaseReturn {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    ∃! a, ForcedReturns g b μ k x₀ a := by
  let a₁ := (k : ℝ) * μ - 1
  let a₂ := (k : ℝ) * μ + 1
  have h₁ := (abs_le.mp (forcedPoincare_bias_bound (a := a₁) (b := b) (x₀ := x₀)
    hμ hg hgN hgzero)).2
  have h₂ := (abs_le.mp (forcedPoincare_bias_bound (a := a₂) (b := b) (x₀ := x₀)
    hμ hg hgN hgzero)).1
  have ha₁ : a₁ / μ = (k : ℝ) - 1 / μ := by dsimp [a₁]; field_simp
  have ha₂ : a₂ / μ = (k : ℝ) + 1 / μ := by dsimp [a₂]; field_simp
  rw [ha₁] at h₁
  rw [ha₂] at h₂
  have hI : x₀ + period * (k : ℝ) ∈
      Icc (forcedPoincare cos g a₁ b μ x₀) (forcedPoincare cos g a₂ b μ x₀) := by
    constructor <;> nlinarith only [h₁, h₂]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by dsimp [a₁, a₂]; linarith : a₁ ≤ a₂)
    (continuous_forcedPoincare_bias hμ hg hgN b x₀).continuousOn hI
  exact ⟨a, ha, fun _ hr ↦ (forcedPoincare_bias_strictMono hμ hg hgN b x₀).injective
    (hr.trans ha.symm)⟩

theorem forcedPhaseBias_returns {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    ForcedReturns g b μ k x₀ (forcedPhaseBias g b μ k x₀) := by
  obtain ⟨a, ha, hu⟩ := existsUnique_forcedPhaseReturn hμ hg hgN hgzero b k x₀
  unfold forcedPhaseBias
  have hs : {a' : ℝ | ForcedReturns g b μ k x₀ a'} = {a} := by
    ext a'
    exact ⟨fun h ↦ hu a' h, fun h ↦ (mem_singleton_iff.mp h).symm ▸ ha⟩
  rw [hs, csInf_singleton]
  exact ha

theorem exists_forcedTrajectory_phaseReturn {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (b : ℝ) (k : ℤ) (x₀ : ℝ) :
    ∃ x, IsForcedTrajectory cos g (forcedPhaseBias g b μ k x₀) b μ x ∧
      x 0 = x₀ ∧ x period = x₀ + period * (k : ℝ) := by
  have ha := forcedPhaseBias_returns hμ hg hgN hgzero b k x₀
  obtain ⟨x, hx, h₀⟩ := exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN
    (forcedPhaseBias g b μ k x₀) b μ x₀
  exact ⟨x, hx, h₀, (forcedPoincare_eq Real.lipschitzWith_cos hx h₀).symm.trans ha⟩

theorem existsUnique_forcedZeroReturn {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (b : ℝ) :
    ∃! a, forcedPoincare cos g a b μ 0 = 0 := by
  simpa only [ForcedReturns, Int.cast_zero, mul_zero, add_zero] using
    existsUnique_forcedPhaseReturn hμ hg hgN hgzero b 0 0

theorem exists_forcedTrajectory_zeroReturn {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (b : ℝ) :
    ∃ x, IsForcedTrajectory cos g (forcedZeroReturnBias g b μ) b μ x ∧
      x 0 = 0 ∧ x period = 0 := by
  simpa only [forcedPhaseBias_zero_zero, Int.cast_zero, mul_zero, add_zero] using
    exists_forcedTrajectory_phaseReturn hμ hg hgN hgzero b 0 0

end Josephson

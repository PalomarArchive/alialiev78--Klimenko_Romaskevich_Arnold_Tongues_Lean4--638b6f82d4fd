module

public import Josephson.Flow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Dependence of the return bias on forcing parameters

Order comparison for the scalar equation gives a global estimate for the
return bias in normalized parameters. In particular, with μ fixed, the
boundary biases are 1-Lipschitz in b.
-/

@[expose] public section

open Real Set Filter
open scoped Topology NNReal

namespace Josephson

private theorem trajectory_right_derivative {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsTrajectory a b μ x) {t : ℝ} (ht : t ∈ Ico 0 period) :
    HasDerivWithinAt x (rhs a b μ t (x t)) (Ici t) t :=
  (hx t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

private theorem trajectory_le_of_normalized_bias_lt {a a' b b' μ μ' : ℝ}
    {x y : ℝ → ℝ} (hx : IsTrajectory a b μ x) (hy : IsTrajectory a' b' μ' y)
    (h₀ : x 0 = y 0)
    (h : a / μ + (|b / μ - b' / μ'| + |1 / μ - 1 / μ'|) < a' / μ') :
    ∀ t ∈ Icc 0 period, x t ≤ y t := by
  have hmul (u t : ℝ) : u * cos t ≤ |u| := by
    calc
      _ ≤ |u * cos t| := le_abs_self _
      _ = |u| * |cos t| := abs_mul ..
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hd (t : ℝ) (ht : t ∈ Ico 0 period) :
      HasDerivWithinAt (fun s ↦ x s - y s)
        (rhs a b μ t (x t) - rhs a' b' μ' t (y t)) (Ici t) t :=
    (trajectory_right_derivative hx ht).sub (trajectory_right_derivative hy ht)
  have hf := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun t ↦ x t - y t) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
    (hx.continuousOn.sub hy.continuousOn) hd (by simp [h₀])
    (fun t ↦ hasDerivAt_const t 0) (by
      intro t _ he
      have hxy : x t = y t := sub_eq_zero.mp he
      rw [hxy]
      unfold rhs
      linarith only [h, hmul (b / μ - b' / μ') t, hmul (1 / μ - 1 / μ') (y t)])
  exact fun t ht ↦ sub_nonpos.mp (hf ht)

private theorem poincare_le_of_normalized_bias_lt {a a' b b' μ μ' x₀ : ℝ}
    (h : a / μ + (|b / μ - b' / μ'| + |1 / μ - 1 / μ'|) < a' / μ') :
    poincare a b μ x₀ ≤ poincare a' b' μ' x₀ := by
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_trajectory a' b' μ' x₀
  rw [poincare_eq hx hx₀, poincare_eq hy hy₀]
  exact trajectory_le_of_normalized_bias_lt hx hy (hx₀.trans hy₀.symm) h
    period ⟨period_pos.le, le_rfl⟩

/-- A change of the normalized constant forcing dominates the remaining
changes if it exceeds their uniform pointwise bound. -/
theorem poincare_le_of_normalized_bias_le {a a' b b' μ μ' x₀ : ℝ} (hμ' : 0 < μ')
    (h : a / μ + (|b / μ - b' / μ'| + |1 / μ - 1 / μ'|) ≤ a' / μ') :
    poincare a b μ x₀ ≤ poincare a' b' μ' x₀ := by
  have hclosed : IsClosed {c : ℝ | poincare a b μ x₀ ≤ poincare c b' μ' x₀} :=
    isClosed_le continuous_const (continuous_poincare_bias hμ' b' x₀)
  have hsub : Ioi a' ⊆ {c : ℝ | poincare a b μ x₀ ≤ poincare c b' μ' x₀} := by
    intro c hc
    exact poincare_le_of_normalized_bias_lt (h.trans_lt (div_lt_div_of_pos_right hc hμ'))
  have hc : a' ∈ closure (Ioi a') := by simp [closure_Ioi]
  exact closure_minimal hsub hclosed hc

private theorem normalized_phaseBias_le_add {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ')
    (k : ℤ) (x₀ b b' : ℝ) :
    phaseBias b μ k x₀ / μ ≤ phaseBias b' μ' k x₀ / μ' +
      (|b / μ - b' / μ'| + |1 / μ - 1 / μ'|) := by
  let A := phaseBias b μ k x₀
  let A' := phaseBias b' μ' k x₀
  let E := |b / μ - b' / μ'| + |1 / μ - 1 / μ'|
  let c := (A' / μ' + E) * μ
  have hnorm : c / μ = A' / μ' + E := by
    unfold c
    exact mul_div_cancel_right₀ _ hμ.ne'
  have hc : A' / μ' + (|b' / μ' - b / μ| + |1 / μ' - 1 / μ|) ≤ c / μ := by
    rw [hnorm]
    simp only [E, abs_sub_comm (b' / μ') (b / μ), abs_sub_comm (1 / μ') (1 / μ), le_rfl]
  have hp : poincare A' b' μ' x₀ ≤ poincare c b μ x₀ :=
    poincare_le_of_normalized_bias_le hμ hc
  have hA : poincare A b μ x₀ = x₀ + period * (k : ℝ) := phaseBias_returns hμ b k x₀
  have hA' : poincare A' b' μ' x₀ = x₀ + period * (k : ℝ) := phaseBias_returns hμ' b' k x₀
  rw [hA', ← hA] at hp
  have hAc : A ≤ c := (poincare_bias_strictMono hμ b x₀).le_iff_le.mp hp
  exact (div_le_div_of_nonneg_right hAc hμ.le).trans_eq hnorm

/-- Uniform Lipschitz estimate in the normalized forcing parameters b/μ and 1/μ. -/
theorem normalized_phaseBias_abs_sub_le {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ')
    (k : ℤ) (x₀ b b' : ℝ) :
    |phaseBias b μ k x₀ / μ - phaseBias b' μ' k x₀ / μ'| ≤
      |b / μ - b' / μ'| + |1 / μ - 1 / μ'| := by
  rw [abs_le]
  have h := normalized_phaseBias_le_add hμ hμ' k x₀ b b'
  have h' := normalized_phaseBias_le_add hμ' hμ k x₀ b' b
  rw [abs_sub_comm (b' / μ') (b / μ), abs_sub_comm (1 / μ') (1 / μ)] at h'
  exact ⟨by linarith only [h'], by linarith only [h]⟩

/-- At fixed μ, any fixed-phase return bias has Lipschitz constant one in b. -/
theorem phaseBias_abs_sub_le {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (x₀ b b' : ℝ) :
    |phaseBias b μ k x₀ - phaseBias b' μ k x₀| ≤ |b - b'| := by
  have h := normalized_phaseBias_abs_sub_le hμ hμ k x₀ b b'
  simp only [sub_self, abs_zero, add_zero, ← sub_div, abs_div, abs_of_pos hμ] at h
  have hm := mul_le_mul_of_nonneg_right h hμ.le
  rwa [div_mul_cancel₀ _ hμ.ne', div_mul_cancel₀ _ hμ.ne'] at hm

theorem lipschitzWith_phaseBias {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (x₀ : ℝ) :
    LipschitzWith 1 (fun b ↦ phaseBias b μ k x₀) :=
  LipschitzWith.of_dist_le_mul fun b b' ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using phaseBias_abs_sub_le hμ k x₀ b b'

theorem continuous_phaseBias {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (x₀ : ℝ) :
    Continuous (fun b ↦ phaseBias b μ k x₀) :=
  (lipschitzWith_phaseBias hμ k x₀).continuous

/-- Joint continuity in forcing amplitude and positive μ at a prescribed return phase. -/
theorem continuousOn_phaseBias_parameters (k : ℤ) (x₀ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ phaseBias p.1 p.2 k x₀)
      {p : ℝ × ℝ | 0 < p.2} := by
  let s : Set (ℝ × ℝ) := {p | 0 < p.2}
  change ContinuousOn _ s
  intro p hp
  have hp' : 0 < p.2 := hp
  let g : ℝ × ℝ → ℝ := fun r ↦ r.1 / r.2
  let q : ℝ × ℝ → ℝ := fun r ↦ 1 / r.2
  let A : ℝ × ℝ → ℝ := fun r ↦ phaseBias r.1 r.2 k x₀ / r.2
  have hg : ContinuousWithinAt g s p :=
    (continuousAt_fst.div continuousAt_snd hp'.ne').continuousWithinAt
  have hq : ContinuousWithinAt q s p :=
    (continuousAt_const.div continuousAt_snd hp'.ne').continuousWithinAt
  have hg' : ContinuousWithinAt (fun r ↦ |g r - g p|) s p :=
    (hg.sub continuousWithinAt_const).abs
  have hq' : ContinuousWithinAt (fun r ↦ |q r - q p|) s p :=
    (hq.sub continuousWithinAt_const).abs
  have hlim : Tendsto (fun r ↦ |g r - g p| + |q r - q p|) (𝓝[s] p) (𝓝 0) := by
    have ht := (hg'.add hq').tendsto
    change Tendsto (fun r ↦ |g r - g p| + |q r - q p|) (𝓝[s] p)
      (𝓝 (|g p - g p| + |q p - q p|)) at ht
    simpa only [sub_self, abs_zero, add_zero] using ht
  have hA : Tendsto A (𝓝[s] p) (𝓝 (A p)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r.2 := hr
    simpa only [A, g, q, Real.dist_eq] using
      normalized_phaseBias_abs_sub_le hr' hp' k x₀ r.1 p.1
  change Tendsto (fun r : ℝ × ℝ ↦ phaseBias r.1 r.2 k x₀) (𝓝[s] p)
    (𝓝 (phaseBias p.1 p.2 k x₀))
  have hpA : A p * p.2 = phaseBias p.1 p.2 k x₀ := div_mul_cancel₀ _ hp'.ne'
  rw [← hpA]
  have hsnd : Tendsto Prod.snd (𝓝[s] p) (𝓝 p.2) :=
    continuousAt_snd.continuousWithinAt.tendsto
  refine (hA.mul hsnd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_cancel₀ _ (show 0 < r.2 from hr).ne'

/-- Uniform lower bound on the increase of the endpoint when the constant bias increases. -/
theorem poincare_bias_sub_lower {a a' b μ x₀ : ℝ} (hμ : 0 < μ) (ha : a ≤ a') :
    (1 - exp (-(1 / μ) * period)) * (a' - a) ≤
      poincare a' b μ x₀ - poincare a b μ x₀ := by
  rcases ha.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨x, hx, hx₀⟩ := exists_trajectory a b μ x₀
  obtain ⟨y, hy, hy₀⟩ := exists_trajectory a' b μ x₀
  let q : ℝ := 1 / μ
  let d : ℝ := a' - a
  have hq : 0 ≤ q := by positivity
  have hxy : ∀ t ∈ Icc 0 period, x t ≤ y t :=
    trajectory_le_of_normalized_bias_lt hx hy (hx₀.trans hy₀.symm) (by
      simpa using div_lt_div_of_pos_right hlt hμ)
  let f : ℝ → ℝ := fun t ↦ exp (q * t) * (y t - x t - d)
  let f' : ℝ → ℝ := fun t ↦ exp (q * t) *
    (q * (y t - x t) + q * (cos (y t) - cos (x t)))
  have hd (t : ℝ) (ht : t ∈ Icc 0 period) :
      HasDerivWithinAt f (f' t) (Icc 0 period) t := by
    have he := ((hasDerivAt_id t).const_mul q).exp.hasDerivWithinAt
      (s := Icc (0 : ℝ) period)
    have hd := he.mul (((hy t ht).sub (hx t ht)).sub_const d)
    convert hd using 1
    · rfl
    · simp only [f', id_eq, mul_one]
      simp only [Pi.sub_apply]
      unfold q d
      ring
  have hf : MonotoneOn f (Icc 0 period) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 period)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (f' := f')
    · exact fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset
    · intro t ht
      have hxy' := hxy t (interior_subset ht)
      have hb : 0 ≤ y t - x t + (cos (y t) - cos (x t)) := by
        have h := abs_cos_sub_cos_le (y t) (x t)
        rw [abs_of_nonneg (sub_nonneg.mpr hxy')] at h
        linarith only [(abs_le.mp h).1]
      unfold f'
      rw [← mul_add]
      exact mul_nonneg (exp_pos _).le (mul_nonneg hq hb)
  have h := hf (show (0 : ℝ) ∈ Icc 0 period from ⟨le_rfl, period_pos.le⟩)
    (show period ∈ Icc 0 period from ⟨period_pos.le, le_rfl⟩) period_pos.le
  have h₀ : f 0 = -d := by simp [f, hx₀, hy₀]
  rw [h₀] at h
  have hm := mul_le_mul_of_nonneg_left h (exp_pos (-(q * period))).le
  change exp (-(q * period)) * (-d) ≤
    exp (-(q * period)) * (exp (q * period) * (y period - x period - d)) at hm
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hm
  rw [poincare_eq hx hx₀, poincare_eq hy hy₀]
  change (1 - exp (-q * period)) * d ≤ y period - x period
  rw [neg_mul]
  linarith only [hm]

end Josephson

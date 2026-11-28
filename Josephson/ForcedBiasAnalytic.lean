module

public import Josephson.AnalyticBias
public import Josephson.ForcedBiasAmplitudeContinuity
import Josephson.LinearMonodromy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! Analytic dependence of the endpoint and return biases on the forcing parameters. -/

@[expose] public section

open Filter Real Set
open scoped Interval NNReal Topology

namespace Josephson

/-- The time dependence only needs to be continuous and bounded for the lifted
endpoint to be real analytic in the bias and amplitude. -/
theorem analyticAt_forcedPoincare {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (a b x₀ : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ forcedPoincare cos g p.1 p.2 μ x₀) (a, b) := by
  obtain ⟨M, hM₀, hM, hMa⟩ := Volterra.exists_analytic_affine_solution
    (T := period) period_pos.le (fun _ ↦ projectiveConstant μ)
      (forcedProjectiveLinear g μ) continuous_const (continuous_forcedProjectiveLinear hg μ)
  exact analyticAt_of_positive_projective_lift x₀
    (continuous_forcedPoincare_parameters hμ hg hgN x₀).continuousAt (hMa _ _)
    (fun p ↦ forced_projective_transfer hg hgN μ M hM₀ hM p.1 p.2 x₀)

/-- The bias partial derivative is positive. This follows from the
quantitative lower bound on endpoint increments along each bias line. -/
theorem forcedPoincare_fderiv_bias_pos {g : ℝ → ℝ} {N μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (a b x₀ : ℝ) :
    0 < fderiv ℝ (fun p : ℝ × ℝ ↦ forcedPoincare cos g p.1 p.2 μ x₀) (a, b) (1, 0) := by
  let P : ℝ × ℝ → ℝ := fun p ↦ forcedPoincare cos g p.1 p.2 μ x₀
  let L := fderiv ℝ P (a, b)
  have hD : HasFDerivAt P L (a, b) :=
    (analyticAt_forcedPoincare hμ hg hgN a b x₀).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ ↦ (x, b)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have ha : HasDerivAt (fun x ↦ forcedPoincare cos g x b μ x₀) (L (1, 0)) a := by
    simpa only [Function.comp_def, P] using hD.comp_hasDerivAt a hline
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp (ha.hasDerivWithinAt (s := Ici a))
  rw [Ici_sdiff_left] at hlim
  have hlow : period / μ / (2 * (1 + (1 / μ) * period)) ≤ L (1, 0) := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a)] with x hx
    have hx' : a < x := hx
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hx')]
    exact forcedPoincare_bias_sub_lower hμ hg hgN hx'.le
  have hq : 0 < (1 : ℝ) / μ := one_div_pos.mpr hμ
  exact (div_pos (div_pos period_pos hμ)
    (mul_pos (by norm_num) (by linarith only [mul_pos hq period_pos]))).trans_le hlow

/-- The forced return bias at any phase and integer winding is real analytic
as a function of amplitude, with the forcing and positive μ fixed. -/
theorem analyticAt_forcedPhaseBias {g : ℝ → ℝ} {N : ℝ≥0} {μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hzero : (∫ t in (0 : ℝ)..period, g t) = 0) (k : ℤ) (x₀ b : ℝ) :
    AnalyticAt ℝ (fun b' ↦ forcedPhaseBias g b' μ k x₀) b := by
  let a := forcedPhaseBias g b μ k x₀
  have hP := analyticAt_forcedPoincare hμ hg hgN a b x₀
  apply analyticAt_of_implicit_graph hP hP.differentiableAt.hasFDerivAt
    (forcedPoincare_fderiv_bias_pos hμ hg hgN a b x₀).ne'
    (forcedPhaseBias_lipschitz_amplitude hμ hg hgN hzero k x₀).continuous.continuousAt
    (c := x₀ + period * (k : ℝ))
  exact Eventually.of_forall fun y ↦ forcedPhaseBias_returns hμ hg hgN hzero y k x₀

/-- If the two analytic branches differ at some amplitude, their coincidence
set is closed and discrete. -/
theorem closed_discrete_forced_boundary_coincidences {g : ℝ → ℝ} {N : ℝ≥0} {μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hzero : (∫ t in (0 : ℝ)..period, g t) = 0) (k : ℤ)
    (hne : ∃ b, forcedPhaseBias g b μ k 0 ≠ forcedPhaseBias g b μ k π) :
    IsClosed {b : ℝ | forcedPhaseBias g b μ k 0 = forcedPhaseBias g b μ k π} ∧
      IsDiscrete {b : ℝ | forcedPhaseBias g b μ k 0 = forcedPhaseBias g b μ k π} := by
  let f : ℝ → ℝ := fun b ↦ forcedPhaseBias g b μ k 0
  let h : ℝ → ℝ := fun b ↦ forcedPhaseBias g b μ k π
  have hf : AnalyticOnNhd ℝ f univ := fun b _ ↦ analyticAt_forcedPhaseBias hμ hg hgN hzero k 0 b
  have hh : AnalyticOnNhd ℝ h univ := fun b _ ↦ analyticAt_forcedPhaseBias hμ hg hgN hzero k π b
  obtain ⟨b, hb⟩ := hne
  have hfh : f ≠ h := fun he ↦ hb (congrFun he b)
  apply isClosed_and_discrete_iff.mpr
  intro b
  apply disjoint_principal_right.mpr
  change ∀ᶠ x in 𝓝[≠] b, f x ≠ h x
  exact not_frequently.mp fun he ↦ hfh (hf.eq_of_frequently_eq hh he)

end Josephson

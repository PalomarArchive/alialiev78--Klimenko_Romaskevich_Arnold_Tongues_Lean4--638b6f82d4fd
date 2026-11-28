module

public import Josephson.AnalyticImplicit
public import Josephson.BiasDerivative
public import Josephson.ProjectiveFlow
import Josephson.LinearMonodromy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
# Analyticity of the boundary biases via an analytic linear return map

A component of the linear solution orthogonal to the initial direction
has the same regular zero as the lifted return equation.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Josephson

local notation "E" => ℝ × ℝ
local notation "End" => E →L[ℝ] E

private noncomputable def parallelCoordinate (x₀ : ℝ) : E →L[ℝ] ℝ :=
  cos (x₀ / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    sin (x₀ / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def perpendicularCoordinate (x₀ : ℝ) : E →L[ℝ] ℝ :=
  cos (x₀ / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    sin (x₀ / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ

private theorem parallel_halfAngle (x₀ x : ℝ) :
    parallelCoordinate x₀ (halfAngle x) = cos ((x - x₀) / 2) := by
  change cos (x₀ / 2) * cos (x / 2) + sin (x₀ / 2) * sin (x / 2) = _
  rw [sub_div, cos_sub]
  ring

private theorem perpendicular_halfAngle (x₀ x : ℝ) :
    perpendicularCoordinate x₀ (halfAngle x) = sin ((x - x₀) / 2) := by
  change cos (x₀ / 2) * sin (x / 2) - sin (x₀ / 2) * cos (x / 2) = _
  rw [sub_div, sin_sub]
  ring

private theorem analyticAt_arctan_zero : AnalyticAt ℝ arctan 0 := by
  let h₀ : cos (0 : ℝ) ≠ 0 := by simp
  have ha : AnalyticAt ℝ tan 0 := by
    rw [show tan = fun t : ℝ ↦ sin t / cos t by funext t; exact tan_eq_sin_div_cos t]
    exact analyticAt_sin.div analyticAt_cos h₀
  have hs : (0 : ℝ) ∈ tanPartialHomeomorph.source := by
    exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hd' : fderiv ℝ tan 0 = (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    have h := (hasDerivAt_tan h₀).hasFDerivAt.fderiv
    rw [h]
    ext
    simp
  have hh := tanPartialHomeomorph.analyticAt_symm' hs ha hd'
  simpa using hh

/-- A continuous angle lift of a nonzero analytic projective direction is analytic. -/
theorem analyticAt_of_positive_projective_lift {P : E → ℝ} {p₀ : E} (x₀ : ℝ)
    {M : E → End} (hP : ContinuousAt P p₀) (hMa : AnalyticAt ℝ M p₀)
    (hdir : ∀ p, ∃ r : ℝ, 0 < r ∧ M p (halfAngle x₀) = r • halfAngle (P p)) :
    AnalyticAt ℝ P p₀ := by
  let x₁ := P p₀
  let ξ := ContinuousLinearMap.apply ℝ E (halfAngle x₀)
  let U : E → ℝ := fun p ↦ parallelCoordinate x₁ (ξ (M p))
  let V : E → ℝ := fun p ↦ perpendicularCoordinate x₁ (ξ (M p))
  let T : E → ℝ := fun p ↦ (P p - x₁) / 2
  have hU : AnalyticAt ℝ U p₀ :=
    ((parallelCoordinate x₁).comp ξ).analyticAt _ |>.comp hMa
  have hV : AnalyticAt ℝ V p₀ :=
    ((perpendicularCoordinate x₁).comp ξ).analyticAt _ |>.comp hMa
  have hUV (p : E) : ∃ r : ℝ, 0 < r ∧ U p = r * cos (T p) ∧ V p = r * sin (T p) := by
    obtain ⟨r, hr, hm⟩ := hdir p
    refine ⟨r, hr, ?_, ?_⟩
    · change parallelCoordinate x₁ (M p (halfAngle x₀)) = _
      rw [hm, map_smul, smul_eq_mul, parallel_halfAngle]
    · change perpendicularCoordinate x₁ (M p (halfAngle x₀)) = _
      rw [hm, map_smul, smul_eq_mul, perpendicular_halfAngle]
  have hT₀ : T p₀ = 0 := by simp [T,x₁]
  have hu : U p₀ ≠ 0 := by
    obtain ⟨r,hr,h,_⟩ := hUV p₀
    simpa only [h, hT₀, cos_zero, mul_one] using hr.ne'
  have hv : V p₀ = 0 := by
    obtain ⟨r,hr,_,h⟩ := hUV p₀
    simp only [h, hT₀, sin_zero, mul_zero]
  have hQ : AnalyticAt ℝ (fun p ↦ V p / U p) p₀ := hV.div hU hu
  have hQa : AnalyticAt ℝ (fun p ↦ arctan (V p / U p)) p₀ :=
    analyticAt_arctan_zero.fun_comp_of_eq hQ (by rw [hv, zero_div])
  have hC : ContinuousAt T p₀ :=
    (hP.sub continuousAt_const).div_const 2
  have hsmall : ∀ᶠ p in 𝓝 p₀, T p ∈ Ioo (-(π / 2)) (π / 2) := by
    apply hC.preimage_mem_nhds
    rw [hT₀]
    exact Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos])
  have hT : AnalyticAt ℝ T p₀ := by
    apply hQa.congr
    filter_upwards [hsmall] with p hp
    obtain ⟨r,hr,h₁,h₂⟩ := hUV p
    rw [h₁,h₂,mul_div_mul_left _ _ hr.ne', ← tan_eq_sin_div_cos]
    exact arctan_tan hp.1 hp.2
  have hresult : AnalyticAt ℝ (fun p ↦ 2 * T p + x₁) p₀ :=
    (analyticAt_const.mul hT).add analyticAt_const
  apply hresult.congr
  filter_upwards with p
  change 2 * ((P p - x₁) / 2) + x₁ = P p
  ring

/-- Analyticity of the lifted return map follows from analytic dependence of
the projective linear system. -/
theorem analyticAt_poincare_of_linear {μ a b x₀ : ℝ} (hμ : 0 < μ)
    (M : E → ℝ → End) (hM₀ : ∀ p, M p 0 = 1)
    (hM : ∀ p t, t ∈ Icc 0 period → HasDerivWithinAt (M p)
      ((projectiveConstant μ + projectiveLinear μ t p) * M p t) (Icc 0 period) t)
    (hMa : AnalyticAt ℝ (fun p ↦ M p period) (a,b)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ poincare p.1 p.2 μ x₀) (a,b) :=
  analyticAt_of_positive_projective_lift x₀
    (poincare_hasFDerivAt_forcing hμ a b x₀).continuousAt hMa
    (fun p ↦ projective_transfer μ M hM₀ hM p.1 p.2 x₀)

/-- The lifted return map is real analytic in both forcing parameters at fixed μ > 0. -/
theorem analyticAt_poincare_forcing {μ : ℝ} (hμ : 0 < μ) (a b x₀ : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ poincare p.1 p.2 μ x₀) (a,b) := by
  obtain ⟨M, hM₀, hM, hMa⟩ := Volterra.exists_analytic_affine_solution
    (T := period) period_pos.le (fun _ ↦ projectiveConstant μ)
    (projectiveLinear μ) continuous_const (continuous_projectiveLinear μ)
  exact analyticAt_poincare_of_linear hμ M hM₀ hM (hMa _ _)

/-- Every prescribed-return bias is real analytic in the forcing amplitude for fixed μ > 0. -/
theorem analyticAt_phaseBias {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (x₀ b : ℝ) :
    AnalyticAt ℝ (fun b' ↦ phaseBias b' μ k x₀) b := by
  apply analyticAt_of_implicit_graph (analyticAt_poincare_forcing hμ (phaseBias b μ k x₀) b x₀)
    (poincare_hasFDerivAt_forcing hμ (phaseBias b μ k x₀) b x₀)
    (poincareForcingDerivative_bias_pos hμ (phaseBias b μ k x₀) b x₀).ne'
    (continuous_phaseBias hμ k x₀).continuousAt (c := x₀ + period * (k : ℝ))
  exact Eventually.of_forall fun y ↦ phaseBias_returns hμ y k x₀

end Josephson

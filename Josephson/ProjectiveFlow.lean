module

public import Josephson.GeneralizedForcing
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Projective linearization of the Josephson equation

The half-angle direction is lifted to a linear trajectory by a positive
radial factor. The resulting linear equation is affine in both forcing
parameters.
-/

@[expose] public section

open Real Set intervalIntegral
open scoped Interval Topology NNReal

namespace Josephson

local notation "E" => ℝ × ℝ
local notation "End" => E →L[ℝ] E
/-- Rotation by π/2 in the real linear system. -/
noncomputable def projectiveTurn : End :=
  (-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Exchange of the two coordinates in the real linear system. -/
noncomputable def projectiveMix : End :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The constant part of the linearized equation. -/
noncomputable def projectiveConstant (μ : ℝ) : E →L[ℝ] E :=
  (1 / (2 * μ)) • projectiveMix

/-- The forcing part of the linearized equation, linear in (a,b). -/
noncomputable def projectiveLinear (μ t : ℝ) : E →L[ℝ] (E →L[ℝ] E) :=
  ((1 / (2 * μ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + cos t •
    ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight projectiveTurn

/-- The forcing part of the linearized equation for a general time dependence. -/
noncomputable def forcedProjectiveLinear (g : ℝ → ℝ) (μ t : ℝ) : E →L[ℝ] (E →L[ℝ] E) :=
  ((1 / (2 * μ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + g t •
    ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight projectiveTurn

/-- The fixed initial projective direction in the half-angle coordinate. -/
noncomputable def halfAngle (x : ℝ) : E :=
  (cos (x / 2), sin (x / 2))

/-- The positive scale making the normalized half-angle direction a solution
of the linear equation. -/
noncomputable def halfAngleRadius (μ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (∫ s in (0 : ℝ)..t, (1 / (2 * μ)) * sin (x s))

private theorem halfAngleRadius_deriv {μ : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 period)) {t : ℝ} (ht : t ∈ Icc 0 period) :
    HasDerivWithinAt (halfAngleRadius μ x)
      (halfAngleRadius μ x t * ((1 / (2 * μ)) * sin (x t))) (Icc 0 period) t := by
  let F : ℝ → ℝ := fun s ↦ (1 / (2 * μ)) * sin (x s)
  have hf : ContinuousOn F (Icc 0 period) :=
    continuousOn_const.mul (continuous_sin.comp_continuousOn hx)
  have hi : IntervalIntegrable F MeasureTheory.volume 0 t :=
    (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas := hf.stronglyMeasurableAtFilter_nhdsWithin
    (μ := MeasureTheory.volume) measurableSet_Icc t
  let : Fact (t ∈ Icc 0 period) := ⟨ht⟩
  exact (integral_hasDerivWithinAt_right (s := Icc 0 period) (t := Icc 0 period)
    hi hmeas (hf t ht)).exp

private theorem projectiveConstant_apply (μ : ℝ) (v : E) :
    projectiveConstant μ v = ((1 / (2 * μ)) * v.2, (1 / (2 * μ)) * v.1) := rfl

private theorem forcedProjectiveLinear_apply (g : ℝ → ℝ) (μ t : ℝ) (p v : E) :
    forcedProjectiveLinear g μ t p v =
      (-((p.1 + p.2 * g t) / (2 * μ)) * v.2, ((p.1 + p.2 * g t) / (2 * μ)) * v.1) := by
  ext
  · change (1 / (2 * μ) * (p.1 + g t * p.2)) * (-v.2) = _
    ring
  · change (1 / (2 * μ) * (p.1 + g t * p.2)) * v.1 = _
    ring

theorem continuous_forcedProjectiveLinear {g : ℝ → ℝ} (hg : Continuous g) (μ : ℝ) :
    Continuous (forcedProjectiveLinear g μ) := by
  unfold forcedProjectiveLinear
  have hc : Continuous (fun t : ℝ ↦ (1 / (2 * μ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ +
      g t • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by fun_prop
  exact ((ContinuousLinearMap.smulRightL ℝ E End).flip projectiveTurn).continuous.comp hc

/-- A forced trajectory with cosine response yields a real linear trajectory. -/
theorem forced_projective_deriv {g : ℝ → ℝ} {a b μ : ℝ} {x : ℝ → ℝ}
    (hx : IsForcedTrajectory cos g a b μ x)
    {t : ℝ} (ht : t ∈ Icc 0 period) :
    HasDerivWithinAt (fun s ↦ halfAngleRadius μ x s • halfAngle (x s))
      ((projectiveConstant μ + forcedProjectiveLinear g μ t (a, b))
        (halfAngleRadius μ x t • halfAngle (x t))) (Icc 0 period) t := by
  let R := halfAngleRadius μ x t
  let u := cos (x t / 2)
  let v := sin (x t / 2)
  let q : ℝ := 1 / (2 * μ)
  let B := (a + b * g t) / (2 * μ)
  have hsin : sin (x t) = 2 * v * u := by
    rw [show x t = 2 * (x t / 2) by ring, sin_two_mul]
  have hcos : cos (x t) = u ^ 2 - v ^ 2 := by
    rw [show x t = 2 * (x t / 2) by ring, cos_two_mul']
  have hu : u ^ 2 + v ^ 2 = 1 := by
    simpa only [u, v, add_comm] using sin_sq_add_cos_sq (x t / 2)
  have hx' : HasDerivWithinAt x (forcedRhs cos g a b μ t (x t)) (Icc 0 period) t := hx t ht
  have hh : HasDerivWithinAt (fun r ↦ x r / 2)
      (B + q * (u ^ 2 - v ^ 2)) (Icc 0 period) t := by
    convert hx'.div_const 2 using 1
    unfold B q forcedRhs
    rw [hcos]
    ring
  have hθ := hh.cos.prodMk hh.sin
  have hR := halfAngleRadius_deriv (μ := μ) hx.continuousOn ht
  have hd := hR.smul hθ
  have heq : (projectiveConstant μ + forcedProjectiveLinear g μ t (a,b))
      (halfAngleRadius μ x t • halfAngle (x t)) =
      R • (-v * (B + q * (u^2 - v^2)), u * (B + q * (u^2-v^2))) +
        (R * (q * sin (x t))) • (u,v) := by
    rw [add_apply, projectiveConstant_apply, forcedProjectiveLinear_apply]
    rw [hsin]
    apply Prod.ext
    · change q * (R * v) + (-B) * (R * v) =
        R * (-v * (B + q * (u^2-v^2))) + R * (q * (2*v*u)) * u
      linear_combination -(q * R * v) * hu
    · change q * (R * u) + B * (R * u) =
        R * (u * (B + q * (u^2-v^2))) + R * (q * (2*v*u)) * v
      linear_combination -(q * R * u) * hu
  rw [heq]
  exact hd

/-- A fundamental solution of the affine linear system realizes the lifted
return angle, up to the positive radial factor. -/
theorem forced_projective_transfer {g : ℝ → ℝ} {N : ℝ}
    (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N) (μ : ℝ) (M : E → ℝ → (E →L[ℝ] E))
    (hM₀ : ∀ p, M p 0 = 1)
    (hM : ∀ p t, t ∈ Icc 0 period → HasDerivWithinAt (M p)
      ((projectiveConstant μ + forcedProjectiveLinear g μ t p) * M p t) (Icc 0 period) t)
    (a b x₀ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ M (a,b) period (halfAngle x₀) = r • halfAngle (forcedPoincare cos g a b μ x₀) := by
  obtain ⟨x, hx, hx₀⟩ :=
    exists_forcedTrajectory Real.lipschitzWith_cos hg abs_cos_le_one hgN a b μ x₀
  let y : ℝ → E := fun t ↦ M (a,b) t (halfAngle x₀)
  let z : ℝ → E := fun t ↦ halfAngleRadius μ x t • halfAngle (x t)
  let C : ℝ → End := fun t ↦ projectiveConstant μ + forcedProjectiveLinear g μ t (a,b)
  have hy (t : ℝ) (ht : t ∈ Icc 0 period) :
      HasDerivWithinAt y (C t (y t)) (Icc 0 period) t := by
    have hd := (hM (a,b) t ht).clm_apply (hasDerivWithinAt_const t (Icc 0 period) (halfAngle x₀))
    simpa only [y,C,mul_apply_eq_comp, ContinuousLinearMap.comp_apply, map_zero, add_zero] using hd
  have hz (t : ℝ) (ht : t ∈ Icc 0 period) :
      HasDerivWithinAt z (C t (z t)) (Icc 0 period) t := forced_projective_deriv hx ht
  have hc : Continuous C :=
    continuous_const.add ((continuous_forcedProjectiveLinear hg μ).clm_apply continuous_const)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hc.norm.continuousOn
  let K' : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hL (t : ℝ) (ht : t ∈ Ico 0 period) :
      LipschitzOnWith K' (C t) (univ : Set E) :=
    (C t).lipschitzWith.weaken (show ‖C t‖₊ ≤ K' from
      (hK ⟨t, ⟨ht.1,ht.2.le⟩, rfl⟩).trans (le_max_left _ _)) |>.lipschitzOnWith
  have h₀ : y 0 = z 0 := by
    simp only [y, z, hM₀, one_apply_eq_self, hx₀, halfAngleRadius,
      integral_same, exp_zero, one_smul]
  have hderiv {f : ℝ → E} (hf : ∀ t ∈ Icc 0 period,
      HasDerivWithinAt f (C t (f t)) (Icc 0 period) t) (t : ℝ) (ht : t ∈ Ico 0 period) :
      HasDerivWithinAt f (C t (f t)) (Ici t) t :=
    (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have he : EqOn y z (Icc 0 period) := ODE_solution_unique_of_mem_Icc_right hL
    (fun t ht ↦ (hy t ht).continuousWithinAt) (hderiv hy) (fun _ _ ↦ trivial)
    (fun t ht ↦ (hz t ht).continuousWithinAt) (hderiv hz) (fun _ _ ↦ trivial) h₀
  refine ⟨halfAngleRadius μ x period, exp_pos _, ?_⟩
  rw [forcedPoincare_eq Real.lipschitzWith_cos hx hx₀]
  exact he ⟨period_pos.le,le_rfl⟩

theorem continuous_projectiveLinear (μ : ℝ) : Continuous (projectiveLinear μ) :=
  continuous_forcedProjectiveLinear continuous_cos μ

/-- A Josephson trajectory yields the corresponding solution of the real linear system. -/
theorem projective_deriv {a b μ : ℝ} {x : ℝ → ℝ} (hx : IsTrajectory a b μ x)
    {t : ℝ} (ht : t ∈ Icc 0 period) :
    HasDerivWithinAt (fun s ↦ halfAngleRadius μ x s • halfAngle (x s))
      ((projectiveConstant μ + projectiveLinear μ t (a, b))
        (halfAngleRadius μ x t • halfAngle (x t))) (Icc 0 period) t :=
  forced_projective_deriv (g := cos) hx ht

/-- A fundamental solution of the affine linear system realizes the lifted
return angle, up to the positive radial factor. -/
theorem projective_transfer (μ : ℝ) (M : E → ℝ → (E →L[ℝ] E))
    (hM₀ : ∀ p, M p 0 = 1)
    (hM : ∀ p t, t ∈ Icc 0 period → HasDerivWithinAt (M p)
      ((projectiveConstant μ + projectiveLinear μ t p) * M p t) (Icc 0 period) t)
    (a b x₀ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ M (a,b) period (halfAngle x₀) = r • halfAngle (poincare a b μ x₀) :=
  forced_projective_transfer continuous_cos abs_cos_le_one μ M hM₀ hM a b x₀

end Josephson

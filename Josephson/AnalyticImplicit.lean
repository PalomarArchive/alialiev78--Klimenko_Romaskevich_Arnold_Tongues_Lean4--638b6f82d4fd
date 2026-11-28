module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Analytic implicit graph in two variables

The local inverse of `(x,y) ↦ (F(x,y),y)` recovers any continuous graph
on which the first coordinate is constant.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Josephson

private theorem linear_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    L (x,y) = x * L (1,0) + y * L (0,1) := by
  have he : (x,y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    _ = L (x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ))) := congrArg L he
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- Analyticity of a continuous implicit graph at a regular zero. -/
theorem analyticAt_of_implicit_graph {F : ℝ × ℝ → ℝ} {A : ℝ → ℝ} {b c : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (hF : AnalyticAt ℝ F (A b, b))
    (hD : HasFDerivAt F L (A b, b)) (hL : L (1,0) ≠ 0)
    (hA : ContinuousAt A b) (hzero : ∀ᶠ y in 𝓝 b, F (A y,y) = c) :
    AnalyticAt ℝ A b := by
  let H : ℝ × ℝ → ℝ × ℝ := fun p ↦ (F p, p.2)
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hH : AnalyticAt ℝ H (A b,b) :=
    hF.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _)
  have hd : HasFDerivAt H D (A b,b) :=
    hD.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have hbij : Function.Bijective D := by
    constructor
    · intro p q he
      have h2 := congrArg Prod.snd he
      change p.2 = q.2 at h2
      have h1 := congrArg Prod.fst he
      change L p = L q at h1
      have h1' : p.1 * L (1,0) + p.2 * L (0,1) =
          q.1 * L (1,0) + q.2 * L (0,1) := by
        rcases p with ⟨x,y⟩
        rcases q with ⟨u,v⟩
        change L (x,y) = L (u,v) at h1
        rwa [linear_apply_pair L x y, linear_apply_pair L u v] at h1
      rw [h2, add_left_inj] at h1'
      exact Prod.ext (mul_right_cancel₀ hL h1') h2
    · intro p
      refine ⟨((p.1 - p.2 * L (0,1)) / L (1,0), p.2), ?_⟩
      apply Prod.ext
      · change L ((p.1 - p.2 * L (0,1)) / L (1,0), p.2) = p.1
        rw [linear_apply_pair, div_mul_cancel₀ _ hL, sub_add_cancel]
      · rfl
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have he : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = D := by
    unfold e
    exact ContinuousLinearEquiv.coe_ofBijective ..
  have hstrict : HasStrictFDerivAt H (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (A b,b) := by
    rw [he, ← hd.fderiv]
    exact hH.hasStrictFDerivAt
  let U := hstrict.toOpenPartialHomeomorph H
  have hU : (A b,b) ∈ U.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hai : AnalyticAt ℝ U.symm (H (A b,b)) := by
    apply U.analyticAt_symm' hU hH
    exact hd.fderiv.trans he.symm
  have hH₀ : H (A b,b) = (c,b) := Prod.ext hzero.self_of_nhds rfl
  rw [hH₀] at hai
  let j : ℝ → ℝ × ℝ := fun y ↦ (c,y)
  have hj : AnalyticAt ℝ j b := analyticAt_const.prod analyticAt_id
  have hG : AnalyticAt ℝ (fun y ↦ (U.symm (j y)).1) b := by
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (hai.comp hj)
  apply hG.congr
  have hAc : ContinuousAt (fun y ↦ (A y,y)) b := hA.prodMk continuousAt_id
  have hsource : ∀ᶠ y in 𝓝 b, (A y,y) ∈ U.source :=
    hAc.preimage_mem_nhds (U.open_source.mem_nhds hU)
  filter_upwards [hsource, hzero] with y hy hz
  have hh : H (A y,y) = j y := Prod.ext hz rfl
  rw [← hh]
  exact congrArg Prod.fst (U.left_inv hy)

end Josephson

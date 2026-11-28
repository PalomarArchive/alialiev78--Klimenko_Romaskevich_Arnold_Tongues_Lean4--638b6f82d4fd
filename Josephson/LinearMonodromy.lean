module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! Analytic dependence of linear differential equations on a parameter. -/

@[expose] public section

open Set MeasureTheory
open scoped Interval Topology

namespace Josephson
namespace Volterra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {T : ℝ} (hT : 0 ≤ T)

private abbrev Path (A : Type*) [TopologicalSpace A] (T : ℝ) := C(Icc (0 : ℝ) T, A)

noncomputable def pathExtend (f : C(Icc (0 : ℝ) T, A)) (x : ℝ) : A := f (projIcc 0 T hT x)

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem continuous_pathExtend (f : Path A T) : Continuous (pathExtend hT f) :=
  f.continuous.comp continuous_projIcc

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem pathExtend_of_mem (f : Path A T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    pathExtend hT f x = f ⟨x, hx⟩ := by
  simp only [pathExtend, projIcc_of_mem, hx]

private noncomputable def applyIntegral (a f : Path A T) : Path A T where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT f s
  continuous_toFun := (intervalIntegral.continuous_primitive (μ := volume)
    (fun x y ↦ ((continuous_pathExtend hT a).mul (continuous_pathExtend hT f)).intervalIntegrable x y)
    0).comp continuous_subtype_val

omit [CompleteSpace A] in
private theorem integral_apply_bound (a f : Path A T) (t : Icc (0 : ℝ) T) :
    ‖applyIntegral hT a f t‖ ≤ ‖a‖ * ‖f‖ * (t : ℝ) := by
  change ‖∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT f s‖ ≤ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (t : ℝ)) (C := ‖a‖ * ‖f‖)
    (f := fun s ↦ pathExtend hT a s * pathExtend hT f s) (fun s _ ↦ (norm_mul_le _ _).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
        (norm_nonneg _) (norm_nonneg _)))
  simpa only [sub_zero, abs_of_nonneg t.2.1] using h

omit [CompleteSpace A] in
private theorem norm_integral_bound (a f : Path A T) :
    ‖applyIntegral hT a f‖ ≤ (T * ‖a‖) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ (T * ‖a‖) * ‖f‖)).2
  intro t
  calc
    ‖applyIntegral hT a f t‖ ≤ ‖a‖ * ‖f‖ * (t : ℝ) := integral_apply_bound hT a f t
    _ ≤ ‖a‖ * ‖f‖ * T := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
    _ = _ := by ring

private noncomputable def operator (a : Path A T) : Path A T →L[ℝ] Path A T :=
  { toFun := applyIntegral hT a
    map_add' := by
      intro x y
      ext t
      change (∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * (pathExtend hT x s + pathExtend hT y s)) =
        (∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT x s) +
          ∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT y s
      simp only [mul_add]
      exact intervalIntegral.integral_add
        (((continuous_pathExtend hT a).mul (continuous_pathExtend hT x)).intervalIntegrable _ _)
        (((continuous_pathExtend hT a).mul (continuous_pathExtend hT y)).intervalIntegrable _ _)
    map_smul' := by
      intro r x
      ext t
      change (∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * (r • pathExtend hT x s)) =
        r • ∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT x s
      simp_rw [mul_smul_comm]
      exact intervalIntegral.integral_smul _ _ : Path A T →ₗ[ℝ] Path A T }.mkContinuous
    (T * ‖a‖) (norm_integral_bound hT a)

omit [CompleteSpace A] in
private theorem operator_apply (a f : Path A T) (t : Icc (0 : ℝ) T) :
    operator hT a f t = ∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT f s := rfl

private noncomputable def operatorLinear : Path A T →ₗ[ℝ] (Path A T →L[ℝ] Path A T) where
    toFun := operator hT
    map_add' := by
      intro a b
      ext f t
      change (∫ s in (0 : ℝ)..(t : ℝ), (pathExtend hT a s + pathExtend hT b s) * pathExtend hT f s) =
        (∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT f s) +
          ∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT b s * pathExtend hT f s
      simp only [add_mul]
      exact intervalIntegral.integral_add
        (((continuous_pathExtend hT a).mul (continuous_pathExtend hT f)).intervalIntegrable _ _)
        (((continuous_pathExtend hT b).mul (continuous_pathExtend hT f)).intervalIntegrable _ _)
    map_smul' := by
      intro r a
      ext f t
      change (∫ s in (0 : ℝ)..(t : ℝ), (r • pathExtend hT a s) * pathExtend hT f s) =
        r • ∫ s in (0 : ℝ)..(t : ℝ), pathExtend hT a s * pathExtend hT f s
      simp_rw [smul_mul_assoc]
      exact intervalIntegral.integral_smul _ _

private noncomputable def operatorCLM : Path A T →L[ℝ] (Path A T →L[ℝ] Path A T) :=
  { toLinearMap := operatorLinear (A := A) hT
    cont := AddMonoidHomClass.continuous_of_bound (operatorLinear (A := A) hT) T (fun a ↦
      (operator hT a).opNorm_le_bound (mul_nonneg hT (norm_nonneg a))
        (norm_integral_bound hT a)) }

omit [CompleteSpace A] in
private theorem norm_pow_apply (a f : Path A T) (n : ℕ) (t : Icc (0 : ℝ) T) :
    ‖(operator hT a ^ n) f t‖ ≤ (‖a‖ ^ n * (t : ℝ) ^ n / (n.factorial : ℝ)) * ‖f‖ := by
  induction n generalizing t with
  | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
      exact ContinuousMap.norm_coe_le_norm f t
  | succ n ih =>
      let g : ℝ → A := fun s ↦ pathExtend hT a s * pathExtend hT ((operator hT a ^ n) f) s
      let B : ℝ := ‖a‖ * (‖a‖ ^ n / (n.factorial : ℝ)) * ‖f‖
      have g_cont : Continuous g :=
        (continuous_pathExtend hT a).mul (continuous_pathExtend hT _)
      have hB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t : ℝ)) :
          ‖g s‖ ≤ B * s ^ n := by
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
        have hi := ih ⟨s, hs'⟩
        have hnon : 0 ≤ s := hs.1
        dsimp only [g]
        rw [pathExtend_of_mem hT a hs', pathExtend_of_mem hT _ hs']
        calc
          _ ≤ ‖a ⟨s, hs'⟩‖ * ‖(operator hT a ^ n) f ⟨s, hs'⟩‖ := norm_mul_le _ _
          _ ≤ ‖a‖ * ((‖a‖ ^ n * s ^ n / (n.factorial : ℝ)) * ‖f‖) :=
            mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) hi (norm_nonneg _) (norm_nonneg _)
          _ = B * s ^ n := by dsimp [B]; ring
      rw [pow_succ', mul_apply_eq_comp, operator_apply]
      change ‖∫ s in (0 : ℝ)..(t : ℝ), g s‖ ≤ _
      calc
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖g s‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), B * s ^ n :=
          intervalIntegral.integral_mono_on t.2.1 (g_cont.norm.intervalIntegrable _ _)
            ((continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _) hB
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
            sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          dsimp only [B]
          rw [pow_succ ‖a‖, div_mul_eq_div_div]
          ring_nf

omit [CompleteSpace A] in
private theorem norm_pow_operator (a : Path A T) (n : ℕ) :
    ‖operator hT a ^ n‖ ≤ (T * ‖a‖) ^ n / (n.factorial : ℝ) := by
  have hnon : 0 ≤ (T * ‖a‖) ^ n / (n.factorial : ℝ) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hnon
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hnon (norm_nonneg _))).2
  intro t
  calc
    _ ≤ (‖a‖ ^ n * (t : ℝ) ^ n / (n.factorial : ℝ)) * ‖f‖ := norm_pow_apply hT a f n t
    _ ≤ (‖a‖ ^ n * T ^ n / (n.factorial : ℝ)) * ‖f‖ := by
      gcongr
      · exact t.2.1
      · exact t.2.2
    _ = _ := by rw [mul_pow, mul_comm (T ^ n)]

private theorem isUnit_one_sub_of_summable {R : Type*} [NormedRing R] (V : R) (h : Summable (fun n : ℕ ↦ V ^ n)) :
    IsUnit (1 - V) :=
  ⟨⟨1 - V, ∑' n : ℕ, V ^ n, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩, rfl⟩

private theorem summable_of_factorial_bound {R : Type*} [NormedRing R] [CompleteSpace R]
    (V : R) (c : ℝ) (hb : ∀ n : ℕ, ‖V ^ n‖ ≤ c ^ n / (n.factorial : ℝ)) :
    Summable (fun n : ℕ ↦ V ^ n) :=
  (Real.summable_pow_div_factorial c).of_norm_bounded hb

private theorem isUnit_one_sub_operator (a : Path A T) :
    IsUnit (1 - operator hT a) :=
  isUnit_one_sub_of_summable (operator hT a)
    (summable_of_factorial_bound (operator hT a) (T * ‖a‖) (norm_pow_operator hT a))

/-- Volterra integration solves the linear IVP for every continuous coefficient path.
The solution depends analytically on that path in the uniform norm. -/
theorem exists_analytic_integral_solution :
    ∃ solve : C(Icc (0 : ℝ) T, A) → C(Icc (0 : ℝ) T, A),
      (∀ a, AnalyticAt ℝ solve a) ∧
      (∀ a t, solve a t = 1 + ∫ s in (0 : ℝ)..(t : ℝ),
        pathExtend hT a s * pathExtend hT (solve a) s) := by
  let paths := C(Icc (0 : ℝ) T, A)
  let H : paths → (paths →L[ℝ] paths) := fun a ↦ (1 : paths →L[ℝ] paths) - operatorCLM hT a
  let initial : paths := ContinuousMap.const _ (1 : A)
  refine ⟨fun a ↦ Ring.inverse (H a) initial, ?_, ?_⟩
  · intro a
    have hu : IsUnit (H a) := isUnit_one_sub_operator hT a
    have hinv : AnalyticAt ℝ Ring.inverse (H a) := by
      rw [← hu.unit_spec]
      exact analyticAt_inverse (𝕜 := ℝ) (A := paths →L[ℝ] paths) hu.unit
    have hV : AnalyticAt ℝ (fun x : paths ↦ operatorCLM hT x) a := by
      exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := paths)
        (F := paths →L[ℝ] paths) (operatorCLM hT) a
    have ha := (analyticAt_const (v := (1 : paths →L[ℝ] paths)) (x := a)).sub hV
    let eval : (paths →L[ℝ] paths) →L[ℝ] paths := ContinuousLinearMap.apply ℝ paths initial
    exact (eval.analyticAt _).comp (hinv.comp ha)
  · intro a t
    let sol := Ring.inverse (H a) initial
    have hu : IsUnit (H a) := isUnit_one_sub_operator hT a
    have hmul : H a * Ring.inverse (H a) = 1 := Ring.mul_inverse_cancel (H a) hu
    have hf : sol - operatorCLM hT a sol = initial := by
      have hop := congrArg (fun K : paths →L[ℝ] paths ↦ K initial) hmul
      simpa only [H, mul_apply_eq_comp, sub_apply,
        one_apply_eq_self, sol] using hop
    have ht := congrArg (fun x : paths ↦ x t) hf
    change sol t - operator hT a sol t = (1 : A) at ht
    have hh : sol t = 1 + operator hT a sol t := (sub_eq_iff_eq_add).1 ht
    rw [operator_apply] at hh
    exact hh


private noncomputable def parameterLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : C(Icc (0 : ℝ) T, E →L[ℝ] A)) : E →ₗ[ℝ] C(Icc (0 : ℝ) T, A) where
  toFun p := ⟨fun t ↦ L t p, (ContinuousLinearMap.apply ℝ A p).continuous.comp L.continuous⟩
  map_add' := by intro p q; ext t; exact (L t).map_add p q
  map_smul' := by intro r p; ext t; exact (L t).map_smul r p

/-- Pointwise application of a continuous operator family on a compact time interval
as a bounded linear map from parameters to paths. -/
private noncomputable def parameterPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : C(Icc (0 : ℝ) T, E →L[ℝ] A)) : E →L[ℝ] C(Icc (0 : ℝ) T, A) :=
  (parameterLinear L).mkContinuous ‖L‖ (fun p ↦ by
    apply (ContinuousMap.norm_le (parameterLinear L p)
      (mul_nonneg (norm_nonneg L) (norm_nonneg p))).2
    intro t
    exact ((L t).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm L t) (norm_nonneg p)))

/-- A linear ODE in a real Banach algebra has a fundamental solution with analytic
dependence on parameters that enter the coefficient affinely at each time. -/
theorem exists_analytic_affine_solution (hT : 0 ≤ T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C₀ : ℝ → A) (L : ℝ → E →L[ℝ] A)
    (hC : Continuous C₀) (hL : Continuous L) :
    ∃ sol : E → ℝ → A,
      (∀ p, sol p 0 = 1) ∧
      (∀ p t, t ∈ Icc 0 T →
        HasDerivWithinAt (sol p) ((C₀ t + L t p) * sol p t) (Icc 0 T) t) ∧
      ∀ p₀ t, AnalyticAt ℝ (fun p ↦ sol p t) p₀ := by
  obtain ⟨solve, ha, hsolve⟩ := exists_analytic_integral_solution (A := A) hT
  let Cpath : C(Icc (0 : ℝ) T, A) := ⟨fun t ↦ C₀ t, hC.comp continuous_subtype_val⟩
  let Lpath : C(Icc (0 : ℝ) T, E →L[ℝ] A) := ⟨fun t ↦ L t, hL.comp continuous_subtype_val⟩
  let F : E → C(Icc (0 : ℝ) T, A) := fun p ↦ Cpath + parameterPath Lpath p
  let sol : E → ℝ → A := fun p ↦ pathExtend hT (solve (F p))
  refine ⟨sol, ?_, ?_, ?_⟩
  · intro p
    have hm : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    rw [show sol p 0 = solve (F p) ⟨0, hm⟩ from pathExtend_of_mem hT _ hm, hsolve]
    simp
  · intro p t ht
    let g : ℝ → A := fun s ↦ pathExtend hT (F p) s * sol p s
    have hg : Continuous g :=
      (continuous_pathExtend hT (F p)).mul (continuous_pathExtend hT (solve (F p)))
    have hd : HasDerivAt (fun x ↦ 1 + ∫ s in (0 : ℝ)..x, g s) (g t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).const_add 1
    have hd' := hd.hasDerivWithinAt.congr_of_mem (s := Icc 0 T) (f₁ := sol p) ?_ ht
    · rw [show g t = (C₀ t + L t p) * sol p t by
        dsimp only [g]
        rw [pathExtend_of_mem hT _ ht]
        rfl] at hd'
      exact hd'
    · intro s hs
      rw [show sol p s = solve (F p) ⟨s, hs⟩ from pathExtend_of_mem hT _ hs, hsolve]
  · intro p t
    have hFa : AnalyticAt ℝ F p := analyticAt_const.add ((parameterPath Lpath).analyticAt p)
    let ev : C(Icc (0 : ℝ) T, A) →L[ℝ] A :=
      ContinuousMap.evalCLM ℝ (projIcc 0 T hT t)
    exact (ev.analyticAt _).comp ((ha (F p)).comp hFa)

end Volterra
end Josephson

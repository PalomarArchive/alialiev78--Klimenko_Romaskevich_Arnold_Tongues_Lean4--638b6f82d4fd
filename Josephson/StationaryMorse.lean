module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A smooth local quadratic coordinate at a nondegenerate critical point

Dividing the integral Taylor remainder by the square of the displacement
gives a smooth factor even at the critical point. Its signed square root
gives an orientation-preserving coordinate by the inverse function theorem.
-/

@[expose] public section

open Filter Function MeasureTheory Real Set
open scoped Interval Topology

namespace Josephson

private theorem hasDerivAt_weightedAverage {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {w : ℝ → ℝ} (hw : Continuous w) (t x : ℝ) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..1, w s * g (t + s * y))
      (∫ s in (0 : ℝ)..1, (w s * s) * deriv g (t + s * x)) x := by
  let F : ℝ → ℝ → ℝ := fun y s ↦ w s * g (t + s * y)
  let D : ℝ → ℝ → ℝ := fun y s ↦ (w s * s) * deriv g (t + s * y)
  have hgd : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg).2
  have hgc : Continuous g := hg.continuous
  have hF (y : ℝ) : Continuous (F y) := by unfold F; fun_prop
  have hD : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
  have hDx : Continuous (D x) := by
    change Continuous ((Function.uncurry D) ∘ (fun s : ℝ ↦ (x, s)))
    exact hD.comp (by fun_prop)
  have hd (y s : ℝ) : HasDerivAt (fun v ↦ F v s) (D y s) y := by
    have h₁ : HasDerivAt (fun v : ℝ ↦ t + s * v) s y := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul s).const_add t
    have h₂ := ((hg.differentiable (by norm_num) (t + s * y)).hasDerivAt.comp y h₁).const_mul (w s)
    convert h₂ using 1
    · rfl
    · dsimp only [D]
      ring
  let K : Set (ℝ × ℝ) := Metric.closedBall x 1 ×ˢ Icc 0 1
  have hK : IsCompact K := (isCompact_closedBall x 1).prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(x, 0), Metric.mem_closedBall_self zero_le_one,
    left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨m, _, hm⟩ := hK.exists_isMaxOn hKne hD.norm.continuousOn
  let bound : ℝ := ‖Function.uncurry D m‖
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (s := Metric.closedBall x 1) (bound := fun _ ↦ bound)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable)
    ((hF x).intervalIntegrable 0 1) hDx.aestronglyMeasurable
    (Eventually.of_forall fun s hs y hy ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      exact hm (show (y, s) ∈ K from ⟨hy, Ioc_subset_Icc_self hs⟩))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ y _ ↦ hd y s)).2

private theorem contDiff_two_weightedAverage {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {w : ℝ → ℝ} (hw : Continuous w) (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ ∫ s in (0 : ℝ)..1, w s * g (t + s * y)) := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 (deriv g) := by
    have hh : ContDiff ℝ (1 + 1) g := by convert hg using 1; norm_num
    exact (contDiff_succ_iff_deriv.mp hh).2.2
  have hd : ∀ x, HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..1, w s * g (t + s * y))
      (∫ s in (0 : ℝ)..1, (w s * s) * deriv g (t + s * x)) x :=
    hasDerivAt_weightedAverage hg₁ hw t
  have hd' := hasDerivAt_weightedAverage hg' (hw.mul continuous_id) t
  have hG : ContDiff ℝ 1 (fun y ↦ ∫ s in (0 : ℝ)..1, (w s * s) * deriv g (t + s * y)) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x ↦ (hd' x).differentiableAt, ?_⟩
    rw [show deriv (fun y ↦ ∫ s in (0 : ℝ)..1, (w s * s) * deriv g (t + s * y)) =
      (fun y ↦ ∫ s in (0 : ℝ)..1, ((w s * s) * s) * deriv (deriv g) (t + s * y))
      from funext fun x ↦ (hd' x).deriv]
    have hgd : Continuous (deriv (deriv g)) := (contDiff_one_iff_deriv.mp hg').2
    simp only [intervalIntegral.integral_of_le zero_le_one]
    have hh : Continuous (Function.uncurry
      (fun y s : ℝ ↦ ((w s * s) * s) * deriv (deriv g) (t + s * y))) := by
      unfold Function.uncurry
      fun_prop
    convert continuous_parametric_integral_of_continuous (μ := volume)
      hh (s := Icc (0 : ℝ) 1) isCompact_Icc using 1
    ext y
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  have htwo : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [htwo, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_, ?_⟩
  · intro he
    contradiction
  · rw [show deriv (fun y ↦ ∫ s in (0 : ℝ)..1, w s * g (t + s * y)) =
      (fun y ↦ ∫ s in (0 : ℝ)..1, (w s * s) * deriv g (t + s * y))
      from funext fun x ↦ (hd x).deriv]
    exact hG

/-- The quadratic Taylor coefficient, extended smoothly through the critical point. -/
noncomputable def stationaryTaylorFactor (f : ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv f) (t + s * u)

theorem stationaryTaylorFactor_zero (f : ℝ → ℝ) (t : ℝ) :
    stationaryTaylorFactor f t 0 = deriv (deriv f) t / 2 := by
  unfold stationaryTaylorFactor
  simp only [mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const]
  change (∫ s in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 : ℝ)) s - id s) * _ = _
  rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (continuous_id.intervalIntegrable 0 1), intervalIntegral.integral_const]
  have h := integral_pow (n := 1) (a := (0 : ℝ)) (b := 1)
  simp only [pow_one] at h
  change (∫ s in (0 : ℝ)..1, id s) = _ at h
  rw [h]
  norm_num [smul_eq_mul]
  ring

/-- The exact second-order Taylor identity at a critical point. -/
theorem stationaryTaylorFactor_spec {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {t : ℝ} (hc : deriv f t = 0) (u : ℝ) :
    f (t + u) = f t + u ^ 2 * stationaryTaylorFactor f t u := by
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (x := t) (y := u)
    (fun z _ ↦ hf.contDiffAt (x := t + z • u))
  simp [Finset.sum_range_succ, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedDeriv_succ, hc, smul_eq_mul] at h
  rw [h, stationaryTaylorFactor, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  ring

/-- A `C⁴` phase has a `C²` quadratic Taylor factor. -/
theorem stationaryTaylorFactor_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (t : ℝ) :
    ContDiff ℝ 2 (stationaryTaylorFactor f t) := by
  have hfour : (4 : WithTop ℕ∞) = 3 + 1 := by norm_num
  have hthree : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
  rw [hfour] at hf
  have hd := (contDiff_succ_iff_deriv.mp hf).2.2
  rw [hthree] at hd
  exact contDiff_two_weightedAverage (contDiff_succ_iff_deriv.mp hd).2.2
    (continuous_const.sub continuous_id) t

/-- An orientation-preserving quadratic coordinate near a nondegenerate critical point. -/
theorem exists_stationary_morse_chart {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {t : ℝ}
    (hc : deriv f t = 0) (hn : deriv (deriv f) t ≠ 0) :
    ∃ chart : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ chart.source ∧ chart 0 = 0 ∧
      HasDerivAt chart (√(|deriv (deriv f) t| / 2)) 0 ∧
      ContDiffOn ℝ 2 chart chart.source ∧ ContDiffOn ℝ 2 chart.symm chart.target ∧
      StrictMonoOn chart chart.source ∧ (∀ u ∈ chart.source, 0 < deriv chart u) ∧
      ∀ u ∈ chart.source,
        f (t + u) = f t + (if 0 < deriv (deriv f) t then (1 : ℝ) else -1) * chart u ^ 2 := by
  let d := deriv (deriv f) t
  let σ : ℝ := if 0 < d then 1 else -1
  let a : ℝ → ℝ := fun u ↦ σ * stationaryTaylorFactor f t u
  let θ : ℝ → ℝ := fun u ↦ u * √(a u)
  have hσsq : σ ^ 2 = 1 := by
    unfold σ
    split <;> norm_num
  have hσd : σ * d = |d| := by
    unfold σ
    split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_nonpos (le_of_not_gt h)]
  have ha0 : a 0 = |d| / 2 := by
    simp only [a, stationaryTaylorFactor_zero, ← mul_div_assoc]
    exact congrArg (· / 2) hσd
  have hapos : 0 < a 0 := ha0 ▸ half_pos (abs_pos.mpr hn)
  have hA : ContDiff ℝ 2 a := contDiff_const.mul (stationaryTaylorFactor_contDiff hf t)
  have hA' : ContDiff ℝ 1 (deriv a) := by
    have hA₂ : ContDiff ℝ (1 + 1) a := by convert hA using 1; norm_num
    exact (contDiff_succ_iff_deriv.mp hA₂).2.2
  have hθ (u : ℝ) (hu : 0 < a u) : ContDiffAt ℝ 2 θ u :=
    contDiffAt_id.mul (hA.contDiffAt.sqrt hu.ne')
  let v : ℝ → ℝ := fun u ↦ √(a u) + u * ((1 / (2 * √(a u))) * deriv a u)
  have hdθ (u : ℝ) (hu : 0 < a u) : HasDerivAt θ (v u) u := by
    have hda := (hA.differentiable (by norm_num) u).hasDerivAt
    have hds := (hasDerivAt_sqrt hu.ne').comp u hda
    simpa only [θ, v, Pi.mul_def, id_eq, Function.comp_apply, one_mul] using
      (hasDerivAt_id u).mul hds
  have hv0 : v 0 = √(|d| / 2) := by simp [v, ha0]
  have hdθ0 : HasDerivAt θ (√(|d| / 2)) 0 := hv0 ▸ hdθ 0 hapos
  have hv0pos : 0 < v 0 := by
    simpa only [v, zero_mul, add_zero] using Real.sqrt_pos.2 hapos
  have hV : ContinuousAt v 0 := by
    have hs : Continuous (fun u ↦ √(a u)) := Real.continuous_sqrt.comp hA.continuous
    have hdiv : ContinuousAt (fun u ↦ 1 / (2 * √(a u))) 0 :=
      continuousAt_const.div (continuousAt_const.mul hs.continuousAt)
        (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hapos).ne')
    exact hs.continuousAt.add (continuousAt_id.mul (hdiv.mul hA'.continuous.continuousAt))
  have haNear : ∀ᶠ u in 𝓝 0, 0 < a u :=
    continuousAt_const.eventually_lt hA.continuous.continuousAt hapos
  have hvNear : ∀ᶠ u in 𝓝 0, 0 < v u := continuousAt_const.eventually_lt hV hv0pos
  have hequiv := hdθ0.hasFDerivAt_equiv (hv0 ▸ hv0pos.ne')
  let E := (hθ 0 hapos).toOpenPartialHomeomorph θ hequiv (by norm_num)
  have hE : (0 : ℝ) ∈ E.source :=
    (hθ 0 hapos).mem_toOpenPartialHomeomorph_source hequiv (by norm_num)
  have hall : {u | u ∈ E.source ∧ 0 < a u ∧ 0 < v u} ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (E.open_source.mem_nhds hE) (haNear.and hvNear)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hall
  have hI : Ioo (-R) R ⊆ {u | u ∈ E.source ∧ 0 < a u ∧ 0 < v u} := by
    intro u hu
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using
      (show -R < u ∧ u < R from hu)
  let chart := E.restrOpen (Ioo (-R) R) isOpen_Ioo
  have hSource : chart.source = Ioo (-R) R := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr (fun _ hu ↦ (hI hu).1)]
  have hData {u : ℝ} (hu : u ∈ chart.source) : 0 < a u ∧ 0 < v u :=
    (hI (hSource ▸ hu)).2
  have hChart : ContDiffOn ℝ 2 chart chart.source :=
    fun u hu ↦ (hθ u (hData hu).1).contDiffWithinAt
  have hChart' (u) (hu : u ∈ chart.source) : 0 < deriv chart u := by
    change 0 < deriv θ u
    rw [(hdθ u (hData hu).1).deriv]
    exact (hData hu).2
  have hChart_mono : StrictMonoOn chart chart.source := by
    apply strictMonoOn_of_deriv_pos (hSource.symm ▸ convex_Ioo (-R) R) hChart.continuousOn
    intro u hu
    exact hChart' u (interior_subset hu)
  have hChart_symm : ContDiffOn ℝ 2 chart.symm chart.target := by
    intro z hz
    have hu := chart.map_target hz
    apply ContDiffAt.contDiffWithinAt
    exact chart.contDiffAt_symm_deriv (hData hu).2.ne' hz
      (hdθ _ (hData hu).1) (hθ _ (hData hu).1)
  refine ⟨chart, ?_, by simp [chart, E, θ], hdθ0, hChart, hChart_symm, hChart_mono, hChart', ?_⟩
  · rw [hSource]
    exact ⟨neg_lt_zero.mpr hR, hR⟩
  · intro u hu
    change f (t + u) = f t + σ * θ u ^ 2
    have hθsq : θ u ^ 2 = u ^ 2 * a u := by
      rw [show θ u = u * √(a u) from rfl, mul_pow, Real.sq_sqrt (hData hu).1.le]
    rw [stationaryTaylorFactor_spec (hf.of_le (by norm_num)) hc u, hθsq]
    change f t + u ^ 2 * stationaryTaylorFactor f t u =
      f t + σ * (u ^ 2 * (σ * stationaryTaylorFactor f t u))
    linear_combination -u ^ 2 * stationaryTaylorFactor f t u * hσsq

end Josephson

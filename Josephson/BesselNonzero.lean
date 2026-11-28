module

public import Josephson.BesselODE
import Josephson.Flow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Order recurrences and nontriviality of integer-order Bessel functions

Integration of the time derivative of the sine of the reference phase relates the
cosine Fourier integrals at three successive orders. The resulting recurrences
propagate any hypothetical vanishing on the positive half-line to order zero.
-/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Interval NNReal Topology

namespace Josephson

/-- The two adjacent-order recurrences for the Bessel integral. -/
theorem besselJ_order_recurrences (k : ℤ) (z : ℝ) :
    z * besselJ (k - 1) z = (k : ℝ) * besselJ k z + z * besselJ_deriv k z ∧
    z * besselJ (k + 1) z = (k : ℝ) * besselJ k z - z * besselJ_deriv k z := by
  let θ : ℝ → ℝ := fun t ↦ (k : ℝ) * t - z * sin t
  let C : ℝ → ℝ := fun t ↦ cos (θ t)
  let G : ℝ → ℝ := fun t ↦ cos (θ t) * cos t
  let H : ℝ → ℝ := fun t ↦ sin (θ t) * sin t
  have hθ (t : ℝ) : HasDerivAt θ ((k : ℝ) - z * cos t) t := by
    convert (((hasDerivAt_id t).const_mul (k : ℝ)).sub
      ((hasDerivAt_sin t).const_mul z)) using 1
    · rfl
    · simp
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ t).continuousAt
  have hCc : Continuous C := continuous_cos.comp hθc
  have hGc : Continuous G := hCc.mul continuous_cos
  have hHc : Continuous H := (continuous_sin.comp hθc).mul continuous_sin
  have hC : IntervalIntegrable C MeasureTheory.volume 0 period := hCc.intervalIntegrable _ _
  have hG : IntervalIntegrable G MeasureTheory.volume 0 period := hGc.intervalIntegrable _ _
  have hH : IntervalIntegrable H MeasureTheory.volume 0 period := hHc.intervalIntegrable _ _
  have hsinp : sin period = 0 := by unfold period; exact sin_two_pi
  have hθzero : sin (θ 0) = 0 := by simp [θ]
  have hθperiod : sin (θ period) = 0 := by
    dsimp only [θ]
    rw [hsinp, mul_zero, sub_zero, period]
    simpa only [zero_add, sin_zero] using sin_add_int_mul_two_pi 0 k
  have hd (t : ℝ) : HasDerivAt (fun t ↦ sin (θ t)) ((k : ℝ) * C t - z * G t) t := by
    convert (hθ t).sin using 1
    simp only [C, G]
    ring
  have hcross : z * (∫ t in (0 : ℝ)..period, G t) =
      (k : ℝ) * (∫ t in (0 : ℝ)..period, C t) := by
    have hFTC := integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ sin (θ t)) (f' := fun t ↦ (k : ℝ) * C t - z * G t)
      (fun t (_ : t ∈ [[(0 : ℝ), period]]) ↦ hd t)
      ((hC.const_mul _).sub (hG.const_mul _))
    rw [integral_sub (hC.const_mul _) (hG.const_mul _), integral_const_mul,
      integral_const_mul, hθperiod, hθzero, sub_self] at hFTC
    exact (sub_eq_zero.mp hFTC).symm
  have hminus : besselJ (k - 1) z =
      ((∫ t in (0 : ℝ)..period, G t + H t) / period) := by
    unfold besselJ
    congr 1
    apply integral_congr
    intro t _
    change cos ((↑(k - 1) : ℝ) * t - z * sin t) =
      cos (θ t) * cos t + sin (θ t) * sin t
    rw [show (↑(k - 1) : ℝ) * t - z * sin t = θ t - t by
      push_cast
      simp only [θ]
      ring, cos_sub]
  have hplus : besselJ (k + 1) z =
      ((∫ t in (0 : ℝ)..period, G t - H t) / period) := by
    unfold besselJ
    congr 1
    apply integral_congr
    intro t _
    change cos ((↑(k + 1) : ℝ) * t - z * sin t) =
      cos (θ t) * cos t - sin (θ t) * sin t
    rw [show (↑(k + 1) : ℝ) * t - z * sin t = θ t + t by
      push_cast
      simp only [θ]
      ring, cos_add]
  constructor
  · rw [hminus, integral_add hG hH]
    change z * (((∫ t in (0 : ℝ)..period, G t) + (∫ t in (0 : ℝ)..period, H t)) / period) =
      (k : ℝ) * ((∫ t in (0 : ℝ)..period, C t) / period) +
        z * ((∫ t in (0 : ℝ)..period, H t) / period)
    linear_combination (1 / period) * hcross
  · rw [hplus, integral_sub hG hH]
    change z * (((∫ t in (0 : ℝ)..period, G t) - (∫ t in (0 : ℝ)..period, H t)) / period) =
      (k : ℝ) * ((∫ t in (0 : ℝ)..period, C t) / period) -
        z * ((∫ t in (0 : ℝ)..period, H t) / period)
    linear_combination (1 / period) * hcross

/-- The zeroth Bessel integral at zero is the constant average one. -/
theorem besselJ_zero_zero : besselJ 0 0 = 1 := by
  simp [besselJ, integral_const, period_pos.ne']

private theorem zero_orders (k : ℤ) (h : ∀ z > 0, besselJ k z = 0) :
    (∀ z > 0, besselJ (k - 1) z = 0) ∧ (∀ z > 0, besselJ (k + 1) z = 0) := by
  have hderiv (z : ℝ) (hz : 0 < z) : besselJ_deriv k z = 0 := by
    have heq : besselJ k =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact h w hw
    have hzero : HasDerivAt (besselJ k) 0 z := by
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq
    exact (hasDerivAt_besselJ k z).unique hzero
  constructor
  · intro z hz
    have hr := (besselJ_order_recurrences k z).1
    rw [h z hz, hderiv z hz, mul_zero, mul_zero, add_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hz.ne'
  · intro z hz
    have hr := (besselJ_order_recurrences k z).2
    rw [h z hz, hderiv z hz, mul_zero, mul_zero, sub_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hz.ne'

/-- At every integer order the Bessel integral is nontrivial on the positive half-line. -/
theorem exists_pos_besselJ_ne_zero (k : ℤ) :
    ∃ z : ℝ, 0 < z ∧ besselJ k z ≠ 0 := by
  let V (k : ℤ) : Prop := ∀ z > 0, besselJ k z = 0
  have hzero : ¬ V 0 := by
    intro h
    have hc : Continuous (besselJ 0) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_besselJ 0 z).continuousAt
    have hclosed : IsClosed {z : ℝ | besselJ 0 z = 0} := isClosed_eq hc continuous_const
    have hsub : closure (Ioi (0 : ℝ)) ⊆ {z : ℝ | besselJ 0 z = 0} :=
      closure_minimal (fun z hz ↦ h z hz) hclosed
    have hmem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
    have hbad : besselJ 0 0 = 0 := hsub hmem
    rw [besselJ_zero_zero] at hbad
    exact one_ne_zero hbad
  have hn (n : ℕ) : ¬ V (n : ℤ) := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      intro hn
      apply ih
      have h := (zero_orders ((n + 1 : ℕ) : ℤ) hn).1
      simpa only [Int.natCast_succ, add_sub_cancel_right] using h
  have hm (n : ℕ) : ¬ V (-(n : ℤ)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, neg_zero] using hzero
    | succ n ih =>
      intro hn
      apply ih
      have h := (zero_orders (-((n + 1 : ℕ) : ℤ)) hn).2
      have hstep : (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by
        simp only [Int.natCast_succ]
        ring
      rwa [hstep] at h
  have hk : ¬ V k := by
    cases k with
    | ofNat n => exact hn n
    | negSucc n => simpa [Int.negSucc_eq] using hm (n + 1)
  by_contra! h
  exact hk h


private theorem linear_system_lipschitz (A B : ℝ) {K : ℝ≥0}
    (hK : 1 ≤ (K : ℝ)) (hAB : |A| + |B| ≤ K) :
    LipschitzWith K (fun (u : ℝ × ℝ) ↦ (u.2, A * u.1 + B * u.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let D : ℝ := max |x.1 - y.1| |x.2 - y.2|
  have h₁ : |x.1 - y.1| ≤ D := le_max_left _ _
  have h₂ : |x.2 - y.2| ≤ D := le_max_right _ _
  have hD : 0 ≤ D := (abs_nonneg _).trans h₁
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
  change |x.2 - y.2| ≤ (K : ℝ) * D ∧
    |A * x.1 + B * x.2 - (A * y.1 + B * y.2)| ≤ (K : ℝ) * D
  constructor
  · exact h₂.trans (le_mul_of_one_le_left hD hK)
  · rw [show A * x.1 + B * x.2 - (A * y.1 + B * y.2) =
      A * (x.1 - y.1) + B * (x.2 - y.2) by ring]
    refine (abs_add_le ..).trans ?_
    simp_rw [abs_mul]
    calc
      _ ≤ |A| * D + |B| * D := add_le_add
        (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
      _ = (|A| + |B|) * D := (add_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hAB hD

/-- The Bessel function and its first derivative cannot vanish at the same
positive argument. This is uniqueness for the regular first-order system
on intervals bounded away from zero. -/
theorem besselJ_pair_ne_zero (k : ℤ) {z : ℝ} (hz : 0 < z) :
    (besselJ k z, besselJ_deriv k z) ≠ (0, 0) := by
  intro heq
  obtain ⟨w, hw, hwJ⟩ := exists_pos_besselJ_ne_zero k
  let a := min w z / 2
  let b := max w z + 1
  have ha : 0 < a := div_pos (lt_min hw hz) (by norm_num)
  have hwi : w ∈ Ioo a b := by
    constructor
    · dsimp [a]
      linarith [min_le_left w z]
    · dsimp [b]
      linarith [le_max_left w z]
  have hzi : z ∈ Ioo a b := by
    constructor
    · dsimp [a]
      linarith [min_le_right w z]
    · dsimp [b]
      linarith [le_max_right w z]
  let A : ℝ → ℝ := fun t ↦ -(1 - (k : ℝ) ^ 2 / t ^ 2)
  let B : ℝ → ℝ := fun t ↦ -(1 / t)
  have htpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha.trans_le ht.1
  have hAc : ContinuousOn A (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun t ht ↦ pow_ne_zero 2 (htpos t ht).ne'))).neg
  have hBc : ContinuousOn B (Icc a b) :=
    (continuousOn_const.div continuousOn_id (fun t ht ↦ (htpos t ht).ne')).neg
  let M : ℝ → ℝ := fun t ↦ |A t| + |B t|
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_isMaxOn
    ⟨w, Ioo_subset_Icc_self hwi⟩ (hAc.abs.add hBc.abs)
  let K : ℝ≥0 := ⟨max 1 (M r), zero_le_one.trans (le_max_left _ _)⟩
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t u ↦ (u.2, A t * u.1 + B t * u.2)
  let f : ℝ → ℝ × ℝ := fun x ↦ (besselJ k x, besselJ_deriv k x)
  let g : ℝ → ℝ × ℝ := fun _ ↦ (0, 0)
  have hv (t : ℝ) (ht : t ∈ Ioo a b) :
      LipschitzOnWith K (v t) Set.univ :=
    (linear_system_lipschitz (A t) (B t) (show 1 ≤ (K : ℝ) from le_max_left _ _)
      ((isMaxOn_iff.mp hr t (Ioo_subset_Icc_self ht)).trans
        (show M r ≤ (K : ℝ) from le_max_right _ _))).lipschitzOnWith
  have hf (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (v t (f t)) t ∧ f t ∈ Set.univ := by
    refine ⟨?_, mem_univ _⟩
    have htp := htpos t (Ioo_subset_Icc_self ht)
    have hode : besselJ_deriv2 k t = A t * besselJ k t + B t * besselJ_deriv k t := by
      dsimp [A, B]
      field_simp [htp.ne']
      linear_combination besselJ_ode k t
    have hd := (hasDerivAt_besselJ k t).prodMk (hasDerivAt_besselJ_deriv k t)
    simpa only [v, f, hode] using hd
  have hg (t : ℝ) (_ : t ∈ Ioo a b) : HasDerivAt g (v t (g t)) t ∧ g t ∈ Set.univ := by
    have hv0 : v t (g t) = (0 : ℝ × ℝ) := by
      unfold v g
      ext <;> simp
    rw [hv0]
    exact ⟨hasDerivAt_const t ((0, 0) : ℝ × ℝ), mem_univ _⟩
  have hh := ODE_solution_unique_of_mem_Ioo hv hzi hf hg (show f z = g z from heq) hwi
  exact hwJ (congrArg Prod.fst hh)

/-- In particular, the Bessel integral is nontrivial arbitrarily far along
the positive real axis. -/
theorem exists_gt_besselJ_ne_zero (k : ℤ) (r : ℝ) :
    ∃ z > r, besselJ k z ≠ 0 := by
  by_contra! h
  let z := max r 0 + 1
  have hz : 0 < z := by dsimp [z]; linarith [le_max_right r 0]
  have hrz : r < z := by dsimp [z]; linarith [le_max_left r 0]
  have heq : besselJ k =ᶠ[𝓝 z] (fun _ ↦ 0) := by
    filter_upwards [Ioi_mem_nhds hrz] with w hw
    exact h w hw
  have hd := (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq heq
  exact besselJ_pair_ne_zero k hz
    (Prod.ext (h z hrz) ((hasDerivAt_besselJ k z).unique hd))

end Josephson

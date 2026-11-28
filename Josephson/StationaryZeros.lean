module

public import Josephson.CorrectedBesselEstimate
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! Simple zeros and periodic integration for the general forcing profile. -/

@[expose] public section

open Filter Function MeasureTheory Real Set intervalIntegral
open scoped ContDiff Interval Topology

namespace Josephson

/-- A continuous function with nonzero derivative at each zero has a closed discrete zero set. -/
theorem closed_discrete_simpleZeros {g : ℝ → ℝ} (hg : Continuous g)
    (hsimple : ∀ t, g t = 0 → deriv g t ≠ 0) :
    IsClosed {t : ℝ | g t = 0} ∧ IsDiscrete {t : ℝ | g t = 0} := by
  apply isClosed_and_discrete_iff.mpr
  intro t
  apply disjoint_principal_right.mpr
  change ∀ᶠ u in 𝓝[≠] t, g u ≠ 0
  by_cases ht : g t = 0
  · have h := hsimple t ht
    have hd : DifferentiableAt ℝ g t := by
      by_contra hn
      exact h (deriv_zero_of_not_differentiableAt hn)
    exact hd.hasDerivAt.eventually_ne h
  · exact (hg.continuousAt.eventually_ne ht).filter_mono nhdsWithin_le_nhds

/-- A compact set contains only finitely many simple zeros. -/
theorem finite_simpleZeros_on_compact {g : ℝ → ℝ} {K : Set ℝ} (hg : Continuous g)
    (hsimple : ∀ t, g t = 0 → deriv g t ≠ 0) (hK : IsCompact K) :
    {t : ℝ | t ∈ K ∧ g t = 0}.Finite := by
  obtain ⟨hc, hd⟩ := closed_discrete_simpleZeros hg hsimple
  exact (hK.inter_right hc).finite (hd.mono inter_subset_right)

/-- A whole period can be integrated over with neither endpoint a stationary point. -/
theorem exists_nonzero_period_start {g : ℝ → ℝ} (hg : Continuous g)
    (hperiodic : Periodic g period) (hsimple : ∀ t, g t = 0 → deriv g t ≠ 0) :
    ∃ s ∈ Ioo (0 : ℝ) period, g s ≠ 0 ∧ g (s + period) ≠ 0 := by
  have hfinite := finite_simpleZeros_on_compact hg hsimple (isCompact_Icc (α := ℝ)
    (a := 0) (b := period))
  obtain ⟨s, hs, hsz⟩ := (Ioo_infinite period_pos).exists_notMem_finite hfinite
  have hne : g s ≠ 0 := fun h ↦ hsz ⟨Ioo_subset_Icc_self hs, h⟩
  exact ⟨s, hs, hne, by simpa only [hperiodic s] using hne⟩

private theorem no_flatZero_on_period {g : ℝ → ℝ} {L₀ L₃ t : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (ht : t ∈ Ico 0 period) (hz : g t = 0) : ¬ HasDerivAt g 0 t := by
  intro hd
  let η : ℝ := 1 / (2 * L₃)
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : ∀ᶠ y in 𝓝 t, |g y| ≤ η * |y - t| := by
    simpa only [hz, smul_zero, sub_zero, Real.norm_eq_abs] using hd.isLittleO.bound hη
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  have htT : 0 < period - t := sub_pos.mpr ht.2
  obtain ⟨r, hr, hmin⟩ := exists_between
    (show 0 < min δ (min (period - t) ((1 / L₀) / η)) by positivity)
  have hrδ : r < δ := hmin.trans_le (min_le_left _ _)
  have hrT : r < period - t := hmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : η * r < 1 / L₀ := (lt_div_iff₀' hη).mp
    (hmin.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let A : Set ℝ := {y : ℝ | |g y| < η * r}
  have hle : Ioo t (t + r) ⊆ A ∩ Ioc 0 period := by
    intro y hy
    have hy₀ : 0 < y - t := sub_pos.mpr hy.1
    have hyr : y - t < r := by linarith only [hy.2]
    have hyδ : y ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hy₀]
      exact hyr.trans hrδ
    have hgy := hball hyδ
    change |g y| ≤ η * |y - t| at hgy
    rw [abs_of_pos hy₀] at hgy
    exact ⟨hgy.trans_lt (mul_lt_mul_of_pos_left hyr hη), ht.1.trans_lt hy.1,
      le_of_lt (hy.2.trans (by linarith only [hrT]))⟩
  have hvol : volume (A ∩ Ioc 0 period) ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioc]))
  have hlower := measureReal_mono hle hvol
  rw [Real.volume_real_Ioo_of_le (le_add_of_nonneg_right hr.le), add_sub_cancel_left,
    ← measureReal_restrict_apply' measurableSet_Ioc] at hlower
  have hrle := hlower.trans (hsub (η * r) (mul_pos hη hr) hrε)
  have hηeq : L₃ * η = 1 / 2 := by dsimp [η]; field_simp
  rw [← mul_assoc, hηeq] at hrle
  linarith only [hr, hrle]

/-- A differentiable periodic forcing with a linear sublevel bound has only simple zeros. -/
theorem simpleZeros_of_forcingSublevelBound {g : ℝ → ℝ} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hperiodic : Periodic g period) (hderiv : Differentiable ℝ g) :
    ∀ t, g t = 0 → deriv g t ≠ 0 := by
  intro t hz hdt
  let n : ℤ := ⌊t / period⌋
  let r := t - (n : ℝ) * period
  have hr : r ∈ Ico 0 period := ⟨Int.sub_floor_div_mul_nonneg t period_pos,
    Int.sub_floor_div_mul_lt t period_pos⟩
  have hrt : r + (n : ℝ) * period = t := by dsimp [r]; ring
  have hper (y : ℝ) : g (y + (n : ℝ) * period) = g y := (hperiodic.int_mul n) y
  have hgr : g r = 0 := by rw [← hper r, hrt, hz]
  have hdt' : HasDerivAt g 0 t := hdt ▸ (hderiv t).hasDerivAt
  rw [← hrt] at hdt'
  have hdr := hdt'.comp r ((hasDerivAt_id r).add_const ((n : ℝ) * period))
  rw [show g ∘ (fun y : ℝ ↦ id y + (n : ℝ) * period) = g from funext hper,
    zero_mul] at hdr
  exact no_flatZero_on_period h₀ h₃ hsub hr hgr hdr

/-- The phase primitive gains one derivative from a continuous forcing. -/
theorem contDiff_responsePrimitive {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) (responsePrimitive g) := by
  have hd (t : ℝ) := responsePrimitive_deriv hg.continuous t
  refine contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
  rw [show deriv (responsePrimitive g) = g from funext fun t ↦ (hd t).deriv]
  exact hg

/-- At integer winding, the cosine in the general Bessel profile is periodic. -/
theorem periodic_forcedBessel_integrand {g : ℝ → ℝ} (hg : Continuous g)
    (hperiodic : Periodic g period) (hzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (k : ℤ) (z : ℝ) :
    Periodic (fun t ↦ cos ((k : ℝ) * t - z * responsePrimitive g t)) period := by
  intro t
  simp only [responsePrimitive_periodic hg hperiodic hzero t]
  rw [show (k : ℝ) * (t + period) - z * responsePrimitive g t =
    ((k : ℝ) * t - z * responsePrimitive g t) + (k : ℝ) * (2 * π) by unfold period; ring,
    cos_add_int_mul_two_pi]

/-- At integer winding, the complex exponential in the general Bessel profile is periodic. -/
theorem periodic_forcedBessel_complex_integrand {g : ℝ → ℝ} (hg : Continuous g)
    (hperiodic : Periodic g period) (hzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (k : ℤ) (z : ℝ) :
    Periodic (fun t ↦ Complex.exp
      (((k : ℝ) * t - z * responsePrimitive g t : ℝ) * Complex.I)) period := by
  intro t
  simp only [responsePrimitive_periodic hg hperiodic hzero t, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_intCast]
  rw [show ((k : ℂ) * ((t : ℂ) + (period : ℂ)) - (z : ℂ) * (responsePrimitive g t : ℂ)) * Complex.I =
    ((k : ℂ) * (t : ℂ) - (z : ℂ) * (responsePrimitive g t : ℂ)) * Complex.I +
      (k : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast [period]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The general Bessel profile is given by the average over any full translated period. -/
theorem forcedBesselJ_eq_shifted_integral {g : ℝ → ℝ} (hg : Continuous g)
    (hperiodic : Periodic g period) (hzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (k : ℤ) (z s : ℝ) : forcedBesselJ g k (-z) =
    (∫ t in s..s + period, cos (z * responsePrimitive g t + (k : ℝ) * t)) / period := by
  unfold forcedBesselJ
  congr 1
  simpa only [zero_add, add_zero, neg_mul, sub_neg_eq_add, add_comm] using
    (periodic_forcedBessel_integrand hg hperiodic hzero k (-z)).intervalIntegral_add_eq 0 s

end Josephson

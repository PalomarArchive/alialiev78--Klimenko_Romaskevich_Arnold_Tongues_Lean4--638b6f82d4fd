module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Assembly of stationary and nonstationary interval contributions. -/

@[expose] public section

open Filter Real Set
open scoped BigOperators Interval Topology

namespace Josephson

/-- The complex oscillatory integral after multiplying by the stationary-phase scale. -/
noncomputable def scaledPhaseIntegral (P : ℝ → ℝ) (A : ℝ → ℂ) (a b z : ℝ) : ℂ :=
  (√z : ℂ) * (∫ t in a..b, A t * Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)))

/-- The leading coefficient from one side of a nondegenerate stationary point. -/
noncomputable def stationaryHalfCoefficient (P : ℝ → ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t * (√(π / (2 * |deriv (deriv P) t|)) : ℂ) *
    Complex.exp (Complex.I * ((Real.sign (deriv (deriv P) t) * (π / 4) : ℝ) : ℂ))

/-- The leading contribution of an interior stationary point. -/
noncomputable def stationaryContribution (P : ℝ → ℝ) (A : ℝ → ℂ) (z t : ℝ) : ℂ :=
  2 * Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) * stationaryHalfCoefficient P A t

/-- The scaled integral is additive across adjacent intervals. -/
theorem scaledPhaseIntegral_add {P : ℝ → ℝ} {A : ℝ → ℂ}
    (hP : Continuous P) (hA : Continuous A) (a b c z : ℝ) :
    scaledPhaseIntegral P A a b z + scaledPhaseIntegral P A b c z =
      scaledPhaseIntegral P A a c z := by
  have hc : Continuous (fun t : ℝ ↦ A t * Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ))) :=
    hA.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hP))))
  simp only [scaledPhaseIntegral, ← mul_add]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)]

/-- A limit with the oscillation factored out gives the corresponding
oscillatory leading term, since the phase factor has norm one. -/
theorem restore_phase {P : ℝ → ℝ} {A : ℝ → ℂ} {a b t : ℝ} {c : ℂ}
    (h : Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
      scaledPhaseIntegral P A a b z) atTop (𝓝 c)) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) * c) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
      scaledPhaseIntegral P A a b z - c) atTop (𝓝 0) := by
    simpa only [sub_self] using h.sub (tendsto_const_nhds (x := c))
  rw [tendsto_zero_iff_norm_tendsto_zero] at hdiff ⊢
  refine hdiff.congr' (Eventually.of_forall fun z ↦ ?_)
  let θ := Complex.I * ((z * P t : ℝ) : ℂ)
  have hneg : -θ = -Complex.I * ((z * P t : ℝ) : ℂ) := by simp only [θ, neg_mul]
  have hnorm : ‖Complex.exp θ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hcancel : Complex.exp θ * Complex.exp (-θ) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    _ = ‖Complex.exp θ *
        (Complex.exp (-θ) * scaledPhaseIntegral P A a b z - c)‖ := by
      rw [norm_mul, hnorm, one_mul, hneg]
    _ = _ := by rw [mul_sub, ← mul_assoc, hcancel, one_mul]

section Assembly

variable {P : ℝ → ℝ} {A : ℝ → ℂ}
variable (hP : Continuous P) (hA : Continuous A)
variable
  (haway : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Icc a b, deriv P t ≠ 0) →
    Tendsto (scaledPhaseIntegral P A a b) atTop (𝓝 0))

include hP hA haway in
private theorem single_stationary_point {a b t : ℝ} {cL cR : ℂ} (ht : t ∈ Ioo a b)
    (hzero : ∀ x ∈ Icc a b, deriv P x = 0 ↔ x = t)
    (hnear : ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
        scaledPhaseIntegral P A (t - ε) t z) atTop (𝓝 cL) ∧
      Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
        scaledPhaseIntegral P A t (t + ε) z) atTop (𝓝 cR)) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) * (cL + cR))
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hlocal⟩ := hnear
  have hmin : 0 < min δ (min (t - a) (b - t)) :=
    lt_min hδ (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  obtain ⟨ε, hε, hεmin⟩ := exists_between hmin
  have hεδ : ε < δ := hεmin.trans_le (min_le_left _ _)
  have hεa : ε < t - a := hεmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεb : ε < b - t := hεmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hL : ∀ x ∈ Icc a (t - ε), deriv P x ≠ 0 := by
    intro x hx h
    have he := (hzero x ⟨hx.1, by linarith [hx.2, ht.2]⟩).1 h
    linarith [hx.2]
  have hR : ∀ x ∈ Icc (t + ε) b, deriv P x ≠ 0 := by
    intro x hx h
    have he := (hzero x ⟨by linarith [hx.1, ht.1], hx.2⟩).1 h
    linarith [hx.1]
  have h₁ := haway a (t - ε) (by linarith) hL
  have h₄ := haway (t + ε) b (by linarith) hR
  obtain ⟨hleft, hright⟩ := hlocal ε ⟨hε, hεδ⟩
  have h₂ := restore_phase hleft
  have h₃ := restore_phase hright
  have hfull := ((h₁.add h₂).add h₃).add h₄
  simp only [add_zero] at hfull
  refine hfull.congr' (Eventually.of_forall fun z ↦ ?_)
  dsimp
  rw [← scaledPhaseIntegral_add hP hA a (t + ε) b z,
    ← scaledPhaseIntegral_add hP hA a t (t + ε) z,
    ← scaledPhaseIntegral_add hP hA a (t - ε) t z]
  ring

include hP hA haway in
/-- Assemble the leading stationary-phase term from prescribed left and right
limits at each interior critical point. Only the points in the given interval
need local limits, and their two coefficients may differ. -/
theorem assemble_stationary_phase_of_coefficients (cL cR : ℝ → ℂ)
    (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcrit : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ deriv P t = 0)
    (hint : ∀ t ∈ s, t ∈ Ioo a b)
    (hnear : ∀ t ∈ s, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
        scaledPhaseIntegral P A (t - ε) t z) atTop (𝓝 (cL t)) ∧
      Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
        scaledPhaseIntegral P A t (t + ε) z) atTop (𝓝 (cR t))) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      ∑ t ∈ s, Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) * (cL t + cR t)) atTop (𝓝 0) := by
  induction s using Finset.strongInductionOn generalizing a b
  rename_i s ih
  by_cases hs : s.Nonempty
  · let t := s.min' hs
    have ht : t ∈ s := s.min'_mem hs
    have hmin (x : ℝ) (hx : x ∈ s.erase t) : t < x := by
      obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
      exact lt_of_le_of_ne (s.min'_le x hx') hne.symm
    have ht' := hint t ht
    obtain ⟨c, htc, hcb, hc⟩ :
        ∃ c : ℝ, t < c ∧ c < b ∧ ∀ x ∈ s.erase t, c < x := by
      by_cases hs' : (s.erase t).Nonempty
      · let r := (s.erase t).min' hs'
        have hr : r ∈ s.erase t := (s.erase t).min'_mem hs'
        have hrt := hmin r hr
        obtain ⟨c, htc, hcr⟩ := exists_between hrt
        refine ⟨c, htc, hcr.trans (hint r (Finset.mem_erase.mp hr).2).2, ?_⟩
        exact fun x hx ↦ hcr.trans_le ((s.erase t).min'_le x hx)
      · obtain ⟨c, htc, hcb⟩ := exists_between ht'.2
        exact ⟨c, htc, hcb, fun x hx ↦ (hs' ⟨x, hx⟩).elim⟩
    have hleft : ∀ x ∈ Icc a c, deriv P x = 0 ↔ x = t := by
      intro x hx
      constructor
      · intro hz
        have hm := (hcrit x).2 ⟨⟨hx.1, hx.2.trans hcb.le⟩, hz⟩
        by_contra hxt
        exact (not_lt_of_ge hx.2) (hc x (Finset.mem_erase.mpr ⟨hxt, hm⟩))
      · rintro rfl
        exact ((hcrit t).1 ht).2
    have hl := single_stationary_point hP hA haway
      (show t ∈ Ioo a c from ⟨ht'.1, htc⟩) hleft (hnear t ht)
    have hright (x : ℝ) : x ∈ s.erase t ↔ x ∈ Icc c b ∧ deriv P x = 0 := by
      constructor
      · intro hx
        have hm := (hcrit x).1 (Finset.mem_erase.mp hx).2
        exact ⟨⟨(hc x hx).le, hm.1.2⟩, hm.2⟩
      · rintro ⟨hx, hz⟩
        have hne : x ≠ t := ne_of_gt (htc.trans_le hx.1)
        exact Finset.mem_erase.mpr ⟨hne, (hcrit x).2
          ⟨⟨ht'.1.le.trans (htc.le.trans hx.1), hx.2⟩, hz⟩⟩
    have hr := ih (s.erase t) (Finset.erase_ssubset ht) hcb.le hright
      (fun x hx ↦ ⟨hc x hx, (hint x (Finset.mem_erase.mp hx).2).2⟩)
      (fun x hx ↦ hnear x (Finset.mem_erase.mp hx).2)
    have hsum := hl.add hr
    rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun z ↦ ?_)
    dsimp
    rw [← scaledPhaseIntegral_add hP hA a c b z, ← Finset.sum_erase_add _ _ ht]
    ring
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    have hnone : ∀ t ∈ Icc a b, deriv P t ≠ 0 := by
      intro t ht hzero
      exact Finset.notMem_empty t ((hcrit t).2 ⟨ht, hzero⟩)
    simpa only [Finset.sum_empty, sub_zero] using haway a b hab hnone

include hP hA haway in
/-- Add the interior critical-point contributions when the left and right limits
both have the nondegenerate stationary coefficient. -/
theorem assemble_stationary_phase
    (hnear : ∀ t : ℝ, deriv P t = 0 → deriv (deriv P) t ≠ 0 →
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          scaledPhaseIntegral P A (t - ε) t z) atTop (𝓝 (stationaryHalfCoefficient P A t)) ∧
        Tendsto (fun z : ℝ ↦ Complex.exp (-Complex.I * ((z * P t : ℝ) : ℂ)) *
          scaledPhaseIntegral P A t (t + ε) z) atTop (𝓝 (stationaryHalfCoefficient P A t)))
    (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hcrit : ∀ t : ℝ, t ∈ s ↔ t ∈ Icc a b ∧ deriv P t = 0)
    (hint : ∀ t ∈ s, t ∈ Ioo a b)
    (hnondeg : ∀ t ∈ s, deriv (deriv P) t ≠ 0) :
    Tendsto (fun z : ℝ ↦ scaledPhaseIntegral P A a b z -
      ∑ t ∈ s, stationaryContribution P A z t) atTop (𝓝 0) := by
  have hterm (z t : ℝ) : stationaryContribution P A z t =
      Complex.exp (Complex.I * ((z * P t : ℝ) : ℂ)) *
        (stationaryHalfCoefficient P A t + stationaryHalfCoefficient P A t) := by
    unfold stationaryContribution
    ring
  simpa only [hterm] using
    assemble_stationary_phase_of_coefficients hP hA haway
      (stationaryHalfCoefficient P A) (stationaryHalfCoefficient P A) s hab hcrit hint
      (fun t ht ↦ hnear t ((hcrit t).mp ht).2 (hnondeg t ht))

end Assembly

end Josephson

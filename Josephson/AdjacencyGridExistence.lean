module

public import Josephson.BesselExactAsymptotics
public import Josephson.BiasRegularity
import Mathlib.Tactic

/-! Each sufficiently late predicted zero of the leading harmonic has an adjacency nearby. -/

@[expose] public section

open Real Set

namespace Josephson

/-- Every sufficiently large index of the asymptotic phase grid has a
corresponding adjacency, with an error bounded by a constant times the
inverse square root of its forcing amplitude. -/
theorem adjacency_exists_near_phase_grid {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ M : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, M ≤ m →
      ∃ b : ℝ, 1 ≤ b ∧ phaseBias b μ k 0 = phaseBias b μ k π ∧
        |b / μ + (k : ℝ) * (π / 2) - 3 * π / 4 - (m : ℝ) * π| ≤
          min (π / 2) (C / √b) := by
  obtain ⟨B₁, K, hB₁, hK, hbound⟩ := boundary_bias_trigonometric_asymptotic hμ k
  obtain ⟨B₂, C, hB₂, hC, hnear⟩ := adjacency_near_phase_grid hμ k
  let A := √(2 / (π * μ))
  have hA : 0 < A := by unfold A; positivity
  let D₁ := K / A + 1
  let D₂ := C / (π / 2) + 1
  let B := max (max B₁ B₂) (max 1 (max (D₁ ^ 2) (D₂ ^ 2)))
  obtain ⟨M, hM⟩ := exists_int_gt ((B / μ - π / 4 + (k : ℝ) * (π / 2)) / π)
  refine ⟨M, C, hC, fun m hm ↦ ?_⟩
  let l := μ * (π / 4 + (m : ℝ) * π - (k : ℝ) * (π / 2))
  let r := l + μ * π
  have hl : B ≤ l := by
    have hm' : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h := (div_le_iff₀ pi_pos).mp (hM.le.trans hm')
    have ht : B / μ ≤ π / 4 + (m : ℝ) * π - (k : ℝ) * (π / 2) := by linarith only [h]
    simpa only [l, mul_comm μ] using (div_le_iff₀ hμ).mp ht
  have hlr : l < r := by unfold r; linarith only [mul_pos hμ pi_pos]
  have hB₁' : B₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂' : B₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB₃' : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hDB : max (D₁ ^ 2) (D₂ ^ 2) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hD₁ : D₁ ^ 2 ≤ B := (le_max_left _ _).trans hDB
  have hD₂ : D₂ ^ 2 ≤ B := (le_max_right _ _).trans hDB
  let θ := fun b : ℝ ↦ b / μ + (k : ℝ) * (π / 2) - 3 * π / 4
  have hθl : θ l = (m : ℝ) * π - π / 2 := by
    unfold θ l
    rw [mul_comm μ, mul_div_cancel_right₀ _ hμ.ne']
    ring
  have hθr : θ r = (m : ℝ) * π + π / 2 := by
    unfold θ at hθl ⊢
    unfold r
    rw [add_div, mul_comm μ π, mul_div_cancel_right₀ _ hμ.ne']
    linarith only [hθl]
  let σ : ℝ := (-1) ^ m
  have hσ : |σ| = 1 := by simp only [σ, abs_zpow, abs_neg, abs_one, one_zpow]
  have hσ₂ : σ * σ = 1 := by
    have h := congrArg (· ^ (2 : ℕ)) hσ
    rwa [sq_abs, one_pow, pow_two] at h
  let F := fun b : ℝ ↦ σ * (phaseBias b μ k π / μ - phaseBias b μ k 0 / μ)
  have hF : Continuous F :=
    continuous_const.mul (((continuous_phaseBias hμ k π).div_const μ).sub
      ((continuous_phaseBias hμ k 0).div_const μ))
  let Q := fun b : ℝ ↦ A / √b * (-sin (θ b))
  have hep (b : ℝ) (hb : B ≤ b) :
      |F b - σ * (2 * Q b)| ≤ 2 * (K / b) := by
    have hb₀ : 0 < b := hB₁.trans_le (hB₁'.trans hb)
    have hq : √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4) =
        Q b := by
      unfold Q
      rw [show 2 / (π * b * μ) = (2 / (π * μ)) / b by ring,
        sqrt_div (x := 2 / (π * μ)) (by positivity),
        show -(b / μ) - (k : ℝ) * (π / 2) + π / 4 = -(θ b + π / 2) by unfold θ; ring,
        cos_neg, cos_add_pi_div_two]
    obtain ⟨h₀, hπ⟩ := hbound b (hB₁'.trans hb)
    rw [hq] at h₀ hπ
    let e₀ := phaseBias b μ k 0 / μ - (k : ℝ) + Q b
    let eπ := phaseBias b μ k π / μ - (k : ℝ) - Q b
    have hd : F b - σ * (2 * Q b) = σ * (eπ - e₀) := by unfold F eπ e₀; ring
    rw [hd, abs_mul, hσ, one_mul, sub_eq_add_neg]
    have htri := abs_add_le eπ (-e₀)
    rw [abs_neg] at htri
    exact htri.trans (by linarith only [show |e₀| ≤ K / b from h₀,
      show |eπ| ≤ K / b from hπ])
  have hKsmall (b : ℝ) (hb : B ≤ b) : K / b < A / √b := by
    have hb₀ : 0 < b := hB₁.trans_le (hB₁'.trans hb)
    have hs : 0 < √b := sqrt_pos.2 hb₀
    have hD : 0 ≤ D₁ := by unfold D₁; positivity
    have hh := sqrt_le_sqrt (hD₁.trans hb)
    rw [sqrt_sq hD] at hh
    have hlt : K / A < √b := by unfold D₁ at hh; linarith only [hh]
    have hk := (div_lt_iff₀ hA).mp hlt
    apply (div_lt_div_iff₀ hb₀ hs).mpr
    have hx := mul_lt_mul_of_pos_right hk hs
    calc
      _ < √b * A * √b := hx
      _ = _ := by rw [show √b * A * √b = A * (√b) ^ 2 by ring, sq_sqrt hb₀.le]
  have hleft : 0 < F l := by
    have hh : σ * (2 * Q l) = 2 * (A / √l) := by
      unfold Q
      rw [hθl, sin_sub_pi_div_two, cos_int_mul_pi]
      change σ * (2 * (A / √l * -(-σ))) = _
      rw [neg_neg]
      calc
        _ = σ * σ * (2 * (A / √l)) := by ring
        _ = _ := by rw [hσ₂, one_mul]
    have he := (abs_le.mp (hep l hl)).1
    rw [hh] at he
    linarith only [he, hKsmall l hl]
  have hright : F r < 0 := by
    have hh : σ * (2 * Q r) = -(2 * (A / √r)) := by
      unfold Q
      rw [hθr, sin_add_pi_div_two, cos_int_mul_pi]
      change σ * (2 * (A / √r * -σ)) = _
      calc
        _ = -(σ * σ) * (2 * (A / √r)) := by ring
        _ = _ := by rw [hσ₂, neg_one_mul]
    have hbr := hl.trans hlr.le
    have he := (abs_le.mp (hep r hbr)).2
    rw [hh] at he
    linarith only [he, hKsmall r hbr]
  obtain ⟨b, hbi, hbF⟩ := intermediate_value_Icc' hlr.le hF.continuousOn
    (show (0 : ℝ) ∈ Icc (F r) (F l) from ⟨hright.le, hleft.le⟩)
  have hB_b := hl.trans hbi.1
  have hb₀ : 0 < b := hB₁.trans_le (hB₁'.trans hB_b)
  have hs : 0 < √b := sqrt_pos.2 hb₀
  have hab : phaseBias b μ k 0 = phaseBias b μ k π := by
    have hex : σ * (phaseBias b μ k π / μ - phaseBias b μ k 0 / μ) = 0 := hbF
    have hσ₀ : σ ≠ 0 := zpow_ne_zero _ (by norm_num)
    have h := sub_eq_zero.mp ((mul_eq_zero.mp hex).resolve_left hσ₀)
    field_simp [hμ.ne'] at h
    exact h.symm
  obtain ⟨m', hm'⟩ := hnear b (hB₂'.trans hB_b) hab
  have htol : C / √b < π / 2 := by
    have hD : 0 ≤ D₂ := by unfold D₂; positivity
    have hh := sqrt_le_sqrt (hD₂.trans hB_b)
    rw [sqrt_sq hD] at hh
    have hlt : C / (π / 2) < √b := by unfold D₂ at hh; linarith only [hh]
    exact (div_lt_iff₀ hs).mpr ((div_lt_iff₀ pi_div_two_pos).mp hlt |>.trans_eq (mul_comm _ _))
  have hbr : |θ b - (m : ℝ) * π| ≤ π / 2 := by
    have hlθ : θ l ≤ θ b := by
      unfold θ
      linarith only [div_le_div_of_nonneg_right hbi.1 hμ.le]
    have hrθ : θ b ≤ θ r := by
      unfold θ
      linarith only [div_le_div_of_nonneg_right hbi.2 hμ.le]
    rw [hθl] at hlθ
    rw [hθr] at hrθ
    exact abs_le.mpr ⟨by linarith only [hlθ], by linarith only [hrθ]⟩
  have heq : m' = m := by
    by_contra hne
    have hj : (1 : ℝ) ≤ |(m' : ℝ) - (m : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hne))
    have hsep : π ≤ |(m' : ℝ) * π - (m : ℝ) * π| := by
      rw [← sub_mul, abs_mul, abs_of_pos pi_pos]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj pi_pos.le
    have htri := abs_add_le (- (θ b - (m' : ℝ) * π)) (θ b - (m : ℝ) * π)
    rw [show -(θ b - (m' : ℝ) * π) + (θ b - (m : ℝ) * π) =
      (m' : ℝ) * π - (m : ℝ) * π by ring, abs_neg] at htri
    exact (not_lt_of_ge hsep) (htri.trans_lt (by
      linarith only [show |θ b - (m' : ℝ) * π| ≤ C / √b from hm', hbr, htol]))
  exact ⟨b, hB₃'.trans hB_b, hab, le_min hbr (by simpa only [heq] using hm')⟩

end Josephson

module

public import Josephson.Tongues
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

/-!
# Noninteger rotation levels

The product of the sine weights along an orbit gives the relative sine law
for each iterate of the Poincaré lift. When a rational rotation is not an
integer, the cyclic weights at two consecutive points on a periodic orbit
must agree. The two sine identities then force the entire iterate to be a
translation.

At irrational rotation, comparison with rigid translation through a
monotone semiconjugacy gives strict increase under a uniform upward
perturbation of the lift.
-/

@[expose] public section

open Function Real Set
open scoped Topology

namespace Josephson

private theorem continuous_unitLift {a b μ : ℝ} (hμ : 0 < μ) :
    Continuous (unitLift a b μ) := by
  simp only [show (⇑(unitLift a b μ)) = fun t ↦ poincare a b μ (period * t) / period
    from rfl]
  exact ((continuous_poincare_phase hμ a b).comp
    (continuous_const.mul continuous_id)).div_const _

private theorem unitLift_iterate (a b μ x : ℝ) (n : ℕ) :
    ((unitLift a b μ) ^ n) (x / period) = (poincare a b μ)^[n] x / period := by
  rw [CircleDeg1Lift.coe_pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, unitLift_apply,
      mul_div_cancel₀ _ period_pos.ne']

private def orbitWeight (f S : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => orbitWeight f S n (f x) * S x

private theorem orbitWeight_last (f S : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    orbitWeight f S (n + 1) x = S (f^[n] x) * orbitWeight f S n x := by
  induction n generalizing x with
  | zero => simp [orbitWeight]
  | succ n ih =>
    rw [orbitWeight, ih, iterate_succ_apply, orbitWeight]
    ring

private theorem sine_law_iterate {f S : ℝ → ℝ}
    (hs : ∀ x y, sin (π * (f x - f y)) = S x * S y * sin (π * (x - y)))
    (n : ℕ) (x y : ℝ) :
    sin (π * (f^[n] x - f^[n] y)) =
      orbitWeight f S n x * orbitWeight f S n y * sin (π * (x - y)) := by
  induction n generalizing x y with
  | zero => simp [orbitWeight]
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ih, hs, orbitWeight, orbitWeight]
    ring

private theorem sine_law_unitLift (a b μ x y : ℝ) :
    sin (π * (unitLift a b μ x - unitLift a b μ y)) =
      sineWeight a b μ (period * x) * sineWeight a b μ (period * y) *
        sin (π * (x - y)) := by
  have h (u v : ℝ) : (period * u - period * v) / 2 = π * (u - v) := by
    unfold period
    ring
  have hP (z : ℝ) : poincare a b μ (period * z) = period * unitLift a b μ z := by
    rw [unitLift_apply, mul_div_cancel₀ _ period_pos.ne']
  simpa only [hP x, hP y, h] using sin_difference a b μ (period * x) (period * y)

private theorem sine_minor (u v x y : ℝ) :
    sin (π * (u - x)) * sin (π * (v - y)) -
      sin (π * (u - y)) * sin (π * (v - x)) =
      sin (π * (u - v)) * sin (π * (x - y)) := by
  let A := π * (u - x)
  let B := π * (v - x)
  let C := π * (x - y)
  rw [show π * (v - y) = B + C by dsimp [B, C]; ring,
    show π * (u - y) = A + C by dsimp [A, C]; ring,
    show π * (u - v) = A - B by dsimp [A, B]; ring]
  change sin A * sin (B + C) - sin (A + C) * sin B = sin (A - B) * sin C
  rw [sin_add, sin_add, sin_sub]
  ring

private theorem unitLift_pow_eq_add_of_noninteger_rational {a b μ : ℝ} (hμ : 0 < μ)
    {m : ℤ} {n : ℕ} (hn : 0 < n)
    (hρ : rotationNumber a b μ = (m : ℝ) / (n : ℝ))
    (hnonint : ∀ k : ℤ, rotationNumber a b μ ≠ (k : ℝ)) :
    ∀ x, ((unitLift a b μ) ^ n) x = x + (m : ℝ) := by
  let f := unitLift a b μ
  let S : ℝ → ℝ := fun t ↦ sineWeight a b μ (period * t)
  let W := orbitWeight (⇑f) S
  have hS (t : ℝ) : 0 < S t := by
    unfold S sineWeight
    exact exp_pos _
  have hper : Periodic S 1 := by
    intro t
    unfold S
    rw [mul_add, mul_one, sineWeight_shift]
  have hshift (t : ℝ) (k : ℤ) : S (t + (k : ℝ)) = S t := by
    simpa [zsmul_eq_mul] using (hper.zsmul k) t
  have hρf : f.translationNumber = (m : ℝ) / (n : ℝ) :=
    (rotationNumber_eq_translationNumber a b μ).symm.trans hρ
  have hτ : (f ^ n).translationNumber = (m : ℝ) := by
    rw [CircleDeg1Lift.translationNumber_pow, hρf, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  obtain ⟨x, hx⟩ := ((f.translationNumber_eq_rat_iff (continuous_unitLift hμ) hn).mp hρf)
  let y := f x
  have hy : (f ^ n) y = y + (m : ℝ) := by
    unfold y
    calc
      (f ^ n) (f x) = (f ^ n * f) x := rfl
      _ = (f * f ^ n) x := by rw [← pow_succ, pow_succ']
      _ = f x + (m : ℝ) := by rw [f.mul_apply, hx, f.map_add_int]
  have hsin : sin (π * (x - y)) ≠ 0 := by
    intro hs
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hs
    have hfix : f x = x + ((-j : ℤ) : ℝ) := by
      have h' : (j : ℝ) * π = (x - y) * π := hj.trans (mul_comm _ _)
      have hj' := mul_right_cancel₀ pi_ne_zero h'
      simp only [Int.cast_neg]
      change y = x + -(j : ℝ)
      linarith only [hj']
    exact hnonint (-j) ((rotationNumber_eq_translationNumber a b μ).trans
      (f.translationNumber_of_eq_add_int hfix))
  have hs (u v : ℝ) :
      sin (π * ((f ^ n) u - (f ^ n) v)) = W n u * W n v * sin (π * (u - v)) := by
    rw [CircleDeg1Lift.coe_pow]
    exact sine_law_iterate (sine_law_unitLift a b μ) n u v
  have hcycle : W n x = W n y := by
    have h := orbitWeight_last (⇑f) S n x
    change W n y * S x = S (f^[n] x) * W n x at h
    rw [← CircleDeg1Lift.coe_pow, hx, hshift, mul_comm (S x)] at h
    exact (mul_right_cancel₀ (hS x).ne' h).symm
  intro z
  change (f ^ n) z = _
  let u := (f ^ n) z - (m : ℝ)
  have hA : sin (π * (u - x)) = W n z * W n x * sin (π * (z - x)) := by
    have h := hs z x
    rw [hx, show (f ^ n) z - (x + (m : ℝ)) = u - x by dsimp [u]; ring] at h
    exact h
  have hB : sin (π * (u - y)) = W n z * W n x * sin (π * (z - y)) := by
    have h := hs z y
    rw [hy, ← hcycle, show (f ^ n) z - (y + (m : ℝ)) = u - y by dsimp [u]; ring] at h
    exact h
  have hdet := sine_minor u z x y
  rw [hA, hB] at hdet
  have hzero : sin (π * (u - z)) = 0 := by
    have hp : sin (π * (u - z)) * sin (π * (x - y)) = 0 :=
      hdet.symm.trans (by ring)
    exact (mul_eq_zero.mp hp).resolve_right hsin
  have hu₁ := (f ^ n).lt_map_of_int_lt_translationNumber (n := m - 1)
    (by rw [hτ]; push_cast; linarith) z
  have hu₂ := (f ^ n).map_lt_add_translationNumber_add_one z
  rw [hτ] at hu₂
  push_cast at hu₁
  have hl : -π < π * (u - z) := by
    have h : -1 < u - z := by dsimp [u]; linarith
    nlinarith [mul_lt_mul_of_pos_left h pi_pos]
  have hu : π * (u - z) < π := by
    have h : u - z < 1 := by dsimp [u]; linarith
    nlinarith [mul_lt_mul_of_pos_left h pi_pos]
  have hz := (Real.sin_eq_zero_iff_of_lt_of_lt hl hu).mp hzero
  have he := (mul_eq_zero.mp hz).resolve_left pi_ne_zero
  dsimp [u] at he
  linarith

/-- Every lift with nonintegral rational rotation is periodic modulo its full turns. -/
theorem poincare_iterate_eq_add_of_noninteger_rational {a b μ : ℝ} (hμ : 0 < μ)
    {m : ℤ} {n : ℕ} (hn : 0 < n)
    (hρ : rotationNumber a b μ = (m : ℝ) / (n : ℝ))
    (hnonint : ∀ k : ℤ, rotationNumber a b μ ≠ (k : ℝ)) :
    ∀ x, (poincare a b μ)^[n] x = x + period * (m : ℝ) := by
  intro x
  have hx := unitLift_pow_eq_add_of_noninteger_rational hμ hn hρ hnonint (x / period)
  rw [unitLift_iterate] at hx
  apply (div_eq_iff period_pos.ne').mp at hx
  simpa only [add_mul, div_mul_cancel₀ _ period_pos.ne', mul_comm (m : ℝ)] using hx


private theorem dirichlet_from_below {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, -ε < (n : ℝ) * α - m ∧ (n : ℝ) * α - m < 0 := by
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN₀ : 0 < N := by exact_mod_cast (one_div_pos.mpr hη).trans hN
  obtain ⟨n, hn, _, hd⟩ := Real.exists_nat_abs_mul_sub_round_le α hN₀
  let m := round ((n : ℝ) * α)
  let d := (n : ℝ) * α - m
  change |d| ≤ 1 / ((N : ℝ) + 1) at hd
  have hdη : |d| < η := by
    refine hd.trans_lt ((div_lt_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mpr ?_)
    nlinarith [(div_lt_iff₀ hη).mp hN]
  have hdz : d ≠ 0 := by
    intro hz
    apply hα.ne_rational m n
    push_cast
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr
    dsimp [d] at hz
    linarith only [hz]
  rcases lt_or_gt_of_ne hdz with h | h
  · have hh : -ε < d := by
      rw [abs_of_neg h] at hdη
      linarith only [hdη, min_le_left ε 1]
    exact ⟨n, hn, m, hh, h⟩
  · have hδ : d < ε := (le_abs_self _).trans_lt (hdη.trans_le (min_le_left _ _))
    have hd₁ : d < 1 := (le_abs_self _).trans_lt (hdη.trans_le (min_le_right _ _))
    let K : ℕ := ⌈1 / d⌉₊
    have hKl : 1 / d ≤ (K : ℝ) := Nat.le_ceil _
    have hKu : (K : ℝ) < 1 / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have hK₁ : 1 < K := by
      have hl : (1 : ℝ) < 1 / d := (lt_div_iff₀ h).mpr (by linarith)
      exact_mod_cast hl.trans_le hKl
    let k := K - 1
    have hk₀ : 0 < k := by dsimp [k]; omega
    have hk : (k : ℝ) = (K : ℝ) - 1 := by
      simp only [k, Nat.cast_sub hK₁.le, Nat.cast_one]
    have hInv : (1 / d) * d = 1 := by field_simp
    have hkl : 1 - d ≤ (k : ℝ) * d := by
      rw [hk]
      nlinarith only [mul_le_mul_of_nonneg_right hKl h.le, hInv]
    have hku : (k : ℝ) * d < 1 := by
      rw [hk]
      nlinarith only [mul_lt_mul_of_pos_right hKu h, hInv]
    have hEq : ((k * n : ℕ) : ℝ) * α - (((k : ℤ) * m + 1 : ℤ) : ℝ) =
        (k : ℝ) * d - 1 := by
      push_cast
      dsimp [d]
      ring
    refine ⟨k * n, Nat.mul_pos hk₀ hn, (k : ℤ) * m + 1, ?_, ?_⟩
    · rw [hEq]
      linarith only [hkl, hδ]
    · rw [hEq]
      linarith only [hku]

private theorem unitLift_bijective {a b μ : ℝ} (hμ : 0 < μ) :
    Bijective (unitLift a b μ) := by
  let f := unitLift a b μ
  have hmono : StrictMono f := by
    intro x y h
    rw [unitLift_apply, unitLift_apply]
    exact (div_lt_div_iff_of_pos_right period_pos).mpr
      (poincare_strictMono a b μ (mul_lt_mul_of_pos_left h period_pos))
  refine ⟨hmono.injective, fun y ↦ ?_⟩
  let k : ℤ := ⌊y - f 0⌋
  have hk₁ : f (k : ℝ) ≤ y := by
    rw [f.map_int_of_map_zero]
    linarith only [Int.floor_le (y - f 0)]
  have hk₂ : y ≤ f ((k : ℝ) + 1) := by
    rw [f.map_add_one, f.map_int_of_map_zero]
    linarith only [Int.lt_floor_add_one (y - f 0)]
  exact intermediate_value_univ₂ (continuous_unitLift hμ) continuous_const hk₁ hk₂

private theorem uniform_lift_gap {f g : CircleDeg1Lift}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x < g x) :
    ∃ δ, 0 < δ ∧ ∀ x, f x + δ ≤ g x := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (hg.sub hf).continuousOn
  let δ := g u - f u
  refine ⟨δ, sub_pos.mpr (hfg u), fun x ↦ ?_⟩
  have hmin : δ ≤ g (Int.fract x) - f (Int.fract x) :=
    hu ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  linarith only [hmin, g.map_fract_sub_fract_eq x, f.map_fract_sub_fract_eq x]

private theorem lt_translationNumber_of_irrational_lift {f g : CircleDeg1Lift}
    (hf : Continuous f) (hbf : Bijective f) (hg : Continuous g) (hfg : ∀ x, f x < g x)
    (hα : Irrational f.translationNumber) :
    f.translationNumber < g.translationNumber := by
  let α := f.translationNumber
  let R := CircleDeg1Lift.translate (Multiplicative.ofAdd α)
  have hR_bij : Bijective R := by
    change Bijective (fun y : ℝ ↦ α + y)
    exact ⟨fun _ _ ↦ add_left_cancel, fun y ↦ ⟨y - α, by ring⟩⟩
  have hτ : f.translationNumber = (R : CircleDeg1Lift).translationNumber :=
    (CircleDeg1Lift.translationNumber_translate α).symm
  obtain ⟨H, hH⟩ := CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq
    hbf hR_bij hτ
  have hHf (x : ℝ) : H (f x) = H x + α := by
    have h := hH x
    change H (f x) = α + H x at h
    simpa only [add_comm α] using h
  have hHn (n : ℕ) (x : ℝ) : H (f^[n] x) = H x + (n : ℝ) * α := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hHf, ih, Nat.cast_succ]; ring
  obtain ⟨δ, hδ, hgap⟩ := uniform_lift_gap hf hg hfg
  obtain ⟨x, hx⟩ : ∃ x, H (x - δ) < H x := by
    by_contra! h
    have hperiod : Periodic (⇑H) δ := by
      intro x
      have hh := h (x + δ)
      rw [add_sub_cancel_right] at hh
      exact hh.antisymm (H.monotone (le_add_of_nonneg_right hδ.le))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn' : (1 : ℝ) ≤ (n : ℝ) * δ := ((div_lt_iff₀ hδ).mp hn).le
    have hmono := H.monotone hn'
    rw [hperiod.nat_mul_eq n] at hmono
    have hOne : H 1 = H 0 + 1 := by simpa only [zero_add] using H.map_add_one 0
    linarith only [hmono, hOne]
  obtain ⟨n, hn, m, hm₁, hm₂⟩ := dirichlet_from_below hα (sub_pos.mpr hx)
  have hx₁ : H (x - δ) < H (f^[n] x - (m : ℝ)) := by
    rw [show f^[n] x - (m : ℝ) = f^[n] x + ((-m : ℤ) : ℝ) by
      simp only [Int.cast_neg, sub_eq_add_neg],
      H.map_add_int, Int.cast_neg, hHn]
    linarith only [hm₁]
  have hx₂ := lt_of_not_ge (fun h ↦ (not_le_of_gt hx₁) (H.monotone h))
  have hle : f ≤ g := fun z ↦ (hfg z).le
  have hiter : f^[n] x + δ ≤ g^[n] x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (hgap _).trans (g.monotone (CircleDeg1Lift.iterate_mono hle k x))
  have hret : x + (m : ℝ) ≤ (g ^ n) x := by
    rw [CircleDeg1Lift.coe_pow]
    linarith only [hx₂, hiter]
  have hrot := (g ^ n).le_translationNumber_of_add_int_le hret
  rw [CircleDeg1Lift.translationNumber_pow] at hrot
  change α < g.translationNumber
  have h := (sub_neg.mp hm₂).trans_le hrot
  exact (mul_lt_mul_iff_of_pos_left (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp h

/-- Raising the bias strictly increases a rotation number that is not an integer. -/
theorem rotationNumber_strict_at_noninteger {a a' b μ : ℝ} (hμ : 0 < μ) (ha : a < a')
    (hnonint : ∀ k : ℤ, rotationNumber a b μ ≠ (k : ℝ)) :
    rotationNumber a b μ < rotationNumber a' b μ := by
  let f := unitLift a b μ
  let g := unitLift a' b μ
  have hfg (x : ℝ) : f x < g x := by
    rw [unitLift_apply, unitLift_apply]
    exact (div_lt_div_iff_of_pos_right period_pos).mpr
      (poincare_bias_strictMono hμ b (period * x) ha)
  by_cases hi : Irrational (rotationNumber a b μ)
  · rw [rotationNumber_eq_translationNumber, rotationNumber_eq_translationNumber]
    rw [rotationNumber_eq_translationNumber] at hi
    exact lt_translationNumber_of_irrational_lift (continuous_unitLift hμ)
      (unitLift_bijective hμ) (continuous_unitLift hμ) hfg hi
  · obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hi
    have hρ : rotationNumber a b μ = (r.num : ℝ) / (r.den : ℝ) := by
      rw [hr, Rat.cast_def]
    have hle : rotationNumber a b μ ≤ rotationNumber a' b μ := by
      rw [rotationNumber_eq_translationNumber, rotationNumber_eq_translationNumber]
      exact CircleDeg1Lift.translationNumber_mono (fun x ↦ (hfg x).le)
    apply lt_of_le_of_ne hle
    intro heq
    have ha₀ := unitLift_pow_eq_add_of_noninteger_rational hμ r.pos hρ hnonint 0
    have ha₁ := unitLift_pow_eq_add_of_noninteger_rational hμ r.pos (heq.symm.trans hρ)
      (fun k ↦ heq ▸ hnonint k) 0
    change (f ^ r.den) 0 = 0 + (r.num : ℝ) at ha₀
    change (g ^ r.den) 0 = 0 + (r.num : ℝ) at ha₁
    have hi : (f ^ r.den) 0 < (g ^ r.den) 0 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
      rw [hn, pow_succ', pow_succ', f.mul_apply, g.mul_apply]
      exact (hfg _).trans_le (g.monotone (by
        rw [CircleDeg1Lift.coe_pow, CircleDeg1Lift.coe_pow]
        exact CircleDeg1Lift.iterate_mono (fun x ↦ (hfg x).le) n 0))
    rw [ha₀, ha₁] at hi
    exact lt_irrefl _ hi

/-- Each horizontal level at a noninteger rotation has at most one bias. -/
theorem noninteger_rotation_section_subsingleton {b μ ρ : ℝ} (hμ : 0 < μ)
    (hnonint : ∀ k : ℤ, ρ ≠ (k : ℝ)) :
    ({a : ℝ | rotationNumber a b μ = ρ} : Set ℝ).Subsingleton := by
  intro a ha a' ha'
  change rotationNumber a b μ = ρ at ha
  change rotationNumber a' b μ = ρ at ha'
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have hl := rotationNumber_strict_at_noninteger hμ h (fun k ↦ ha ▸ hnonint k)
    rw [ha, ha'] at hl
    exact lt_irrefl _ hl
  · have hl := rotationNumber_strict_at_noninteger hμ h (fun k ↦ ha' ▸ hnonint k)
    rw [ha, ha'] at hl
    exact lt_irrefl _ hl

/-- A noninteger rotation number has no phase locking in the three-parameter domain. -/
theorem noninteger_rotation_level_interior_empty {ρ : ℝ}
    (hnonint : ∀ k : ℤ, ρ ≠ (k : ℝ)) :
    interior {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ rotationNumber p.1 p.2.1 p.2.2 = ρ} = ∅ := by
  let E : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.2 ∧ rotationNumber p.1 p.2.1 p.2.2 = ρ}
  change interior E = ∅
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, b, μ⟩ h
  have hp := interior_subset h
  change 0 < μ ∧ rotationNumber a b μ = ρ at hp
  let f : ℝ → ℝ × ℝ × ℝ := fun t ↦ (t, b, μ)
  have hc : Continuous f := continuous_id.prodMk continuous_const
  have hopen : IsOpen (f ⁻¹' interior E) := isOpen_interior.preimage hc
  have ha : a ∈ f ⁻¹' interior E := h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ha)
  have hh : a + ε / 2 ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith only [hε]
  have hy : f (a + ε / 2) ∈ E := interior_subset (hball hh)
  have heq := noninteger_rotation_section_subsingleton hp.1 hnonint hp.2 hy.2
  change a = a + ε / 2 at heq
  linarith only [heq, hε]

end Josephson

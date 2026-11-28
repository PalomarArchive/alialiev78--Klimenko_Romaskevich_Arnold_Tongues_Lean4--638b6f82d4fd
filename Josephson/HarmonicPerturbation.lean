module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! Quantitative oscillation for a harmonic oscillator with an inverse square potential. -/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace Josephson

private theorem mono_on_pos_deriv {D : Set ℝ} {f df : ℝ → ℝ} (hc : Convex ℝ D)
    (h : ∀ t ∈ D, HasDerivAt f (df t) t) (hp : ∀ t ∈ D, 0 ≤ df t) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hc
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hp t (interior_subset ht))

private theorem anti_on_neg_deriv {D : Set ℝ} {f df : ℝ → ℝ} (hc : Convex ℝ D)
    (h : ∀ t ∈ D, HasDerivAt f (df t) t) (hp : ∀ t ∈ D, df t ≤ 0) :
    AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hc
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hp t (interior_subset ht))

private theorem deriv_div_time (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ d / x) (-d / t ^ 2) t := by
  convert (hasDerivAt_const t d).div (hasDerivAt_id t) ht.ne' using 1
  · rfl
  · simp only [id_eq, zero_mul, zero_sub, mul_one]

/-- An inverse-square relative derivative bound controls the energy in both directions. -/
private theorem energy_bounds {E DE : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hE : ∀ t > 0, HasDerivAt E (DE t) t) (hn : ∀ t > 0, 0 ≤ E t)
    (hb : ∀ t > 0, |DE t| ≤ |c| / t ^ 2 * E t) {t : ℝ} (hst : s ≤ t) :
    E s * exp (-|c| / s) ≤ E t ∧ E t ≤ E s * exp (|c| / s) := by
  let G (d : ℝ) (x : ℝ) := exp (d / x) * E x
  have hg (d x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (G d) (exp (d / x) * (DE x - d / x ^ 2 * E x)) x := by
    convert ((deriv_div_time d hx).exp.mul (hE x hx)) using 1
    ring
  have hu : AntitoneOn (G |c|) (Ioi (0 : ℝ)) := by
    apply anti_on_neg_deriv (convex_Ioi 0) (hg |c|)
    intro x hx
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr ((le_abs_self _).trans (hb x hx)))
  have hl : MonotoneOn (G (-|c|)) (Ioi (0 : ℝ)) := by
    apply mono_on_pos_deriv (convex_Ioi 0) (hg (-|c|))
    intro x hx
    apply mul_nonneg (exp_pos _).le
    have h := (abs_le.mp (hb x hx)).1
    rw [neg_div]
    linarith only [h, show -(|c| / x ^ 2) * E x = -(|c| / x ^ 2 * E x) by ring]
  have ht : 0 < t := hs.trans_le hst
  have hu' : E t * exp (|c| / t) ≤ E s * exp (|c| / s) := by
    simpa only [G, mul_comm (exp _)] using hu hs ht hst
  have hl' : E s * exp (-|c| / s) ≤ E t * exp (-|c| / t) := by
    simpa only [G, mul_comm (exp _)] using hl hs ht hst
  constructor
  · exact hl'.trans (mul_le_of_le_one_right (hn t ht)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) ht.le)))
  · exact (le_mul_of_one_le_right (hn t ht) (one_le_exp (by positivity))).trans hu'

/-- Integrate the derivative bound by comparison with the antiderivative of the inverse square. -/
private theorem inverse_square_variation {F DF : ℝ → ℝ} {s K u t : ℝ}
    (hs : 0 < s) (hsu : s ≤ u) (hut : u ≤ t)
    (hF : ∀ x ≥ s, HasDerivAt F (DF x) x) (hB : ∀ x ≥ s, |DF x| ≤ K / x ^ 2) :
    |F t - F u| ≤ K / u - K / t := by
  have hu : AntitoneOn (fun x ↦ F x + K / x) (Ici s) := by
    apply anti_on_neg_deriv (convex_Ici s) fun x hx ↦
      (hF x hx).add (deriv_div_time K (hs.trans_le hx))
    intro x hx
    rw [neg_div, ← sub_eq_add_neg]
    exact sub_nonpos.mpr (abs_le.mp (hB x hx)).2
  have hl : MonotoneOn (fun x ↦ F x - K / x) (Ici s) := by
    apply mono_on_pos_deriv (convex_Ici s) fun x hx ↦
      (hF x hx).sub (deriv_div_time K (hs.trans_le hx))
    intro x hx
    rw [neg_div, sub_neg_eq_add]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (hB x hx)).1
  have hu' := hu hsu (hsu.trans hut) hut
  have hl' := hl hsu (hsu.trans hut) hut
  exact abs_le.mpr ⟨by linarith only [hl'], by linarith only [hu']⟩

private theorem sample_angle (R θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ t > R, cos t = cos θ ∧ sin t = sin θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (2 * π))
  have hn' : R < (n : ℝ) * (2 * π) := (div_lt_iff₀ (by positivity)).mp hn
  exact ⟨θ + n * (2 * π), by linarith,
    cos_add_nat_mul_two_pi θ n, sin_add_nat_mul_two_pi θ n⟩

private theorem signed_peaks_of_quadrature {y F : ℝ → ℝ} {u ε : ℝ}
    (hF : ∀ t ≥ u, |F t - F u| ≤ ε) (hlarge : 2 * ε < |F u|)
    (hphases : ∀ R : ℝ, ∃ tp tn, R < tp ∧ R < tn ∧ y tp = F tp ∧ y tn = - F tn) :
    ∀ R : ℝ, (∃ t > R, ε < y t) ∧ (∃ t > R, y t < - ε) := by
  intro R
  obtain ⟨tp, tn, hp, hn, htp, htn⟩ := hphases (max R u)
  have hp' : R < tp := (le_max_left R u).trans_lt hp
  have hn' : R < tn := (le_max_left R u).trans_lt hn
  have hAp := abs_le.mp (hF tp ((le_max_right R u).trans hp.le))
  have hAn := abs_le.mp (hF tn ((le_max_right R u).trans hn.le))
  rcases le_or_gt 0 (F u) with hs | hs
  · rw [abs_of_nonneg hs] at hlarge
    exact ⟨⟨tp, hp', by linarith only [hlarge, hAp.1, htp]⟩,
      ⟨tn, hn', by linarith only [hlarge, hAn.1, htn]⟩⟩
  · rw [abs_of_neg hs] at hlarge
    exact ⟨⟨tn, hn', by linarith only [hlarge, hAn.2, htn]⟩,
      ⟨tp, hp', by linarith only [hlarge, hAp.2, htp]⟩⟩

private theorem quadrature_reconstruction (y v : ℝ → ℝ) (t : ℝ) :
    y t = (y t * cos t - v t * sin t) * cos t + (y t * sin t + v t * cos t) * sin t := by
  calc
    _ = y t * ((sin t) ^ 2 + (cos t) ^ 2) := by rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by ring

private theorem harmonic_quadrature_variation {y v : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hy : ∀ t > 0, HasDerivAt y (v t) t)
    (hv : ∀ t > 0, HasDerivAt v (-(1 + c / t ^ 2) * y t) t)
    (h₀ : 0 < y s ^ 2 + v s ^ 2) :
    let A (t : ℝ) := y t * cos t - v t * sin t
    let B (t : ℝ) := y t * sin t + v t * cos t
    ∃ K L : ℝ, 0 ≤ K ∧ 0 < L ∧ (∀ t ≥ s, L ≤ A t ^ 2 + B t ^ 2) ∧
      (∀ u ≥ s, ∀ t ≥ u, |A t - A u| ≤ K / u - K / t) ∧
      (∀ u ≥ s, ∀ t ≥ u, |B t - B u| ≤ K / u - K / t) := by
  let E (t : ℝ) := y t ^ 2 + v t ^ 2
  let DE (t : ℝ) := -2 * (c / t ^ 2) * y t * v t
  have hE (t : ℝ) (ht : 0 < t) : HasDerivAt E (DE t) t := by
    convert ((hy t ht).pow 2).add ((hv t ht).pow 2) using 1
    unfold DE
    ring
  have hEn (t : ℝ) : 0 ≤ E t := by unfold E; positivity
  have hDE (t : ℝ) (ht : 0 < t) : |DE t| ≤ |c| / t ^ 2 * E t := by
    have hxy : |2 * y t * v t| ≤ E t := by
      apply abs_le.mpr
      unfold E
      constructor <;> nlinarith only [sq_nonneg (y t + v t), sq_nonneg (y t - v t)]
    unfold DE
    rw [show -2 * (c / t ^ 2) * y t * v t = -(c / t ^ 2 * (2 * y t * v t)) by ring,
      abs_neg, abs_mul, abs_div, abs_of_pos (show 0 < t ^ 2 by positivity)]
    exact mul_le_mul_of_nonneg_left hxy (by positivity)
  let U := E s * exp (|c| / s)
  let L := E s * exp (-|c| / s)
  have hBounds {t : ℝ} (ht : s ≤ t) : L ≤ E t ∧ E t ≤ U :=
    energy_bounds hs hE (fun t _ ↦ hEn t) hDE ht
  have hL : 0 < L := mul_pos h₀ (exp_pos _)
  let K := |c| * √U
  have hK : 0 ≤ K := by unfold K; positivity
  have hY {t : ℝ} (ht : s ≤ t) : |y t| ≤ √U := abs_le_sqrt
    ((le_add_of_nonneg_right (sq_nonneg (v t))).trans (hBounds ht).2)
  let A (t : ℝ) := y t * cos t - v t * sin t
  let B (t : ℝ) := y t * sin t + v t * cos t
  have hA (t : ℝ) (ht : 0 < t) : HasDerivAt A (c / t ^ 2 * y t * sin t) t := by
    convert ((hy t ht).mul (hasDerivAt_cos t)).sub ((hv t ht).mul (hasDerivAt_sin t)) using 1
    ring
  have hB (t : ℝ) (ht : 0 < t) : HasDerivAt B (-(c / t ^ 2 * y t * cos t)) t := by
    convert ((hy t ht).mul (hasDerivAt_sin t)).add ((hv t ht).mul (hasDerivAt_cos t)) using 1
    ring
  have hRotE (t : ℝ) : A t ^ 2 + B t ^ 2 = E t := by
    calc
      _ = E t * ((sin t) ^ 2 + (cos t) ^ 2) := by unfold A B E; ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
  have hosc {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (t : ℝ) (ht : s ≤ t) :
      |c / t ^ 2 * y t * f t| ≤ K / t ^ 2 := by
    have htp : 0 < t := hs.trans_le ht
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (show 0 < t ^ 2 by positivity)]
    calc
      _ ≤ |c| / t ^ 2 * √U * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hY ht) (by positivity)) (hf t)
          (abs_nonneg _) (by positivity)
      _ = K / t ^ 2 := by unfold K; ring
  refine ⟨K, L, hK, hL, ?_, ?_, ?_⟩
  · intro t ht
    change L ≤ A t ^ 2 + B t ^ 2
    rw [hRotE t]
    exact (hBounds ht).1
  · intro u hu t ht
    exact inverse_square_variation hs hu ht (fun x hx ↦ hA x (hs.trans_le hx)) (hosc abs_sin_le_one)
  · intro u hu t ht
    exact inverse_square_variation hs hu ht (fun x hx ↦ hB x (hs.trans_le hx))
      (fun x hx ↦ by rw [abs_neg]; exact hosc abs_cos_le_one x hx)

/-- A nontrivial solution of `y'' + (1 + c/t²) y = 0` has positive and negative
values separated from zero at arbitrarily large arguments. -/
theorem harmonic_perturbation_signed_peaks {y v : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hy : ∀ t > 0, HasDerivAt y (v t) t)
    (hv : ∀ t > 0, HasDerivAt v (-(1 + c / t ^ 2) * y t) t)
    (h₀ : 0 < y s ^ 2 + v s ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, (∃ t > R, ε < y t) ∧ (∃ t > R, y t < - ε) := by
  let A (t : ℝ) := y t * cos t - v t * sin t
  let B (t : ℝ) := y t * sin t + v t * cos t
  obtain ⟨K, L, hK, hL, hEL, hVA, hVB⟩ := harmonic_quadrature_variation hs hy hv h₀
  have hRot (t : ℝ) : y t = A t * cos t + B t * sin t := quadrature_reconstruction y v t
  let ε := √L / 4
  have hε : 0 < ε := div_pos (sqrt_pos.2 hL) (by norm_num)
  let u := max s (K / ε + 1)
  have hsu : s ≤ u := le_max_left _ _
  have hu : 0 < u := hs.trans_le hsu
  have hKu : K / u ≤ ε := by
    apply (div_le_iff₀ hu).mpr
    have h := (div_lt_iff₀ hε).mp (show K / ε < u from
      (lt_add_one (K / ε)).trans_le (le_max_right _ _))
    linarith only [h, show u * ε = ε * u by ring]
  have htailA (t : ℝ) (ht : u ≤ t) : |A t - A u| ≤ ε :=
    (hVA u hsu t ht).trans
      ((sub_le_self _ (by have ht₀ : 0 < t := hu.trans_le ht; positivity : 0 ≤ K / t)).trans hKu)
  have htailB (t : ℝ) (ht : u ≤ t) : |B t - B u| ≤ ε :=
    (hVB u hsu t ht).trans
      ((sub_le_self _ (by have ht₀ : 0 < t := hu.trans_le ht; positivity : 0 ≤ K / t)).trans hKu)
  have hsize : 2 * ε < |A u| ∨ 2 * ε < |B u| := by
    by_contra! hh
    have ha := pow_le_pow_left₀ (abs_nonneg _) hh.1 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) hh.2 2
    rw [sq_abs] at ha hb
    have h := hEL u hsu
    change L ≤ A u ^ 2 + B u ^ 2 at h
    dsimp [ε] at ha hb
    nlinarith only [ha, hb, h, sq_sqrt hL.le, hL]
  refine ⟨ε, hε, ?_⟩
  rcases hsize with hlarge | hlarge
  · apply signed_peaks_of_quadrature htailA hlarge
    intro R
    obtain ⟨tp, hp, hpc, hps⟩ := sample_angle R 0 le_rfl
    obtain ⟨tn, hn, hnc, hns⟩ := sample_angle R π pi_pos.le
    simp only [cos_zero, sin_zero, cos_pi, sin_pi] at hpc hps hnc hns
    exact ⟨tp, tn, hp, hn,
      by rw [hRot tp, hpc, hps, mul_one, mul_zero, add_zero],
      by rw [hRot tn, hnc, hns, mul_neg_one, mul_zero, add_zero]⟩
  · apply signed_peaks_of_quadrature htailB hlarge
    intro R
    obtain ⟨tp, hp, hpc, hps⟩ := sample_angle R (π / 2) (by positivity)
    obtain ⟨tn, hn, hnc, hns⟩ := sample_angle R (π / 2 + π) (by positivity)
    simp only [cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two, neg_zero] at hpc hps hnc hns
    exact ⟨tp, tn, hp, hn,
      by rw [hRot tp, hpc, hps, mul_zero, mul_one, zero_add],
      by rw [hRot tn, hnc, hns, mul_zero, mul_neg_one, zero_add]⟩


/-- Inverse-square variation gives a limit and a remainder dominated by the inverse argument. -/
private theorem limit_of_inverse_square_variation {F : ℝ → ℝ} {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hvar : ∀ u ≥ s, ∀ t ≥ u, |F t - F u| ≤ K / u - K / t) :
    ∃ a : ℝ, Tendsto F atTop (𝓝 a) ∧ ∀ u ≥ s, |F u - a| ≤ K / u := by
  have hc : Cauchy (map F atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun δ hδ ↦ ?_⟩
    let w := max s (K / δ + 1)
    have hsw : s ≤ w := le_max_left _ _
    have hw : 0 < w := hs.trans_le hsw
    have hkδ : K / w < δ := by
      apply (div_lt_iff₀ hw).mpr
      have hh := (div_lt_iff₀ hδ).mp (show K / δ < w from
        (lt_add_one _).trans_le (le_max_right _ _))
      linarith only [hh, show w * δ = δ * w by ring]
    refine ⟨F '' Ici w, image_mem_map (Ici_mem_atTop w), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hpair {u t : ℝ} (hu : w ≤ u) (ht : u ≤ t) : |F t - F u| < δ := by
      calc
        _ ≤ K / u - K / t := hvar u (hsw.trans hu) t ht
        _ ≤ K / u := sub_le_self _ (div_nonneg hK (hw.trans_le (hu.trans ht)).le)
        _ ≤ K / w := div_le_div_of_nonneg_left hK hw hu
        _ < δ := hkδ
    rw [Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm]; exact hpair hx h
    · exact hpair hy h
  obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨a, ha, fun u hu ↦ ?_⟩
  have hright : Tendsto (fun t : ℝ ↦ K / u - K / t) atTop (𝓝 (K / u)) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      Tendsto.sub (f := fun _ : ℝ ↦ K / u) tendsto_const_nhds
        (tendsto_inv_atTop_zero.const_mul K)
  have hleft : Tendsto (fun t ↦ |F t - F u|) atTop (𝓝 |a - F u|) :=
    (ha.sub tendsto_const_nhds).abs
  rw [abs_sub_comm]
  exact le_of_tendsto_of_tendsto hleft hright
    ((eventually_ge_atTop u).mono fun t ht ↦ hvar u hu t ht)

/-- A nontrivial solution of the inverse-square oscillator has a nonzero harmonic
leading term for the solution and its derivative, with inverse-argument remainders. -/
theorem harmonic_perturbation_asymptotic_pair {y v : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hy : ∀ t > 0, HasDerivAt y (v t) t)
    (hv : ∀ t > 0, HasDerivAt v (-(1 + c / t ^ 2) * y t) t)
    (h₀ : 0 < y s ^ 2 + v s ^ 2) :
    ∃ a b C : ℝ, 0 < a ^ 2 + b ^ 2 ∧ 0 ≤ C ∧
      ∀ t ≥ s, |y t - (a * cos t + b * sin t)| ≤ C / t ∧
        |v t - (-a * sin t + b * cos t)| ≤ C / t := by
  let A (t : ℝ) := y t * cos t - v t * sin t
  let B (t : ℝ) := y t * sin t + v t * cos t
  obtain ⟨K, L, hK, hL, hEL, hVA, hVB⟩ := harmonic_quadrature_variation hs hy hv h₀
  have hRot (t : ℝ) : y t = A t * cos t + B t * sin t := quadrature_reconstruction y v t
  obtain ⟨a, ha, hab⟩ := limit_of_inverse_square_variation (F := A) hs hK hVA
  obtain ⟨b, hb, hbb⟩ := limit_of_inverse_square_variation (F := B) hs hK hVB
  have habL : L ≤ a ^ 2 + b ^ 2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ((ha.pow 2).add (hb.pow 2))
      ((eventually_ge_atTop s).mono fun t ht ↦ hEL t ht)
  have hbound {t : ℝ} (ht : s ≤ t) {e f : ℝ} (he : |e| ≤ 1) (hf : |f| ≤ 1) :
      |(A t - a) * e + (B t - b) * f| ≤ (2 * K) / t := by
    calc
      _ ≤ |(A t - a) * e| + |(B t - b) * f| := abs_add_le _ _
      _ ≤ |A t - a| + |B t - b| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) he)
          (mul_le_of_le_one_right (abs_nonneg _) hf)
      _ ≤ K / t + K / t := add_le_add (hab t ht) (hbb t ht)
      _ = _ := by ring
  refine ⟨a, b, 2 * K, by linarith, by positivity, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [hRot t, show A t * cos t + B t * sin t - (a * cos t + b * sin t) =
      (A t - a) * cos t + (B t - b) * sin t by ring]
    exact hbound ht (abs_cos_le_one _) (abs_sin_le_one _)
  · have hvRot : v t = A t * (-sin t) + B t * cos t := by
      calc
        _ = v t * ((sin t) ^ 2 + (cos t) ^ 2) := by rw [sin_sq_add_cos_sq, mul_one]
        _ = _ := by unfold A B; ring
    rw [hvRot, show A t * (-sin t) + B t * cos t - (-a * sin t + b * cos t) =
      (A t - a) * (-sin t) + (B t - b) * cos t by ring]
    exact hbound ht (by simpa only [abs_neg] using abs_sin_le_one t) (abs_cos_le_one _)

/-- A nontrivial solution of the inverse-square oscillator has a nonzero harmonic
leading term with an absolute remainder bounded by a constant times the inverse argument. -/
theorem harmonic_perturbation_asymptotic {y v : ℝ → ℝ} {c s : ℝ} (hs : 0 < s)
    (hy : ∀ t > 0, HasDerivAt y (v t) t)
    (hv : ∀ t > 0, HasDerivAt v (-(1 + c / t ^ 2) * y t) t)
    (h₀ : 0 < y s ^ 2 + v s ^ 2) :
    ∃ a b C : ℝ, 0 < a ^ 2 + b ^ 2 ∧ 0 ≤ C ∧
      ∀ t ≥ s, |y t - (a * cos t + b * sin t)| ≤ C / t := by
  obtain ⟨a, b, C, hab, hC, h⟩ := harmonic_perturbation_asymptotic_pair hs hy hv h₀
  exact ⟨a, b, C, hab, hC, fun t ht ↦ (h t ht).1⟩

end Josephson

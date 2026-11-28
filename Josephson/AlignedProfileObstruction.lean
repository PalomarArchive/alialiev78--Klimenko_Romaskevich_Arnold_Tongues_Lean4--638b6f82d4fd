module

public import Mathlib.Analysis.Complex.Trigonometric

/-! An obstruction to a fixed harmonic profile from two phase-aligned limits. -/

@[expose] public section

open Filter
open scoped Topology

namespace Josephson

private theorem aligned_harmonic_value {x : ℝ}
    (hx : Complex.exp (Complex.I * (x : ℂ)) = 1) (A B : ℝ) :
    A * Real.cos x + B * Real.sin x = A := by
  rw [mul_comm Complex.I] at hx
  have hc : Real.cos x = 1 := by
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using congrArg Complex.re hx
  have hs : Real.sin x = 0 := by
    simpa only [Complex.exp_ofReal_mul_I_im, Complex.one_im] using congrArg Complex.im hx
  simp only [hc, hs, mul_one, mul_zero, add_zero]

/-- Different limits at equal harmonic phase rule out an asymptotic with
fixed sine and cosine coefficients. -/
theorem not_exists_aligned_harmonic_asymptotic {f : ℝ → ℝ} {z₁ z₂ : ℕ → ℝ} {p c₁ c₂ : ℝ}
    (hz₁ : Tendsto z₁ atTop atTop) (hz₂ : Tendsto z₂ atTop atTop)
    (hc₁ : Tendsto (fun n ↦ f (z₁ n)) atTop (𝓝 c₁))
    (hc₂ : Tendsto (fun n ↦ f (z₂ n)) atTop (𝓝 c₂))
    (hp₁ : ∀ n, Complex.exp (Complex.I * ((z₁ n * p : ℝ) : ℂ)) = 1)
    (hp₂ : ∀ n, Complex.exp (Complex.I * ((z₂ n * p : ℝ) : ℂ)) = 1)
    (hne : c₁ ≠ c₂) :
    ¬ ∃ A B : ℝ, Tendsto (fun z ↦ f z - (A * Real.cos (z * p) + B * Real.sin (z * p)))
      atTop (𝓝 0) := by
  rintro ⟨A, B, h⟩
  have heq {z : ℕ → ℝ} {c : ℝ} (hz : Tendsto z atTop atTop)
      (hc : Tendsto (fun n ↦ f (z n)) atTop (𝓝 c))
      (hp : ∀ n, Complex.exp (Complex.I * ((z n * p : ℝ) : ℂ)) = 1) : c = A := by
    have hzero : Tendsto (fun n ↦ f (z n) - A) atTop (𝓝 0) :=
      (h.comp hz).congr (fun n ↦ by
        simp only [Function.comp_apply, aligned_harmonic_value (hp n) A B])
    exact sub_eq_zero.mp (tendsto_nhds_unique (hc.sub tendsto_const_nhds) hzero)
  exact hne ((heq hz₁ hc₁ hp₁).trans (heq hz₂ hc₂ hp₂).symm)

end Josephson

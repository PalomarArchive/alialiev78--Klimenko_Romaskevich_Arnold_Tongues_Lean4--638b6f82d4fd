module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Arnold tongues of the Josephson equation

The statements are based on A. Klimenko and O. Romaskevich, arXiv:1305.6746v3.
The equations use the real lift with period 2π and rotation measured in full
turns. The trigonometric integral defines the integer-order Bessel function.
For general forcing, the corrected logarithmic scale is log(b/μ)/(bμ).
-/

@[expose] public section

open Real Filter Function Set MeasureTheory
open scoped BigOperators Interval NNReal Topology

namespace Josephson

noncomputable def period : ℝ := 2 * Real.pi

def IsTrajectory (a b μ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 period, HasDerivWithinAt x
    (a / μ + b / μ * Real.cos t + (1 / μ) * Real.cos (x t)) (Icc 0 period) t

noncomputable def poincare (a b μ x₀ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : ℝ → ℝ, IsTrajectory a b μ x ∧ x 0 = x₀ ∧ x period = y}

noncomputable def rotationNumber (a b μ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ ((poincare a b μ)^[n]) 0 / (period * n))

def Returns (b μ : ℝ) (k : ℤ) (x₀ a : ℝ) : Prop :=
  poincare a b μ x₀ = x₀ + period * (k : ℝ)

noncomputable def phaseBias (b μ : ℝ) (k : ℤ) (x₀ : ℝ) : ℝ :=
  sInf {a : ℝ | Returns b μ k x₀ a}

noncomputable def besselJ (k : ℤ) (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, Real.cos ((k : ℝ) * t - z * Real.sin t)) / period

def IsForcedTrajectory (f g : ℝ → ℝ) (a b μ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 period, HasDerivWithinAt x
    (a / μ + b / μ * g t + (1 / μ) * f (x t)) (Icc 0 period) t

noncomputable def forcedPoincare (f g : ℝ → ℝ) (a b μ x₀ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : ℝ → ℝ, IsForcedTrajectory f g a b μ x ∧ x 0 = x₀ ∧ x period = y}

noncomputable def forcedRotationNumber (f g : ℝ → ℝ) (a b μ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ ((forcedPoincare f g a b μ)^[n]) 0 / (period * n))

def ForcingSublevelBound (g : ℝ → ℝ) (L₀ L₃ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / L₀ →
    (volume.restrict (Ioc 0 period)).real {t : ℝ | |g t| < ε} ≤ L₃ * ε

noncomputable def asymmetricForcing (t : ℝ) : ℝ :=
  cos t + (1 / 4) * (|cos t| - (4 / π) * (cos t) ^ 2)

noncomputable def responsePrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..y, f x

def ForcedReturns (g : ℝ → ℝ) (b μ : ℝ) (k : ℤ) (x₀ a : ℝ) : Prop :=
  forcedPoincare cos g a b μ x₀ = x₀ + period * (k : ℝ)

noncomputable def forcedPhaseBias (g : ℝ → ℝ) (b μ : ℝ) (k : ℤ) (x₀ : ℝ) : ℝ :=
  sInf {a : ℝ | ForcedReturns g b μ k x₀ a}

noncomputable def forcedZeroReturnBias (g : ℝ → ℝ) (b μ : ℝ) : ℝ :=
  sInf {a : ℝ | forcedPoincare cos g a b μ 0 = 0}

noncomputable def forcedBesselJ (g : ℝ → ℝ) (k : ℤ) (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, cos ((k : ℝ) * t - z * responsePrimitive g t)) / period

noncomputable def stationaryBesselProfile (g : ℝ → ℝ) (k : ℤ) (s : Finset ℝ) (z : ℝ) : ℝ :=
  ∑ t ∈ s,
    cos (z * responsePrimitive g t + (k : ℝ) * t + (π / ((4 : ℕ) : ℝ)) * Real.sign (deriv g t)) /
      √(period * |deriv g t|)

noncomputable def slowOscillatingModulation (z : ℝ) : ℝ :=
  sin (log (1 + |log ((√z)⁻¹)|))

noncomputable def slowOscillatingEnvelope (z : ℝ) : ℝ :=
  √(((2 : ℕ) : ℝ) / (π * (1 + slowOscillatingModulation z / ((4 : ℕ) : ℝ))))

noncomputable def stationarySideBesselTerm (g : ℝ → ℝ) (k : ℤ) (z t d : ℝ) : ℝ :=
  cos (z * responsePrimitive g t + (k : ℝ) * t + (π / ((4 : ℕ) : ℝ)) * Real.sign d) /
    (((2 : ℕ) : ℝ) * √(period * |d|))

noncomputable def oneSidedBesselProfile (g : ℝ → ℝ) (k : ℤ) (s : Finset ℝ) (z : ℝ) : ℝ :=
  ∑ t ∈ s, (stationarySideBesselTerm g k z t (derivWithin g (Iic t) t) +
    stationarySideBesselTerm g k z t (derivWithin g (Ici t) t))

/-- Both uniform rotation-number bounds. -/
theorem rotation_estimate :
    ∃ C₁ C₂ K₁ K₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧
    ∀ (a b μ : ℝ), 0 < μ → |a| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
      |a / μ - rotationNumber a b μ| ≤
        K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ∧
      K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ≤
        K₁ / √(b * μ) + (2 * K₂) / √(b * μ ^ 3) := by
  sorry

/-- Both uniform Bessel estimates in the article's normalization. -/
theorem bessel_estimate :
    ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
    ∀ (b μ : ℝ) (k : ℤ), 0 < μ → |(k : ℝ) * μ| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
      |phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) ∧
      |phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  sorry

/-- A uniform Bessel bound without a logarithmic loss. -/
theorem bessel_estimate_no_log {b μ : ℝ} {k : ℤ} (hμ : 0 < μ)
    (hk : |(k : ℝ) * μ| + 1 ≤ (1 / 2) * √(b * μ)) (hb : 4 * μ ≤ b) :
    |phaseBias b μ k 0 / μ - (k : ℝ) + (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (200000 + 200000 / μ ^ 3) ∧
    |phaseBias b μ k π / μ - (k : ℝ) - (1 / μ) * besselJ k (-(b / μ))| ≤
        (1 / b) * (200000 + 200000 / μ ^ 3) := by
  sorry

/-- The frontier in the (a,b) plane is exactly the union of both phase graphs. -/
theorem integer_tongue_frontier {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    frontier {p : ℝ × ℝ | rotationNumber p.1 p.2 μ = (k : ℝ)} =
      {p : ℝ × ℝ | p.1 = phaseBias p.2 μ k 0 ∨ p.1 = phaseBias p.2 μ k π} := by
  sorry

/-- Coincidences occur at arbitrarily large positive forcing, at every fixed positive μ. -/
theorem unbounded_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∀ R : ℝ, ∃ b > max R 0,
      phaseBias b μ k 0 = phaseBias b μ k π ∧
      ∀ x : ℝ, Returns b μ k x (phaseBias b μ k 0) := by
  sorry

/-- The level set in the positive-μ parameter domain has interior exactly for integer rotation numbers. -/
theorem phase_lock_iff_integer (ρ : ℝ) :
    (interior {p : ℝ × ℝ × ℝ |
      0 < p.2.2 ∧ rotationNumber p.1 p.2.1 p.2.2 = ρ}).Nonempty ↔
      ∃ k : ℤ, ρ = (k : ℝ) := by
  sorry

/-- The explicit even mean-zero forcing obeys the four bounds and has distinct one-sided slopes. -/
theorem asymmetricForcing_hypotheses :
    Periodic asymmetricForcing period ∧
    (∀ t, asymmetricForcing (-t) = asymmetricForcing t) ∧
    (∫ t in (0 : ℝ)..period, asymmetricForcing t) = 0 ∧
    (∀ t, |asymmetricForcing t| ≤ 2) ∧ LipschitzWith 2 asymmetricForcing ∧
    ForcingSublevelBound asymmetricForcing 4 12 ∧
    asymmetricForcing (π / 2) = 0 ∧
    HasDerivWithinAt asymmetricForcing (-5 / 4) (Iic (π / 2)) (π / 2) ∧
    HasDerivWithinAt asymmetricForcing (-3 / 4) (Ici (π / 2)) (π / 2) ∧
    ¬ DifferentiableAt ℝ asymmetricForcing (π / 2) := by
  sorry

/-- Both uniform estimates for general time forcing under the stated sublevel condition. The response is explicitly Lipschitz for IVP uniqueness, and the constants do not depend on its Lipschitz constant. -/
theorem section5_rotation_estimate {L₀ L₁ L₂ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    ∃ C₁ C₂ K₁ K₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧
    ∀ (f g : ℝ → ℝ) (Lf : ℝ≥0),
      LipschitzWith Lf f → LipschitzWith ⟨L₂, h₂.le⟩ g →
      Periodic f period → Periodic g period →
      (∫ t in (0 : ℝ)..period, f t) = 0 → (∫ t in (0 : ℝ)..period, g t) = 0 →
      (∀ x, |f x| ≤ L₁) → (∀ t, |g t| ≤ L₁) → ForcingSublevelBound g L₀ L₃ →
      ∀ (a b μ : ℝ), 0 < μ → |a| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
        |a / μ - forcedRotationNumber f g a b μ| ≤
          K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ∧
        K₁ / √(b * μ) + K₂ / (b * μ) * log (b / μ) ≤
          K₁ / √(b * μ) + (2 * K₂) / √(b * μ ^ 3) := by
  sorry

/-- An admissible even Lipschitz forcing contradicts the stated uniform logarithmic bound already at the phase-zero return with rotation zero. -/
theorem asymmetricForcing_violates_section5_bound :
    ¬ ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ b μ : ℝ, 0 < μ → 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
        |forcedZeroReturnBias asymmetricForcing b μ / μ + (1 / μ) / period *
          (∫ t in (0 : ℝ)..period, cos ((b / μ) * responsePrimitive asymmetricForcing t))| ≤
          (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  sorry

section

variable {g : ℝ → ℝ} {N : ℝ} (hg : Continuous g)
  (hgN : ∀ t, |g t| ≤ N)
  (hgper : Periodic g period) (hgeven : ∀ t, g (-t) = g t)
  (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)

include hg hgN hgper hgeven hgzero

/-- For an even bounded continuous periodic mean-zero forcing, phases zero and π give the exact endpoints of the integer rotation section. -/
theorem forced_integer_tongue_section {b μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    {a : ℝ | forcedRotationNumber cos g a b μ = (k : ℝ)} =
      Icc (min (forcedPhaseBias g b μ k 0) (forcedPhaseBias g b μ k π))
        (max (forcedPhaseBias g b μ k 0) (forcedPhaseBias g b μ k π)) := by
  sorry

end

/-- Both boundary estimates hold with constants uniform over the stated forcing class and the logarithmic contribution K₃ log(b/μ)/(bμ). -/
theorem section5_bessel_estimate_corrected {L₀ L₁ L₂ L₃ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (g : ℝ → ℝ), LipschitzWith ⟨L₂, h₂.le⟩ g → Periodic g period → (∀ t, g (-t) = g t) →
        (∀ t, |g t| ≤ L₁) → (∫ t in (0 : ℝ)..period, g t) = 0 →
        ForcingSublevelBound g L₀ L₃ →
        ∀ (b μ : ℝ) (k : ℤ), 0 < μ →
          |(k : ℝ) * μ| + 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
          |forcedPhaseBias g b μ k 0 / μ - (k : ℝ) + (1 / μ) * forcedBesselJ g k (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + (K₃ / μ) * log (b / μ)) ∧
          |forcedPhaseBias g b μ k π / μ - (k : ℝ) - (1 / μ) * forcedBesselJ g k (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + (K₃ / μ) * log (b / μ)) := by
  sorry

/-- Every late coincidence approaches the phase grid. There are coincidences near each late node, with a strictly increasing selection of asymptotically exact spacing. -/
theorem exists_admissible_forcing_with_localized_adjacencies :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let p := responsePrimitive g (π / 2)
        let q := (k : ℝ) * (π / 2) - π / 4
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        IsClosed {b : ℝ | forcedPhaseBias g b μ k 0 = forcedPhaseBias g b μ k π} ∧
        IsDiscrete {b : ℝ | forcedPhaseBias g b μ k 0 = forcedPhaseBias g b μ k π} ∧
        (∀ ε > 0,
          (∃ Z > 0, ∀ z ≥ Z, V 0 z = V π z →
            ∃ n : ℕ, |z * p + q - ((n : ℝ) * π + π / 2)| < ε) ∧
          (∃ N : ℕ, ∀ n ≥ N, ∃ z > 0, V 0 z = V π z ∧
            |z * p + q - ((n : ℝ) * π + π / 2)| < ε)) ∧
        (∃ N : ℕ, ∃ z : ℕ → ℝ, StrictMono z ∧ Tendsto z atTop atTop ∧
          (∀ n, 0 < z n ∧ V 0 (z n) = V π (z n) ∧
            ((↑(n + N) : ℝ) * π - q) / p < z n ∧ z n < ((↑(n + 1 + N) : ℝ) * π - q) / p ∧
            ∀ x, ForcedReturns g (μ * z n) μ k x (V 0 (z n))) ∧
          Tendsto (fun n ↦ z n - (((↑(n + N) : ℝ) * π + π / 2 - q) / p)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ μ * z (n + 1) - μ * z n) atTop (𝓝 (μ * (π / p))))) := by
  sorry

/-- Each late phase cell has a unique Bessel zero. Every sufficiently late coincidence lies within C(1+log z)/√z of a Bessel zero, with the converse bound at each late Bessel zero. -/
theorem exists_admissible_forcing_with_bessel_adjacency_comparison :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ k : ℤ, Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) -
        slowOscillatingEnvelope z * cos (z * responsePrimitive g (π / 2) +
          (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0)) ∧
      (∀ k : ℤ,
        let p := responsePrimitive g (π / 2)
        let q := (k : ℝ) * (π / 2) - π / 4
        ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
          z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
          forcedBesselJ g k (-z) = 0) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let Adj := fun z : ℝ ↦ forcedPhaseBias g (μ * z) μ k 0 = forcedPhaseBias g (μ * z) μ k π
        let J := fun z : ℝ ↦ forcedBesselJ g k (-z)
        ∃ C Z : ℝ, 0 < C ∧ 0 < Z ∧
          (∀ z ≥ Z, Adj z → ∃ y > 0, J y = 0 ∧ |y - z| ≤ C * ((1 + log z) / √z)) ∧
          (∀ y ≥ Z, J y = 0 → ∃ z > 0, Adj z ∧ |z - y| ≤ C * ((1 + log y) / √y))) := by
  sorry

/-- The return bias is real analytic in amplitude for continuous bounded mean-zero forcing. -/
theorem analyticAt_forcedPhaseBias {g : ℝ → ℝ} {N : ℝ≥0} {μ : ℝ}
    (hμ : 0 < μ) (hg : Continuous g) (hgN : ∀ t, |g t| ≤ N)
    (hzero : (∫ t in (0 : ℝ)..period, g t) = 0) (k : ℤ) (x₀ b : ℝ) :
    AnalyticAt ℝ (fun b' ↦ forcedPhaseBias g b' μ k x₀) b := by
  sorry

/-- One admissible slowly oscillating forcing realizes the Bessel ranges,
modulated width and midpoint profiles, exact physical endpoint and width
cluster sets, and late transverse coincidences with linear width cusps. -/
theorem exists_admissible_forcing_with_joint_bessel_width_and_adjacencies :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      (∀ k : ℤ, Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) -
        slowOscillatingEnvelope z * cos (z * responsePrimitive g (π / 2) +
          (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0)) ∧
      (∀ (k : ℤ) (l : ℝ), (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
        Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop (𝓝 l)) ↔
          l ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4))))) ∧
      (∀ (k : ℤ) (θ l : ℝ), (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
        Tendsto (fun n ↦ Complex.exp (Complex.I *
          ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ))) atTop
          (𝓝 (Complex.exp (Complex.I * (θ : ℂ)))) ∧
        Tendsto (fun n ↦ √(z n) * forcedBesselJ g k (-(z n))) atTop (𝓝 l)) ↔
          l ∈ Icc
            (min (√(2 / (π * (5 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))
              (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4)))
            (max (√(2 / (π * (5 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4))
              (√(2 / (π * (3 / 4))) * cos (θ + (k : ℝ) * (π / 2) - π / 4)))) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        let P := fun z : ℝ ↦ slowOscillatingEnvelope z *
          cos (z * responsePrimitive g (π / 2) + (k : ℝ) * (π / 2) - π / 4)
        Tendsto (fun z : ℝ ↦ √z * ((max (V 0 z) (V π z) - min (V 0 z) (V π z)) / μ) -
          (2 / μ) * |P z|) atTop (𝓝 0) ∧
        Tendsto (fun z : ℝ ↦ √z * ((V 0 z + V π z) / (2 * μ) - (k : ℝ))) atTop (𝓝 0)) ∧
      (∀ μ > 0, ∀ (k : ℤ) (R : ℝ), ∃ z > max R 0,
        forcedPhaseBias g (μ * z) μ k 0 = forcedPhaseBias g (μ * z) μ k π ∧
        ∀ x, ForcedReturns g (μ * z) μ k x (forcedPhaseBias g (μ * z) μ k 0)) ∧
      (let p := responsePrimitive g (π / 2)
       ∀ μ > 0, ∀ k : ℤ,
        let q := (k : ℝ) * (π / 2) - π / 4
        let V := fun (x z : ℝ) ↦ forcedPhaseBias g (μ * z) μ k x
        let D := fun z : ℝ ↦ V π z - V 0 z
        Tendsto (fun z ↦ √z * deriv D z + 2 * p * slowOscillatingEnvelope z * sin (z * p + q))
          atTop (𝓝 0) ∧
        ∃ T > 0,
          (∀ z ≥ T, V 0 z = V π z → deriv D z ≠ 0) ∧
          ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
            z ∈ Icc (((n : ℝ) * π - q) / p) (((↑(n + 1) : ℝ) * π - q) / p) ∧
              V 0 z = V π z) ∧
      (∀ μ > 0, ∀ (k : ℤ) (l : ℝ × ℝ),
        (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
          Tendsto (fun n ↦
            (√(z n) * (forcedPhaseBias g (μ * z n) μ k 0 - (k : ℝ) * μ),
             √(z n) * (forcedPhaseBias g (μ * z n) μ k π - (k : ℝ) * μ)))
            atTop (𝓝 l)) ↔
          l.1 = -l.2 ∧ l.2 ∈ Icc (-√(2 / (π * (3 / 4)))) (√(2 / (π * (3 / 4))))) ∧
      (∀ μ > 0, ∀ (k : ℤ) (l : ℝ),
        (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
          Tendsto (fun n ↦
            let a₀ := forcedPhaseBias g (μ * z n) μ k 0
            let aπ := forcedPhaseBias g (μ * z n) μ k π
            √(z n) * (max a₀ aπ - min a₀ aπ)) atTop (𝓝 l)) ↔
          l ∈ Icc 0 (2 * √(2 / (π * (3 / 4))))) ∧
      (∀ μ > 0, ∀ k : ℤ,
        let V := fun (x u : ℝ) ↦ forcedPhaseBias g u μ k x
        let D := fun u : ℝ ↦ V π u - V 0 u
        ∃ B > 0, ∀ b ≥ B, V 0 b = V π b →
          0 < |deriv D b| ∧
            Tendsto (fun u ↦ (max (V 0 u) (V π u) - min (V 0 u) (V π u)) / |u - b|)
              (𝓝[≠] b) (𝓝 |deriv D b|)) := by
  sorry

/-- An admissible even Lipschitz forcing has an exact interval of zero-order scaled Bessel limits at frequencies with identical central phase. -/
theorem exists_admissible_forcing_with_aligned_bessel_interval :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      ∀ l : ℝ, (∃ z : ℕ → ℝ, (∀ n, 0 < z n) ∧ Tendsto z atTop atTop ∧
        (∀ n, Complex.exp (Complex.I * ((z n * responsePrimitive g (π / 2) : ℝ) : ℂ)) = 1) ∧
        Tendsto (fun n ↦ √(z n) * forcedBesselJ g 0 (-(z n))) atTop (𝓝 l)) ↔
          l ∈ Icc (1 / √(π * (5 / 4))) (1 / √(π * (3 / 4))) := by
  sorry

/-- For an admissible forcing, neither zero-turn boundary has a harmonic profile with fixed coefficients at the central stationary frequency. -/
theorem exists_admissible_forcing_without_fixed_boundary_profiles :
    ∃ g : ℝ → ℝ, Periodic g period ∧ (∀ t, g (-t) = g t) ∧
      (∫ t in (0 : ℝ)..period, g t) = 0 ∧ (∀ t, |g t| ≤ 2) ∧
      LipschitzWith 2 g ∧ ForcingSublevelBound g 4 12 ∧
      0 < responsePrimitive g (π / 2) ∧
      ∀ μ > 0, ∀ x₀, x₀ = 0 ∨ x₀ = π →
        ¬ ∃ A B : ℝ, Tendsto (fun b : ℝ ↦
          √(b / μ) * (forcedPhaseBias g b μ 0 x₀ / μ) -
            (A * cos (b * (responsePrimitive g (π / 2) / μ)) +
              B * sin (b * (responsePrimitive g (π / 2) / μ)))) atTop (𝓝 0) := by
  sorry

/-- The normalized sublevel measure converges to the sum of reciprocal one-sided slope magnitudes over the canonical period. -/
theorem tendsto_oneSided_forcing_sublevel_density {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hg : LipschitzWith L g)
    (hsub : ForcingSublevelBound g L₀ L₃) (hgper : Periodic g period) (s : Finset ℝ)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0)
    (hL : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t)
    (hR : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Ici t) t) :
    Tendsto (fun δ : ℝ ↦ (volume.restrict (Ioc (0 : ℝ) period)).real
      {t : ℝ | |g t| < δ} / δ) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ t ∈ s, ((|derivWithin g (Iic t) t|)⁻¹ + (|derivWithin g (Ici t) t|)⁻¹))) := by
  sorry

/-- With N zeros in the canonical period the profile is bounded by the square root of N times L₃ divided by twice the period. -/
theorem abs_oneSidedBesselProfile_le_of_sublevel {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (hgper : Periodic g period)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hslopes : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t ∧
      DifferentiableWithinAt ℝ g (Ici t) t)
    (k : ℤ) (s : Finset ℝ) (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Ico 0 period ∧ g t = 0)
    (z : ℝ) :
    |oneSidedBesselProfile g k s z| ≤ √((s.card : ℝ) * L₃ / (period + period)) := by
  sorry

/-- The total inverse magnitude of the two slopes at all zeros in the half-open period is bounded by the sublevel coefficient L₃. -/
theorem oneSided_forcingSlopeMass_le_of_sublevel {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hg : LipschitzWith L g)
    (hsub : ForcingSublevelBound g L₀ L₃) (hgper : Periodic g period) (s : Finset ℝ)
    (hs : ∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0)
    (hL : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t)
    (hR : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Ici t) t) :
    (∑ t ∈ s, ((|derivWithin g (Iic t) t|)⁻¹ + (|derivWithin g (Ici t) t|)⁻¹)) ≤ L₃ := by
  sorry

/-- The generalized Bessel integral has a uniform inverse-square-root bound for |k| ≤ √z, with no derivative assumption at the zeros. -/
theorem forcedBesselJ_abs_le_inv_sqrt {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (h₀ : 0 < L₀) (h₃ : 0 ≤ L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (k : ℤ) {z : ℝ} (hz : 0 < z) (hk : |(k : ℝ)| ≤ √z) :
    |forcedBesselJ g k (-z)| ≤
      (2 + (2 + 12 * (1 + (L : ℝ)) * (L₃ + period * L₀)) / period) / √z := by
  sorry

/-- The classical stationary sum and additive little-o remainder require ordinary differentiability only at the zeros. -/
theorem forcedBesselJ_stationary_phase_at_differentiable_zeros {g : ℝ → ℝ} {L : ℝ≥0}
    {L₀ L₃ : ℝ} (hg : LipschitzWith L g) (hgper : Periodic g period)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hdiff : ∀ t, g t = 0 → DifferentiableAt ℝ g t) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - stationaryBesselProfile g k s z)
        atTop (𝓝 0) := by
  sorry

/-- A Lipschitz forcing with one-sided derivatives at its zeros has two half-line contributions per zero, with possibly different magnitudes and phases. -/
theorem forcedBesselJ_oneSided_stationary_phase {g : ℝ → ℝ} {L : ℝ≥0} {L₀ L₃ : ℝ}
    (hg : LipschitzWith L g) (hgper : Periodic g period)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0)
    (h₀ : 0 < L₀) (h₃ : 0 < L₃) (hsub : ForcingSublevelBound g L₀ L₃)
    (hslopes : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t ∧
      DifferentiableWithinAt ℝ g (Ici t) t) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun z : ℝ ↦ √z * forcedBesselJ g k (-z) - oneSidedBesselProfile g k s z)
        atTop (𝓝 0) := by
  sorry

/-- At fixed positive damping the two boundary biases for even forcing have opposite leading contributions from the canonical stationary sum. -/
theorem forcedPhaseBias_oneSided_stationary_phase {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hslopes : ∀ t, g t = 0 → DifferentiableWithinAt ℝ g (Iic t) t ∧
      DifferentiableWithinAt ℝ g (Ici t) t) (hμ : 0 < μ) (k : ℤ) :
    ∃ s : Finset ℝ, (∀ t : ℝ, t ∈ s ↔ t ∈ Ico (0 : ℝ) period ∧ g t = 0) ∧
      Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k 0 / μ - (k : ℝ)) +
        (1 / μ) * oneSidedBesselProfile g k s (b / μ)) atTop (𝓝 0) ∧
      Tendsto (fun b : ℝ ↦ √(b / μ) * (forcedPhaseBias g b μ k π / μ - (k : ℝ)) -
        (1 / μ) * oneSidedBesselProfile g k s (b / μ)) atTop (𝓝 0) := by
  sorry

/-- No common choice of constants makes the printed estimate valid for all real-analytic forcings with the four forcing bounds fixed, even on the zero-phase, zero-turn branch. -/
theorem analyticForcing_violates_uniform_section5_bound :
    ¬ ∃ C₁ C₂ K₁ K₂ K₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ (g : ℝ → ℝ), (∀ t, AnalyticAt ℝ g t) → Periodic g period →
        (∀ t, g (-t) = g t) → (∫ t in (0 : ℝ)..period, g t) = 0 →
        (∀ t, |g t| ≤ 2) → LipschitzWith 2 g → ForcingSublevelBound g 4 12 →
        ∀ b μ : ℝ, 0 < μ → 1 ≤ C₁ * √(b * μ) → C₂ * μ ≤ b →
          |forcedZeroReturnBias g b μ / μ + (1 / μ) * forcedBesselJ g 0 (-(b / μ))| ≤
            (1 / b) * (K₁ + K₂ / μ ^ 3 + K₃ * log (b / μ)) := by
  sorry

/-- The contribution combines two distinct one-sided slopes and gives the leading generalized Bessel profile. -/
theorem asymmetricForcing_stationary_phase_neg_arg (k : ℤ) :
    Tendsto (fun z : ℝ ↦ √z * forcedBesselJ asymmetricForcing k (-z) -
      (√(2 / (5 * π)) + √(2 / (3 * π))) *
        cos (z + (k : ℝ) * (π / 2) - π / 4)) atTop (𝓝 0) := by
  sorry

/-- At any fixed positive μ and fixed phase, the bias is real analytic in b. -/
theorem analyticAt_phaseBias {μ : ℝ} (hμ : 0 < μ) (k : ℤ) (x₀ b : ℝ) :
    AnalyticAt ℝ (fun b' ↦ phaseBias b' μ k x₀) b := by
  sorry

/-- At fixed positive μ the coincidence set is closed and discrete, including near b=0. -/
theorem closed_discrete_boundary_coincidences {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    IsClosed {b : ℝ | phaseBias b μ k 0 = phaseBias b μ k π} ∧
      IsDiscrete {b : ℝ | phaseBias b μ k 0 = phaseBias b μ k π} := by
  sorry

/-- The normalized Bessel term has the explicit leading amplitude and phase and an error of order z⁻³ᐟ². -/
theorem besselJ_negative_argument_exact_asymptotic (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 1,
      |besselJ k (-z) - √(2 / π) / √z * cos (-z - (k : ℝ) * (π / 2) + π / 4)| ≤
        C / (z * √z) := by
  sorry

/-- At fixed positive μ, both normalized boundaries have the correct opposite leading trigonometric profiles with error of order 1/b. -/
theorem boundary_bias_trigonometric_asymptotic {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ b ≥ B,
      |phaseBias b μ k 0 / μ - (k : ℝ) +
        √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)| ≤ C / b ∧
      |phaseBias b μ k π / μ - (k : ℝ) -
        √(2 / (π * b * μ)) * cos (-(b / μ) - (k : ℝ) * (π / 2) + π / 4)| ≤ C / b := by
  sorry

/-- The printed phase at order zero fails to approximate the zero-phase boundary at unit damping with an O(log b/b) remainder for any real multiplier. -/
theorem boundary_bias_printed_phase_false (σ : ℝ) :
    ¬ ∃ B C : ℝ, ∀ b ≥ B,
      |phaseBias b 1 0 0 - σ * √(2 / (π * b)) * cos (b + π / 4)| ≤
        C * (log b / b) := by
  sorry

/-- At fixed positive μ, sufficiently large coincidences lie within O(b⁻¹ᐟ²) of the phase grid predicted by the exact leading cosine. -/
theorem adjacency_near_phase_grid {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ b ≥ B,
      phaseBias b μ k 0 = phaseBias b μ k π →
      ∃ m : ℤ, |b / μ + (k : ℝ) * (π / 2) - 3 * π / 4 - (m : ℝ) * π| ≤ C / √b := by
  sorry

/-- Every sufficiently large grid index has a coincidence within its phase cell with error of order b⁻¹ᐟ². -/
theorem adjacency_exists_near_phase_grid {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∃ M : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ, M ≤ m →
      ∃ b : ℝ, 1 ≤ b ∧ phaseBias b μ k 0 = phaseBias b μ k π ∧
        |b / μ + (k : ℝ) * (π / 2) - 3 * π / 4 - (m : ℝ) * π| ≤
          min (π / 2) (C / √b) := by
  sorry

/-- At unit damping, the zero-turn phase-zero error for the explicit forcing scales to the nonzero signed limit −4/(15 period) after multiplication by b/log b. -/
theorem asymmetricForcing_zeroBias_log_limit :
    Tendsto (fun b : ℝ ↦
      (forcedPhaseBias asymmetricForcing b 1 0 0 + forcedBesselJ asymmetricForcing 0 (-b)) *
        (b / log b)) atTop (𝓝 (-(4 / (15 * period)))) := by
  sorry

/-- At each fixed positive damping and order the scaled derivative of the gap differs from twice that of the generalized Bessel integral by a vanishing error bounded by a constant times (1 + log z) / z^(1/6). -/
theorem forcedBessel_gap_derivative_fixed_damping {g : ℝ → ℝ} {L₀ L₁ L₂ L₃ μ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (hg : LipschitzWith ⟨L₂, h₂.le⟩ g) (hgper : Periodic g period)
    (hgeven : ∀ t, g (-t) = g t) (hgN : ∀ t, |g t| ≤ L₁)
    (hgzero : (∫ t in (0 : ℝ)..period, g t) = 0) (hsub : ForcingSublevelBound g L₀ L₃)
    (hμ : 0 < μ) (k : ℤ) :
    let D (z : ℝ) := forcedPhaseBias g (μ * z) μ k π - forcedPhaseBias g (μ * z) μ k 0
    let J (z : ℝ) := forcedBesselJ g k (-z)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : ℝ in atTop,
      |√z * (deriv D z - 2 * deriv J z)| ≤ C * ((1 + log z) / z ^ (1 / 6 : ℝ))) ∧
      Tendsto (fun z : ℝ ↦ √z * (deriv D z - 2 * deriv J z)) atTop (𝓝 0) := by
  sorry

/-- For the original cosine forcing, each late phase cell contains exactly one coincidence and the two branches cross transversely at each late coincidence. -/
theorem cosineForcing_unique_adjacencies {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    let q := (k : ℝ) * (π / 2) - π / 4
    let V := fun (x z : ℝ) ↦ phaseBias (μ * z) μ k x
    ∃ T > 0,
      (∀ z ≥ T, V 0 z = V π z → deriv (fun w ↦ V π w - V 0 w) z ≠ 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃! z : ℝ,
        z ∈ Icc ((n : ℝ) * π - q) ((↑(n + 1) : ℝ) * π - q) ∧ V 0 z = V π z := by
  sorry

end Josephson

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-! The real lift of the Josephson equation and normalization of its Poincaré map. -/

@[expose] public section

open Filter Function Set
open scoped Interval

namespace Josephson

/-- The time period and the circumference in the angle coordinate. -/
noncomputable def period : ℝ := 2 * Real.pi

/-- Equation (1) on the real lift, with direction (t) increasing. -/
def IsTrajectory (a b μ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 period, HasDerivWithinAt x
    (a / μ + b / μ * Real.cos t + (1 / μ) * Real.cos (x t)) (Icc 0 period) t

/-- The endpoint of the solution starting at `x₀`. For positive `μ`, the set
of such endpoints is a singleton by existence and uniqueness of the IVP. -/
noncomputable def poincare (a b μ x₀ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : ℝ → ℝ, IsTrajectory a b μ x ∧ x 0 = x₀ ∧ x period = y}

/-- Rotation measured in turns per application of the Poincaré map. -/
noncomputable def rotationNumber (a b μ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ ((poincare a b μ)^[n]) 0 / (period * n))

/-- A return to the given phase with displacement exactly `k` turns. -/
def Returns (b μ : ℝ) (k : ℤ) (x₀ a : ℝ) : Prop :=
  poincare a b μ x₀ = x₀ + period * (k : ℝ)

/-- The bias at a prescribed return phase. The phase (0) gives (a_{0,k}),
and the phase (π) gives (a_{π,k}). -/
noncomputable def phaseBias (b μ : ℝ) (k : ℤ) (x₀ : ℝ) : ℝ :=
  sInf {a : ℝ | Returns b μ k x₀ a}

/-- Integer-order Bessel function of the first kind, via (9) in arXiv:1305.6746v3. -/
noncomputable def besselJ (k : ℤ) (z : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period, Real.cos ((k : ℝ) * t - z * Real.sin t)) / period

/-- Trajectories on one forcing period of equation (2). -/
def IsForcedTrajectory (f g : ℝ → ℝ) (a b μ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 period, HasDerivWithinAt x
    (a / μ + b / μ * g t + (1 / μ) * f (x t)) (Icc 0 period) t

/-- Endpoint of the initial value problem for response `f` and forcing `g`. -/
noncomputable def forcedPoincare (f g : ℝ → ℝ) (a b μ x₀ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : ℝ → ℝ, IsForcedTrajectory f g a b μ x ∧ x 0 = x₀ ∧ x period = y}

/-- Rotation number of the general forced equation, measured in turns. -/
noncomputable def forcedRotationNumber (f g : ℝ → ℝ) (a b μ : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ ((forcedPoincare f g a b μ)^[n]) 0 / (period * n))

end Josephson

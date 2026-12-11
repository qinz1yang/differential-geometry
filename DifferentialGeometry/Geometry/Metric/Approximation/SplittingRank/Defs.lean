module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

universe u v
variable {X : Type u} [MetricSpace X]

def HasEuclideanSplitting (p : X) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (Y : Type v) (mY : MetricSpace Y), letI := mY
    ∃ q : Y, Nonempty (KleinerLottApproximation.KleinerLottApprox p
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), q)) ε)

noncomputable def splittingRank (p : X) (β : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => HasEuclideanSplitting.{u, v} p k (β k)) N

end DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank

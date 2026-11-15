module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolution

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

def StandardSolution.BoundedCurvatureSpatiallyCanonical (Θ eps τ₀ Λ C : ℝ) : Prop :=
  ∀ (S : StandardSolution) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ∈ Icc τ₀ Θ →
    metricScalarAt (S.val.metric t) x ≤ Λ →
      ∃ W : Geometry.Neck.SpatialCanonicalWitness (S.val.metric t) eps C C x, W.capTubeHasNeckChart eps

end DifferentialGeometry.RicciFlow

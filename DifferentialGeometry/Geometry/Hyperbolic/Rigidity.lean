module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]

def hasConstantSectionalCurvature (g : SmoothRiemannianMetric (𝓡 3) M) (K : ℝ) : Prop :=
  ∀ (p : M) (v w : TangentSpace (𝓡 3) p),
    LinearIndependent ℝ ![v, w] → Curvature.Riemann.SectionalCurvature.sectionalCurvature g p v w = K

end DifferentialGeometry.Geometry.Hyperbolic

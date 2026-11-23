module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def IsJacobiAt (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : Prop :=
  covDerivAlong (I := I) g γ
      (fun s : ℝ => covDerivAlong (I := I) g γ J s) t
    + (DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) (γ t))
        (J t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)
    = 0

def IsJacobiAlong (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∀ t : ℝ, IsJacobiAt (I := I) g γ J t

def jacobiWronskian
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J K : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  g.inner (γ t) (covDerivAlong (I := I) g γ J t) (K t) -
    g.inner (γ t) (J t) (covDerivAlong (I := I) g γ K t)

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

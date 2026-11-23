module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff

open TangentBundle
  (chartFiberCoord chartFiberCoord_self_zero extChartAt_tangent_zero_apply_chartFiber)

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
variable [riemannianBundle : RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

section DiagExp

omit [ConnectedSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def diagExp
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    TangentBundle I M → M × M :=
  fun u => (u.proj, expMapIntrinsic (I := I) g hEnorm u.proj u.snd)

end DiagExp

section CoordMap

def chartFlowVelocityCoordMap
    (α : M) (γ : ℝ → M) (V₀ : ℝ → TangentBundle I M) (c : ℝ) :
    ℝ × ℝ → E × E :=
  fun p =>
    (extChartAt I α (γ p.2),
      chartFiberCoord (I := I) α
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ p.2)
          ((p.1 / c) • (V₀ p.2).snd)))

end CoordMap

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

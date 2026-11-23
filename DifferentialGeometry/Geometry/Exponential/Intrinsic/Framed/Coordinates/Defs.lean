module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set
open scoped Bundle Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

open DifferentialGeometry.Geometry.Riemannian.Exponential

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

noncomputable def intrinsicFrameCLM
    (g : SmoothRiemannianMetric I M) (p : M) : E →L[Real] E :=
  LinearMap.toContinuousLinearMap
    (normalFrame (I := I) g p).toLinearEquiv.toLinearMap

noncomputable def intrinsicFrameCLE
    (g : SmoothRiemannianMetric I M) (p : M) : E ≃L[Real] E := by
  let L : E ≃ₗ[Real] E := (normalFrame (I := I) g p).toLinearEquiv
  exact L.toContinuousLinearEquiv

section

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

noncomputable def intrinsicFramedExp
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) : E → M :=
  fun z => expMapIntrinsic (I := I) g hEnorm p
    (show TangentSpace I p from intrinsicFrameCLM (I := I) g p z)

noncomputable def intrinsicFrameMetric
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) : E → E →L[Real] E →L[Real] Real :=
  fun z =>
    let F : E → M := intrinsicFramedExp (I := I) g hEnorm p
    let D : E →L[Real] TangentSpace I (F z) :=
      mfderiv (modelWithCornersSelf Real E) I F z
    (ContinuousLinearMap.precomp Real D).comp
      ((g.inner (F z)).comp D)

end

end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry

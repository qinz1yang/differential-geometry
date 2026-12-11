module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Smoothness

@[expose] public section

open Set Function Filter Bundle
open scoped Topology ContDiff
open DifferentialGeometry (SmoothRiemannianMetric)

noncomputable section

namespace DifferentialGeometry.Topology.Covering.UniversalCover





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Topology.Covering.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

noncomputable def liftedMetric (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I
      (DifferentialGeometry.Topology.Covering.UniversalCover M) where
  inner x' := g.inner (proj x')
  symm x' v w := g.symm (proj x') v w
  pos x' v hv := g.pos (proj x') v hv
  isVonNBounded x' := g.isVonNBounded (proj x')
  contMDiff := uc_liftedMetric_contMDiff (I := I) (M := M) g

@[reducible] noncomputable def ucPseudoEMetricSpace
    (g : SmoothRiemannianMetric I
        (DifferentialGeometry.Topology.Covering.UniversalCover M))
    [RegularSpace
      (DifferentialGeometry.Topology.Covering.UniversalCover M)] :
    PseudoEMetricSpace
      (DifferentialGeometry.Topology.Covering.UniversalCover M) :=
  letI : RiemannianBundle
      (fun (x : DifferentialGeometry.Topology.Covering.UniversalCover M) ↦
        TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun (x : DifferentialGeometry.Topology.Covering.UniversalCover M) ↦
        TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  PseudoEMetricSpace.ofRiemannianMetric I _





end DifferentialGeometry.Topology.Covering.UniversalCover

end

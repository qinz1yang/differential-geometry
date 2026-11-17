module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Smoothness
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross

@[expose] public section

open Set Function Filter Bundle
open scoped Topology ContDiff
open DifferentialGeometry (SmoothRiemannianMetric)

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

noncomputable def liftedMetric (g : SmoothRiemannianMetric I M) :
    SmoothRiemannianMetric I
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) where
  inner x' := g.inner (proj x')
  symm x' v w := g.symm (proj x') v w
  pos x' v hv := g.pos (proj x') v hv
  isVonNBounded x' := g.isVonNBounded (proj x')
  contMDiff := uc_liftedMetric_contMDiff (I := I) (M := M) g

@[reducible] noncomputable def ucPseudoEMetricSpace
    (g : SmoothRiemannianMetric I
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M))
    [RegularSpace
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M)] :
    PseudoEMetricSpace
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :=
  letI : RiemannianBundle
      (fun (x : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) ↦
        TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun (x : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) ↦
        TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  PseudoEMetricSpace.ofRiemannianMetric I _

omit [SigmaCompactSpace M] [ConnectedSpace M] in
omit [I.Boundaryless] in
theorem uc_regularSpace (I : ModelWithCorners ℝ E H) :
    RegularSpace
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) := by
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  infer_instance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [ConnectedSpace M] in
theorem liftedMetric_inner_eq (g : SmoothRiemannianMetric I M)
    (x' : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    ∀ (v w : E),
      g.inner (proj x') v w =
        (liftedMetric (I := I) g).inner x' v w :=
  fun _ _ => rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem liftedMetric_injective :
    Function.Injective (liftedMetric (I := I) (M := M)) := by
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  intro g h heq
  apply DifferentialGeometry.SmoothRiemannianMetric.ext_inner
  intro x v w
  let x' : UniversalCover M := ⟨x, ⟦PathConnectedSpace.somePath default x⟧⟩
  exact congrArg (fun k : DifferentialGeometry.SmoothRiemannianMetric I (UniversalCover M) =>
    k.inner x' v w) heq

section ModelChange

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem liftedMetric_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) :
    liftedMetric (I := I.transContinuousLinearEquiv e) (g.transContinuousLinearEquiv e) =
      (liftedMetric (I := I) g).transContinuousLinearEquiv e := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hL : (g.transContinuousLinearEquiv e).inner (proj x) v w =
      g.inner (proj x) (e.symm v) (e.symm w) := by
    have h := SmoothRiemannianMetric.transContinuousLinearEquiv_inner (I := I) g e (proj x) v w
    exact h
  have hR : ((liftedMetric (I := I) g).transContinuousLinearEquiv e).inner x v w =
      g.inner (proj x) (e.symm v) (e.symm w) := by
    have h := SmoothRiemannianMetric.transContinuousLinearEquiv_inner (I := I)
      (liftedMetric (I := I) g) e x v w
    exact h.trans rfl
  rw [show (liftedMetric (I := I.transContinuousLinearEquiv e)
        (g.transContinuousLinearEquiv e)).inner x v w =
        (g.transContinuousLinearEquiv e).inner (proj x) v w from rfl]
  exact hL.trans hR.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem liftedMetric_transContinuousLinearEquiv_symm
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) :
    Diffeomorph.pullbackMetricCross (liftedMetric (I := I) g)
        (ContinuousLinearEquiv.toTransContinuousLinearEquiv I (UniversalCover M) e).symm =
      liftedMetric (I := I.transContinuousLinearEquiv e)
        (g.transContinuousLinearEquiv e) :=
  (liftedMetric_transContinuousLinearEquiv (I := I) g e).symm

end ModelChange

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry

end

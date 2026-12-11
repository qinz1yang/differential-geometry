module

public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity

public section

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Exponential.Smoothness.AwayFromZero





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem expChart_contDiffAt
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : E) (y₀ : M)
    (hy : Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from v)
      ∈ (chartAt H y₀).source) :
    ContDiffAt ℝ ∞
      (fun b : E => extChartAt I y₀
        (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from b))) v := by
  have hexp : ContMDiffAt 𝓘(ℝ, E) I ∞
      (fun b : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from b)) v :=
    (Intrinsic.intrinsicFiber_smooth (I := I) g hEnorm p).contMDiffAt
  have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I y₀)
      (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from v)) :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := y₀)).contMDiffAt
      ((chartAt H y₀).open_source.mem_nhds hy)
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun b : E => extChartAt I y₀
        (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from b))) v :=
    hchart.comp v hexp
  exact contMDiffAt_iff_contDiffAt.mp hcomp




end DifferentialGeometry.Geometry.Exponential.Smoothness.AwayFromZero

module

public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.RoundCylinder

public section

noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Neck

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace M] [ChartedSpace H M]

structure cylindricalChart where
  domain : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
  target : TopologicalSpace.Opens M
  chart : domain ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ target
  scale : ℝ
  scale_pos : 0 < scale

variable {J}

@[expose] def cylindricalChart.region (C : cylindricalChart J (M := M)) (U : Set C.domain) : Set M :=
  Subtype.val '' (C.chart '' U)

@[expose] def cylindricalChart.axial (C : cylindricalChart J (M := M)) : M → ℝ :=
  Subtype.val.extend
    (fun y : C.target ↦ (Real.sqrt C.scale)⁻¹ *
      (C.chart.symm y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2)
    (fun _ ↦ 0)

variable [FiniteDimensional ℝ F] [IsManifold J ∞ M] [T2Space M]

@[expose] def cylindricalChart.metricCloseOn (C : cylindricalChart J (M := M))
    (g : SmoothRiemannianMetric J M) (ε : ℝ) (U : Set C.domain) : Prop :=
  ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
    metricDerivNorm k
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart)
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain)
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain) x ≤ ε

end DifferentialGeometry.Geometry.Neck

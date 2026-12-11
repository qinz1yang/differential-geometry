module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.RampAnglePotential
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps

public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] in
theorem ricciTangent_lower_bound (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b)
    (lambda x t : ℝ) (ht : t ∈ Icc a b) (c : ProductCurve M) :
    -(B.B₀) ≤ c.ricciTangent B.family lambda x t := by
  rw [ProductCurve.ricciTangent]
  have hle := ProductCurve.first_component_inner_le_one c B.family.metric lambda x t
  have h := RicciFlow.Extinction.CurveShortening.ricci_pair_ge B t ht (p := c.projection.lift x t)
    (c.unitTangent B.family.metric lambda x t).1
  have h2 : -(B.B₀) ≤ -(B.B₀ * (B.family.metric t).inner (c.projection.lift x t)
      (c.unitTangent B.family.metric lambda x t).1
      (c.unitTangent B.family.metric lambda x t).1) := by
    nlinarith [B.B₀_nonneg, hle]
  linarith

omit [SigmaCompactSpace M] in
theorem curvatureSq_add_ricciTangent_lower_bound
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) (lambda x t : ℝ) (ht : t ∈ Icc a b)
    (c : ProductCurve M) :
    -(B.B₀) ≤ c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t := by
  have h1 := ProductCurve.ricciTangent_lower_bound B lambda x t ht c
  have h2 : 0 ≤ c.curvatureSq B.family.metric lambda x t :=
    ProductCurve.inner_self_nonneg c B.family.metric lambda x t
      (c.curvatureVector B.family.metric lambda)
  linarith

end DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve

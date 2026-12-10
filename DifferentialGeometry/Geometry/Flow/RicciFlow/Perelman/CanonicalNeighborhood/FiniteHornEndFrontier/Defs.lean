module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EscapeFiniteHornLimitRealization

@[expose] public section

noncomputable section
open scoped Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] CheegerGromovLimit.metricSpace CheegerGromovLimit.charted
  CheegerGromovLimit.smooth CheegerGromovLimit.sigmaCompact

noncomputable def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.hornScaleRadii {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) : ℕ → ℝ :=
  fun i => min (H.axial.length / 2) ((i : ℝ) + 1)⁻¹

open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

def FiniteHornEndRealization.{v} (kappa sigma : ℝ) (Phi : ℝ → ℝ) : Prop :=
  ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
    ∀ X : NormalizedSequence.{v} eps kappa sigma Phi,
      RealizedDistanceCurvatureEscape X →
        ∃ L : CheegerGromovLimit X.toFlowSequence, ∃ horn : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn L.metric,
          DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hornDepthThreshold.{v} ≤ horn.collarDepth ∧
          ScaleDirectionNet L.metric horn ∧ ScaleSeparatedEndRays L.metric horn ∧
          (∀ (angles : EndAngles horn) (ray : Geometry.EndRay horn.endpoint) (d : ℕ → ℝ),
            (∀ i, d i ∈ Set.Ioc 0 ray.length) → Filter.Tendsto d Filter.atTop (nhds 0) →
            ConeDistanceRealization horn angles d) ∧
          ScaleCurvatureUpperBound horn horn.axial (hornScaleRadii horn)

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornEndFrontier.ScalarBoundedAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
    [CompleteSpace E] (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ C : ℝ, ∀ x : M, metricScalarAt g x ≤ C

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

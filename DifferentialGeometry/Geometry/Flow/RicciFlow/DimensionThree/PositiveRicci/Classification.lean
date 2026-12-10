module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.RoundLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius
public import DifferentialGeometry.Topology.ThreeManifold.Closed

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci



open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Topology.ThreeManifold

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

theorem hamilton_constant_positive_sectional_curvature_of_injectivity_radius_bound
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hscalar : forall t : Real, t ∈ P.D.carrier →
      forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    (hinj : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I)
      (Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  classical
  let X := Compactness.hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  change DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I) X at hinj
  have hcpl : SeqMetricComplete (I := I) (X.atZero (I := I)) := by
    refine ⟨?_⟩
    intro k
    change MetricComplete (I := I) ((X.term k).atTime (I := I) 0)
    dsimp only [MetricComplete, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.atTime]
    refine @complete_of_compact (X.term k).M ?_ ?_
    with_unfolding_all
      exact hM.1
  have hconn : forall k : Nat,
      letI : TopologicalSpace ((X.atZero (I := I)).obj k).M :=
        ((X.atZero (I := I)).obj k).topology
      ConnectedSpace ((X.atZero (I := I)).obj k).M := by
    intro k
    change @ConnectedSpace (X.term k).M (X.term k).topology
    with_unfolding_all
      exact hM.2.1
  let hderiv : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowCompactnessBounds (I := I) X :=
    Compactness.hamiltonSourceCompactnessBounds (I := I) h0omega hM.1 P hD Q hsel hrm hwindow
  let seed : Compactness.CheegerGromov.Gluing.MetricCompactness.MetricCompactSeed (I := I) (X.atZero (I := I)) :=
    metricCompactSeedOfBoundedGeometry (I := I) (X.atZero (I := I))
      hcpl hderiv.atZeroGeom hinj hconn
  have hd : Nonempty (Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) (X.atZero (I := I)) seed.decay) :=
    Compactness.CheegerGromov.BoundedGeometry.NormalChart.nonempty_bounded_geometry_normal_chart_data (I := I) (X.atZero (I := I))
      hcpl hconn hderiv.atZeroGeom seed.decay seed.realizes
  let canon : CanonicalMetricCompactness (I := I) (X.atZero (I := I)) :=
    seed.higherRegularityCanonicalMetricCompactness (Classical.choice hd) hcpl hconn
  have hcanonConn :
      letI : TopologicalSpace canon.compactness.limit.M := canon.compactness.limit.topology
      ConnectedSpace canon.compactness.limit.M := by
    simpa only [canon] using
      seed.higher_regularity_canonical_metric_compactness_connected (Classical.choice hd) hcpl hconn
  obtain ⟨d, hlimCpl⟩ :=
    Compactness.exists_hamilton_smooth_flow_limit_subsequence (I := I) h0omega hM.1 P hD Q hsel hrm
      hwindow canon
  have hlimitConn :
      letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
      ConnectedSpace d.limit.L.M :=
    Compactness.smooth_flow_limit_connected (I := I) d hcanonConn
  have hzero : (0 : Real) ∈ X.D.carrier := by
    change (0 : Real) ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0
    exact ⟨neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius), le_rfl⟩
  let mc := canon.compactness.compSubseq d.φ d.strictMono
  exact Compactness.constant_positive_sectional_curvature_of_smooth_cgh
    (I := I) (M := M) h0omega hM P hD Q hsel hscalar hpinch
    (Compactness.hamiltonSourceLink (I := I) h0omega P hD Q hsel hwindow)
    hzero d.limit.L mc.subseq mc.strictMono
    (Classical.choice (Compactness.smooth_flow_limit_converges (I := I) d)) hlimCpl hlimitConn



end DifferentialGeometry.RicciFlow.DimensionThree.PositiveRicci

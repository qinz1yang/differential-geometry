module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.CanonicalCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

theorem compactnessSolution
    {α b : Real} (h0 : (0 : Real) ∈ Set.Ioo α b)
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.openInterval
        α b 0 h0)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hcurv : FlowCurvatureBoundedOnCompactWindows (I := I) X)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.term k).M := (X.term k).topology
      ConnectedSpace (X.term k).M) :
    ∃ L : PointedFlowData.{u, uE, uH} (I := I) X.D,
      ∃ subseq : Nat → Nat,
        StrictMono subseq ∧
          Nonempty (SmoothCGHConverges (I := I) X L subseq) ∧
            ∀ t : Real, t ∈ X.D.carrier →
              MetricComplete (I := I) (L.atTime (I := I) t) := by
  have hzero : (0 : Real) ∈ X.D.carrier := by
    rw [hD]
    exact h0
  have hcomplete0 : SeqMetricComplete (I := I) (X.atZero (I := I)) :=
    hcomplete.at_time hzero
  let hgeom0 : Bounds.SeqBoundedGeometry (I := I) (X.atZero (I := I)) :=
    FlowCurvatureBoundedOnCompactWindows.atZeroGeomOpen (I := I) h0 X hD hcomplete hcurv
  have hconn0 : ∀ k : Nat,
      letI : TopologicalSpace ((X.atZero (I := I)).obj k).M :=
        ((X.atZero (I := I)).obj k).topology
      ConnectedSpace ((X.atZero (I := I)).obj k).M := by
    intro k
    change @ConnectedSpace (X.term k).M (X.term k).topology
    exact hconn k
  let seed : Compactness.CheegerGromov.Gluing.MetricCompactness.MetricCompactSeed (I := I) (X.atZero (I := I)) :=
    metricCompactSeedOfBoundedGeometry (I := I) (X.atZero (I := I))
      hcomplete0 hgeom0 hinj hconn0
  have hd : Nonempty (Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) (X.atZero (I := I)) seed.decay) :=
    Compactness.CheegerGromov.BoundedGeometry.NormalChart.nonempty_bounded_geometry_normal_chart_data (I := I) (X.atZero (I := I))
      hcomplete0 hconn0 hgeom0 seed.decay seed.realizes
  let canon : CanonicalMetricCompactness (I := I) (X.atZero (I := I)) :=
    seed.higherRegularityCanonicalMetricCompactness (Classical.choice hd) hcomplete0 hconn0
  obtain ⟨d, hcompleteL⟩ :=
    Fields.exists_smooth_flow_limit_subsequence_of_canonical_metric_compactness (I := I) canon h0 hD hcomplete hcurv
  let mc' : Convergence.MetricCompactLimit (I := I) (X.atZero (I := I)) :=
    canon.compactness.compSubseq d.φ d.strictMono
  refine ⟨d.limit.L, mc'.subseq, mc'.strictMono, ?_, hcompleteL⟩
  exact ⟨SmoothCGHConverges.ofRestrictPullback (I := I)
    d.limit.maps d.limit.metric d.limit.scalar d.limit.ricci d.limit.ricciNorm
    d.limit.source_sigmaCompact
    d.limit.refMetric
    (letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
     letI : ChartedSpace H d.limit.L.M := d.limit.L.charted
     letI : IsManifold I ∞ d.limit.L.M := d.limit.L.smooth
     letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) d.limit.L.M := by
       change IsManifold I ∞ d.limit.L.M
       infer_instance
     letI : SigmaCompactSpace d.limit.L.M := d.limit.L.sigmaCompact
     letI : T2Space d.limit.L.M := d.limit.L.t2
     d.limit.L.S.metric) d.limit.convergence⟩


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

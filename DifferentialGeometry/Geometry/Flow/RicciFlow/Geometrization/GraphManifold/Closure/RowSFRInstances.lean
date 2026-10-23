import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Connection.ConnectionForm.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteRegularity
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Thurston.CyclicSphericalRaw
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.Handle.BallIsotopy
import DifferentialGeometry.Topology.Morse.Strip.ModelTransport
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CyclePartitionGraph
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleUnionSet
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleVertical
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksMaster
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionToriApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutOrientCore
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelPlaceApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutShellChartApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecPortsApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CanonicalRestoredPlugPunctures
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LoopL1E2E
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonE2E
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonLayers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereE2E
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Closure.RowSFRApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleRimCharts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawConnectedSumConsumers
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawFibreExcision
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeProved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting
import DifferentialGeometry.Geometry.Collapse.AssemblyBindingThresholdsApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCyclePartitionApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCycleUnionSetApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCycleVerticalApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyL1NecksMasterApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open FC39P0 FC39P0.X136 FC39P0.X137

theorem fc41_row_sphere_raw_SFR : Nonempty (RawGraphPresentation sphereW) :=
  nonempty_rawGraphPresentation_of_fc41_row_SFR.{0} sphereW sphereStrongCertificate.1
    sphereStrongCertificate_vertex_ne_closedZero_E2E sphereStrongCertificate.2



theorem fc41_row_configuration_closedGeometric_SFR (b : Bool) :
    Nonempty (RawGraphPresentation (configurationW b)) ∨
      ((configurationW b).model.boundary (configurationW b).Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure (configurationW b).model
            (configurationW b).Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_fc41_row_SFR.{0} (configurationW b)
    (configurationStrong b).1 (configurationStrong b).2

theorem fc41_row_zero_closedGeometric_SFR :
    Nonempty (RawGraphPresentation zeroW) ∨
      (zeroW.model.boundary zeroW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure zeroW.model zeroW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_fc41_row_SFR.{0} zeroW zeroStrong.1
    zeroStrong.2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Geometry.Measure.EmbeddedManifoldVolume
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed
public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingOpenTarget
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.History
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open Set Manifold MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem oldOutput_volume_eq_oldTerminal_volume
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric (range E.oldOutput) =
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen
        E.terminal.metric (range E.oldTerminal) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  let : CompactSpace E.old := isCompact_iff_compactSpace.mp E.old_compact
  let : SigmaCompactSpace E.incoming.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        E.incoming.terminalRegularOpen.isOpen)
  let : MeasurableSpace E.incoming.terminalRegularOpen :=
    borel E.incoming.terminalRegularOpen
  let : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
  let : MeasurableSpace Q.Carrier := borel Q.Carrier
  let : BorelSpace Q.Carrier := ⟨rfl⟩
  exact (DifferentialGeometry.volume_range_eq_of_isometric_embeddings
    (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H := EuclideanHalfSpace 3) (H' := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (H'' := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (M := E.old) (N := E.incoming.terminalRegularOpen) (P := Q.Carrier)
    (I := 𝓡∂ 3) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (L := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    E.terminal.metric E.outputMetric E.oldTerminal E.oldOutput
    E.oldTerminal_isSmoothEmbedding.contMDiff E.contMDiff_oldOutput
    E.oldTerminal_isSmoothEmbedding.isEmbedding.injective E.oldOutput_injective
    (fun x _ => (E.oldTerminal_mfderiv_bijective x).injective)
    (fun x _ => (E.oldOutput_mfderiv_bijective x).injective)
    (fun x _ v w => E.old_metric_eq x v w)).symm

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

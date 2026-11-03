module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Geometry.Measure.EmbeddedManifoldVolume
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventRetainedMaps

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open Set Manifold MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u

local instance incomingTerminalSigmaCompact
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    SigmaCompactSpace E.incoming.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      E.incoming.terminalRegularOpen.isOpen)

theorem oldOutput_volume_eq_oldTerminal_volume
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s) :
    riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric (range E.oldOutput) =
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen
        E.terminal.metric (range E.oldTerminal) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  let : CompactSpace E.old := isCompact_iff_compactSpace.mp E.old_compact
  let : SigmaCompactSpace E.incoming.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
        E.incoming.terminalRegularOpen.isOpen)
  let : MeasurableSpace E.incoming.terminalRegularOpen :=
    borel E.incoming.terminalRegularOpen
  let : BorelSpace E.incoming.terminalRegularOpen := ⟨rfl⟩
  let : MeasurableSpace Q.Carrier := borel Q.Carrier
  let : BorelSpace Q.Carrier := ⟨rfl⟩
  exact (DifferentialGeometry.volume_range_eq_of_isometric_embeddings
    (E := ThreeSpace) (H := EuclideanHalfSpace 3) (H' := ThreeSpace) (H'' := ThreeSpace)
    (M := E.old) (N := E.incoming.terminalRegularOpen) (P := Q.Carrier)
    (I := 𝓡∂ 3) (J := ThreeModel) (L := ThreeModel)
    E.terminal.metric E.outputMetric E.oldTerminal E.oldOutput
    E.oldTerminal_isSmoothEmbedding.contMDiff E.contMDiff_oldOutput
    E.oldTerminal_isSmoothEmbedding.isEmbedding.injective E.oldOutput_injective
    (fun x _ => (E.oldTerminal_mfderiv_bijective x).injective)
    (fun x _ => (E.oldOutput_mfderiv_bijective x).injective)
    (fun x _ v w => E.old_metric_eq x v w)).symm

end DifferentialGeometry.RicciFlow.Surgery.Topology.MetricCutCapEvent

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal Manifold
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {T : ObservationTower P g}

def sliceTotalVolume (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice T) : ℝ≥0∞ :=
  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel s.stage.Carrier s.metric univ

def normalizedTotalVolume (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice T) : ℝ≥0∞ :=
  riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel s.stage.Carrier s.normalizedMetric univ

theorem normalizedTotalVolume_eq (s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice T) :
    normalizedTotalVolume s =
      ENNReal.ofReal (Real.sqrt s.time⁻¹) ^ 3 * sliceTotalVolume s := by
  have h := volume_scale_apply (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := s.stage.Carrier) s.time⁻¹
    (inv_pos.mpr s.positive) s.metric univ
  have hr : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  rw [hr] at h
  exact h

end DifferentialGeometry.RicciFlow.LongTime

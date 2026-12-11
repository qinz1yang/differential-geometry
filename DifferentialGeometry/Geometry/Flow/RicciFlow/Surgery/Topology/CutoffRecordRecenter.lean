module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace GeometricCutoffRecord

theorem static_neck_center_eq_parent_neck_chart
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p)
    (b : (H.event i).RetainedBoundaryIndex) :
    ∃ h : ((R.neck b.val.1).sphereMark,
        (if b.val.2 then (1 : ℝ) else -1)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta b.val.1),
      (R.static b).neck.center = (R.neck b.val.1).chart
        ⟨((R.neck b.val.1).sphereMark,
          (if b.val.2 then (1 : ℝ) else -1)), h⟩ := by
  let x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.static b).delta :=
    ⟨((R.static b).neck.sphereMark, 0), by
      have hpos := inv_pos.mpr (R.static b).neck.delta_pos
      constructor <;> linarith⟩
  have hmem := R.recenter_in_buffer b x
  have hcenter := R.recenter_chart b x hmem
  have hparent : ((R.neck b.val.1).sphereMark,
      (if b.val.2 then (1 : ℝ) else -1)) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (R.delta b.val.1) := by
    simpa only [x, add_zero, mul_one, R.recenter_mark] using hmem
  refine ⟨hparent, ?_⟩
  calc
    (R.static b).neck.center = (R.static b).neck.chart x := by
      simpa only [x] using (R.static b).neck.marked.symm
    _ = (R.neck b.val.1).chart
        ⟨((R.neck b.val.1).sphereMark,
          (if b.val.2 then (1 : ℝ) else -1)), hparent⟩ := by
      simpa only [x, add_zero, mul_one, R.recenter_mark] using hcenter

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea

@[expose] public section

noncomputable section

open Set ContinuousMap

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]

namespace SmoothDiskExtension

theorem eqOn_diskExtension {u : C(DifferentialGeometry.Geometry.Measure.Disk, Q)} {U : ℂ → Q}
    (hU : SmoothDiskExtension (E := E) u U) :
    EqOn (DifferentialGeometry.Geometry.Measure.diskExtension u) U
      (Metric.closedBall (0 : ℂ) 1) := fun w hw =>
  (DifferentialGeometry.Geometry.Measure.diskExtension_coe u ⟨w, hw⟩).trans
    (hU.1 ⟨w, hw⟩).symm

end SmoothDiskExtension

end DifferentialGeometry.Geometry

module

public import DifferentialGeometry.Analysis.Complex.ChordLength
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem contMDiff_trace (u : SmoothDisk (I := I) (Q := Q)) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => u.map (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) := by
  have h := (u.contMDiffOn_extension).comp_contMDiff contMDiff_diskBoundary_coe
    (fun t => (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)).property)
  exact h.congr fun t =>
    (DifferentialGeometry.Geometry.Measure.diskExtension_coe u.map (diskBoundary (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))).symm

end General

section EuclideanLine


end EuclideanLine

end DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk

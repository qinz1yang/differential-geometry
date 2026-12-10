module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalDiskFromMorrey
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MorreyDisk
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauUpperComparisonAttainment
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem diskArea_le_of_smoothDisk_of_constantLoops
    [boundarylessI : I.Boundaryless] [t2Q : T2Space Q] [compactQ : CompactSpace Q]
    (g : SmoothRiemannianMetric I Q) (q : Q)
    (w : SmoothDisk (I := I) (Q := Q))
    (hw : ∀ theta, w.map (diskBoundary theta) = constantLoops q theta) :
    diskArea g (fun _ : Disk => q) ≤ diskArea g w.map := by
  obtain ⟨v, hv⟩ := SmoothDisk.exists_lipschitz g w
  rw [← hv]
  exact diskArea_const_le_diskCompetitor g q ⟨v, fun theta => by
    rw [hv]
    exact hw theta⟩

end DifferentialGeometry.RicciFlow.Extinction.Width

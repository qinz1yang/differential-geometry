module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalDiskFromMorrey
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauClassical.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

section StandardModelDensity

variable [FiniteDimensional ℝ E]

end StandardModelDensity

theorem classical_plateau_morrey_iff_has_conformal_minimizing_interior_disk
    [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q) :
    (∃ u : InteriorSmoothDisk (I := I) (Q := Q),
      u.IsConformal g ∧ u.IsHarmonic g ∧
      IsSignedWeaklyMonotoneTrace u.map γ.toContinuousLoop ∧
      IntegrableOn (diskJacobian g u.map) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ w : LipschitzDisk g, (∀ theta, w.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g w.map) ∧
      ∀ w : SmoothDisk (I := I) (Q := Q), (∀ theta, w.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g w.map) ↔
      HasConformalMinimizingInteriorDisk (I := I) (Q := Q) g γ :=
  Iff.rfl

end DifferentialGeometry.RicciFlow.Extinction.Width

module

public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauClassical.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

variable [boundarylessI : I.Boundaryless] [t2Q : T2Space Q] [compactQ : CompactSpace Q]

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
theorem diskCompetitor_minimization_of_lipschitzDisk_minimization
    (g : SmoothRiemannianMetric I Q) {u : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q)}
    {γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q}
    (h : ∀ w : LipschitzDisk g, (∀ theta, w.map (diskBoundary theta) = γ theta) →
      diskArea g u.map ≤ diskArea g w.map) :
    ∀ v : DiskCompetitor g γ.toContinuousLoop,
      diskArea g u.map ≤ diskArea g v.1.map :=
  fun v => h v.1 v.2

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
theorem lipschitzDisk_minimization_of_diskCompetitor_minimization
    (g : SmoothRiemannianMetric I Q) {u : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q)}
    {γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q}
    (h : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      diskArea g u.map ≤ diskArea g v.1.map) :
    ∀ w : LipschitzDisk g, (∀ theta, w.map (diskBoundary theta) = γ theta) →
      diskArea g u.map ≤ diskArea g w.map :=
  fun w hw => h ⟨w, hw⟩

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
theorem smoothDisk_minimization_vacuous_of_no_smoothDisk_trace
    (g : SmoothRiemannianMetric I Q) {u : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q)}
    {γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q}
    (h : ∀ w : SmoothDisk (I := I) (Q := Q),
      ¬ (∀ theta, w.map (diskBoundary theta) = γ theta)) :
    ∀ w : SmoothDisk (I := I) (Q := Q),
      (∀ theta, w.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g w.map :=
  fun w hw => absurd hw (h w)

theorem smoothDisk_minimization_of_lipschitzDisk_minimization
    (g : SmoothRiemannianMetric I Q) {u : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q)}
    {γ : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q}
    (h : ∀ w : LipschitzDisk g, (∀ theta, w.map (diskBoundary theta) = γ theta) →
      diskArea g u.map ≤ diskArea g w.map) :
    ∀ w : SmoothDisk (I := I) (Q := Q),
      (∀ theta, w.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g w.map := by
  intro w hw
  obtain ⟨v, hv⟩ := w.exists_lipschitz g
  have hle := h v (by rw [hv]; exact hw)
  rwa [hv] at hle

end DifferentialGeometry.Geometry.MinimalSurface.Plateau

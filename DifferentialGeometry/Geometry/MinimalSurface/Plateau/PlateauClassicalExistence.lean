module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauClassical.Defs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk
public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.LoopSpace.Loops

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem smoothDisk_exists_lipschitz (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) :
    ∃ v : LipschitzDisk g, v.map = u.map := by
  obtain ⟨V, hV, hbound⟩ := smooth_disk_edist_bound g u
  refine ⟨⟨u.map, ?_⟩, rfl⟩
  refine ⟨NNReal.mk V hV, ?_⟩
  intro z w
  simpa only [ENNReal.ofReal_eq_coe_nnreal hV] using hbound z w

section FiniteDimensional

variable [FiniteDimensional ℝ E]

structure PlateauInteriorMinimizer (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q) where
  disk : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q)
  trace : ∀ theta : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, disk.map (diskBoundary theta) = γ theta
  conformal : disk.IsConformal g
  harmonic : disk.IsHarmonic g
  finite : IntegrableOn (diskJacobian g disk.map) (Metric.closedBall (0 : ℂ) 1)
  minimizingLipschitz : ∀ w : LipschitzDisk g,
    (∀ theta : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, w.map (diskBoundary theta) = γ theta) →
      diskArea g disk.map ≤ diskArea g w.map

theorem isSignedWeaklyMonotoneTrace_of_diskTrace_eq {u : Disk → Q}
    {γ : DifferentialGeometry.Topology.Homotopy.LoopModel.ContinuousFreeLoop Q}
    (h : ∀ theta : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, u (diskBoundary theta) = γ theta) :
    IsSignedWeaklyMonotoneTrace u γ :=
  ⟨id, continuous_id, Or.inl ⟨monotone_id, fun _ => rfl⟩,
    fun t => h (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)⟩

theorem classical_plateau_morrey_of_finite_lipschitz_of_minimizer
    (g : SmoothRiemannianMetric I Q) (gamma : DifferentialGeometry.Topology.LoopSpace.RegularLoop I Q)
    (h : PlateauInteriorMinimizer (I := I) (Q := Q) g gamma.toContinuousLoop) :
    ∃ u : PlateauClassical.InteriorSmoothDisk (I := I) (Q := Q),
      u.IsConformal g ∧ u.IsHarmonic g ∧
      IsSignedWeaklyMonotoneTrace u.map gamma.toContinuousLoop ∧
      IntegrableOn (diskJacobian g u.map) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ w : LipschitzDisk g,
        (∀ theta, w.map (diskBoundary theta) = gamma theta) →
        diskArea g u.map ≤ diskArea g w.map) ∧
      ∀ w : SmoothDisk (I := I) (Q := Q),
        (∀ theta, w.map (diskBoundary theta) = gamma theta) →
        diskArea g u.map ≤ diskArea g w.map := by
  obtain ⟨u, htrace, hconf, hharm, hfin, hmin⟩ := h
  refine ⟨u, hconf, hharm, isSignedWeaklyMonotoneTrace_of_diskTrace_eq htrace, hfin, hmin, ?_⟩
  intro w hw
  obtain ⟨v, hv⟩ := smoothDisk_exists_lipschitz (I := I) (Q := Q) g w
  rw [← hv]
  exact hmin v fun theta => by rw [hv]; exact hw theta

end FiniteDimensional

end DifferentialGeometry.Geometry.MinimalSurface.Plateau

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import DifferentialGeometry.Geometry.Curvature.DiskTraceDensity
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PlateauDiskSmoothness
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothDisk.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

theorem exists_angle_parameter
    (sigma : SmoothWeaklyMonotoneCircleMap) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧
      (∀ θ, φ (θ + 2 * Real.pi) = φ θ + 1) ∧
      (∀ θ, (φ θ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) =
        sigma.map ((θ / (2 * Real.pi) : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
  refine ⟨fun θ => sigma.lift (θ / (2 * Real.pi)),
    sigma.smooth_lift.comp (contDiff_id.div_const _), ?_, ?_, ?_⟩
  · intro a b hab
    exact sigma.monotone_lift (div_le_div_of_nonneg_right hab (by positivity))
  · intro θ
    have hθ : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp
    dsimp only
    rw [hθ, sigma.increment]
  · intro θ
    exact (sigma.lift_eq (θ / (2 * Real.pi))).symm.trans (congrArg (fun r : ℝ =>
      sigma.map (r : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (by ring))

end DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothWeaklyMonotoneCircleMap

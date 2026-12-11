module

public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Proper
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.RiemannianIsometry
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian (riemannianVolumeMeasure)
open scoped Manifold ContDiff

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local instance instMeasurableSpaceIsometryVolume : MeasurableSpace (Hyperboloid E) := borel (Hyperboloid E)
private local instance : BorelSpace (Hyperboloid E) := ⟨rfl⟩

theorem measurePreserving_isometryEquiv (e : Hyperboloid E ≃ᵢ Hyperboloid E) :
    MeasurePreserving e
      (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric)
      (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric) := by
  let D := isometryDiffeomorph e (n := ∞)
  have hmetric : ∀ z : Hyperboloid E, ∀ u v : TangentSpace 𝓘(ℝ, E) z,
      riemannianMetric.inner z u v = riemannianMetric.inner (D z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D z u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D z v) := by
    intro z u v
    exact (riemannianMetric_inner_mfderiv_isometryEquiv e z u v).symm
  have hmap := Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    riemannianMetric riemannianMetric D D.isLocalDiffeomorph D.injective hmetric
  refine ⟨e.continuous.measurable, ?_⟩
  change Measure.map e (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric) =
    (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric).restrict
      (Set.range e) at hmap
  rw [Set.range_eq_univ.mpr e.surjective, Measure.restrict_univ] at hmap
  exact hmap

end DifferentialGeometry.Hyperboloid

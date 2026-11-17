module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedralProfile
public import DifferentialGeometry.Topology.Morse.NormalForm.Local
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.SphericalProduct
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CI" => SpatialNeckCylinderModel
local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2
local notation "MM3" => DifferentialGeometry.Topology.Morse.MorseModel 3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
theorem exists_euclideanStructure_of_metricRm04At_eq_zero (g : SmoothRiemannianMetric (𝓡 3) M)
    (h0 : ∀ x, metricRm04At g x = 0) :
    ∃ G : GeometricStructure (𝓡 3) M, G.model = .euclidean := by
  have hc : HasConstantSectionalCurvature g 0 := by
    rw [hasConstantSectionalCurvature_iff]
    intro x X Y
    simp [metricRm04StandardAt_apply, h0 x]
  have hg := DifferentialGeometry.RiemannianMetricComplete.of_compact g
  exact ⟨⟨.euclidean, g, hg, hasThurstonAtlas_euclidean_of_hasConstantSectionalCurvature g hg hc,
    fun h => by cases h⟩, rfl⟩

def InteriorCopy (X : Type u) : Type u := X

end DifferentialGeometry.Geometry

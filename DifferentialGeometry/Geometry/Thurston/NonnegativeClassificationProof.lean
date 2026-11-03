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

theorem metricFiberCompatible_proj_of_deck_invariant {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M] [Riemannian.Topology.SemilocallySimplyConnectedSpace M]
    [Inhabited M] (g : SmoothRiemannianMetric I (UniversalCover M))
    (hinv : ∀ a : FundamentalGroup M (default : M),
      Diffeomorph.pullbackMetric g (deckDiffeo (I := I) a) = g) :
    metricFiberCompatible g UniversalCover.proj (proj_localDiffeo (I := I)) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (proj_eq_iff_smul y x).mp hxy.symm
  exact localPushInner_eq_of_fiber_preserving_isometry g UniversalCover.proj (proj_localDiffeo (I := I))
    (deckDiffeo (I := I) a) (funext fun _ => rfl) (hinv a) y

theorem proj_surjective_of_pathConnected {X : Type*} [TopologicalSpace X] [Inhabited X]
    [PathConnectedSpace X] : Function.Surjective (UniversalCover.proj : UniversalCover X → X) :=
  fun x => ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath default x)⟩, rfl⟩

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

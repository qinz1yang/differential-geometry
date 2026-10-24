import DifferentialGeometry.Geometry.Curvature.PositiveSectionalRicci
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Closure
import DifferentialGeometry.Geometry.Thurston.FlatPrime
import DifferentialGeometry.Geometry.Thurston.FoldDescent
import DifferentialGeometry.Geometry.Thurston.ModelAtlas.Descent
import DifferentialGeometry.Geometry.Thurston.NonnegativeGeometrizes
import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover

set_option autoImplicit false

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
    metricFiberCompatible g proj (proj_localDiffeo (I := I)) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := (proj_eq_iff_smul y x).mp hxy.symm
  exact localPushInner_eq_of_fiber_preserving_isometry g proj (proj_localDiffeo (I := I))
    (deckDiffeo (I := I) a) (funext fun _ => rfl) (hinv a) y

theorem proj_surjective_of_pathConnected {X : Type*} [TopologicalSpace X] [Inhabited X]
    [PathConnectedSpace X] : Function.Surjective (proj : UniversalCover X → X) :=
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

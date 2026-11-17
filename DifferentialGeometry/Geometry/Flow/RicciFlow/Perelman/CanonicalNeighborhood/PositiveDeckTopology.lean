module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
public import DifferentialGeometry.Topology.FundamentalGroup.RealProjective
public import DifferentialGeometry.Topology.Homotopy.ProjectiveSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Algebra.Group
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

def finiteFundamentalGroupForcesTrivial : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] (m₀ : M),
    Finite (FundamentalGroup M m₀) → Subsingleton (FundamentalGroup M m₀)

theorem finiteFundamentalGroupForcesTrivial_false :
    ¬ finiteFundamentalGroupForcesTrivial.{0} :=
  fun h => DifferentialGeometry.Topology.not_subsingleton_fundamentalGroup_realProjectiveThree
    (h RealProjectiveThree realProjectiveThreeBasepoint
      DifferentialGeometry.Topology.finite_fundamentalGroup_realProjectiveThree)

theorem exists_diffeomorph_sphereThree_of_subsingleton_deckGroup
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) [Subsingleton D.Γ]
    (e : Diffeomorph (𝓡 3) Manifold.ThreeSpaceModel D.Q M ∞) :
    Nonempty (Diffeomorph (𝓡 3) Manifold.ThreeSpaceModel (Sphere 3) M ∞) :=
  ⟨(RoundSphereQuotient.sphereDiffeomorphOfSubsingletonDeckGroup D).trans e⟩

end DifferentialGeometry.Geometry.Neck

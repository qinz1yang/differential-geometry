module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveSectionalLowerBound
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapGluing
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
public import DifferentialGeometry.Topology.FundamentalGroup.RealProjective
public import DifferentialGeometry.Topology.Homotopy.ProjectiveSpace
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Metric
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [NeZero n]

noncomputable def sphereDiffeomorphOfSubsingletonDeckGroup
    (D : RoundSphereQuotient E n) [Subsingleton D.Γ] :
    Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) D.Q ∞ :=
  (D.proj_isLocalDiffeomorph_of_subsingleton_deckGroup).diffeomorphOfBijective
    ⟨D.proj_injective_of_subsingleton_deckGroup, D.proj_surjective⟩

end DifferentialGeometry.Geometry.RoundSphereQuotient

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry (RealProjectiveThreeSpace)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def hasPositiveSecLowerBound (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (U : Set M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ SecLower g c U

omit [SigmaCompactSpace M] in
theorem hasPositiveSecLowerBound_iff_le_leastCurvatureOperatorEigenvalueAt
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (hdim : Module.finrank ℝ ThreeSpace = 3) (U : Set M) :
    hasPositiveSecLowerBound g U ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, c ≤
      leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x
        (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M) g x) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun x hx =>
      (secLower_iff_le_leastCurvatureOperatorEigenvalueAt g hdim c U).mp h x hx⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (secLower_iff_le_leastCurvatureOperatorEigenvalueAt g hdim c U).mpr h⟩

theorem hasPositiveSecLowerBound_roundMetricSphereThree :
    hasPositiveSecLowerBound (M := Sphere 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) Set.univ :=
  ⟨1, one_pos, Neck.secLower_roundMetricSphereThree⟩

noncomputable def positiveComponentOfRoundSphereQuotient
    (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) [Subsingleton D.Γ]
    (e : Diffeomorph (𝓡 3) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D.Q M ∞) :
    Neck.PositiveComponent (M := M) Set.univ :=
  Geometry.Neck.PositiveComponent.sphere
    ((D.sphereDiffeomorphOfSubsingletonDeckGroup).trans e).toPartialDiffeomorph
      (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

theorem nonempty_positiveComponent_realProjectiveThree :
    Nonempty (Neck.PositiveComponent (M := RealProjectiveThreeSpace) Set.univ) :=
  ⟨Neck.positiveComponentOfDiffeomorphProjective RealProjectiveThreeSpace
    DifferentialGeometry.Topology.ThreeManifold.realProjectiveThreePresentation (Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel RealProjectiveThreeSpace ∞)⟩

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem nonempty_positiveComponent_of_sphericalSpaceFormQuotientModel
    (P : SphericalSpaceFormQuotientModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) [Subsingleton P.quotient.Γ] :
    Nonempty (Neck.PositiveComponent (M := M) Set.univ) :=
  ⟨positiveComponentOfRoundSphereQuotient P.quotient P.equiv.symm⟩

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.nonempty_canonicalAlternative_positive_of_diffeomorph_sphereThree
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    {eps C c : ℝ} {x : M} {t : ℝ}
    (hwhole : Set.univ = connectedComponent x)
    (e : Diffeomorph (𝓡 3) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Sphere 3) M ∞)
    (hQ : 0 < S.scalar t x) (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ Set.univ, c ≤ leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.scalar t x) hQ (S.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
        (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.scalar t x) hQ (S.metric t)) y)) :
    Nonempty (CanonicalAlternative S D eps C x t Set.univ) :=
  canonicalAlternative_positive_of_scaleInvariant_lower_bound S hwhole
    (Neck.positiveComponentOfDiffeomorphSphereThree e) hQ hc h

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

end
end

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Homotopy.LoopModel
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
    (e : Diffeomorph (𝓡 3) ThreeManifold.CapCore.ThreeSpaceModel D.Q M ∞) :
    Nonempty (Diffeomorph (𝓡 3) ThreeManifold.CapCore.ThreeSpaceModel (Sphere 3) M ∞) :=
  ⟨(RoundSphereQuotient.sphereDiffeomorphOfSubsingletonDeckGroup D).trans e⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

end
end

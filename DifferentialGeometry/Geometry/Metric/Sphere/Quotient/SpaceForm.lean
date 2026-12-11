module

public import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
public import DifferentialGeometry.Topology.ThreeManifold.Closed
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

structure SphericalSpaceFormQuotientModel
    (I : ModelWithCorners ℝ E H) (N : Type u)
    [TopologicalSpace N] [ChartedSpace H N] : Type _ where
  quotient : RoundSphereQuotient.{0, u} (EuclideanSpace ℝ (Fin 4)) 3
  equiv : N ≃ₘ⟮I, 𝓡 3⟯ quotient.Q

def isSphericalSpaceForm : Prop :=
  Nonempty (SphericalSpaceFormQuotientModel I M)

section ExistsDiffeomorph

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.Manifold

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]

theorem exists_diffeomorph_sphereThree_of_sphericalSpaceFormQuotientModel
    (P : SphericalSpaceFormQuotientModel CapCore.ThreeSpaceModel N)
    [Subsingleton P.quotient.Γ] :
    Nonempty (Diffeomorph (𝓡 3) CapCore.ThreeSpaceModel (Sphere 3) N ∞) :=
  ⟨((P.quotient.proj_isLocalDiffeomorph_of_subsingleton_deckGroup).diffeomorphOfBijective
      ⟨P.quotient.proj_injective_of_subsingleton_deckGroup, P.quotient.proj_surjective⟩).trans
    P.equiv.symm⟩

end ExistsDiffeomorph

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem constant_positive_sectional_curvature_implies_spherical_space_form
    (hM : isClosedThreeManifold (I := I) (M := M))
    (hconst : admitsConstantPositiveSectionalCurvature (I := I) (M := M)) :
    isSphericalSpaceForm (I := I) (M := M) := by
  obtain ⟨hcompact, hconn, hbdry, hdim⟩ := hM
  obtain ⟨g, c, hc, hsec⟩ := hconst
  let model :=
    roundThreeSphereQuotientOfConstantPositiveSectionalCurvature
      (I := I) (M := M) hcompact hconn hbdry hdim g c hc hsec
  exact ⟨⟨model.1, model.2⟩⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem spherical_space_form_admits_constant_positive_sectional_curvature
    (model : isSphericalSpaceForm (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  obtain ⟨S⟩ := model
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [finrank_euclideanSpace_fin]; infer_instance
  obtain ⟨c, hc, hsec⟩ := S.quotient.gQuot_constPosSec
  refine ⟨DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross S.quotient.gQuot S.equiv, c, hc, fun x X Y => ?_⟩
  rw [metricRm04Standard_pullbackCross S.quotient.gQuot S.equiv x X Y Y X, hsec,
    ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner S.quotient.gQuot S.equiv x X X,
    ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner S.quotient.gQuot S.equiv x Y Y,
    ← DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner S.quotient.gQuot S.equiv x X Y]

omit [NeZero (Module.finrank ℝ E)] in
theorem constant_positive_sectional_curvature_iff_spherical_space_form
    (hM : isClosedThreeManifold (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) ↔
      isSphericalSpaceForm (I := I) (M := M) := by
  let : I.Boundaryless := hM.2.2.1
  constructor
  · exact constant_positive_sectional_curvature_implies_spherical_space_form
      (I := I) (M := M) hM
  · exact spherical_space_form_admits_constant_positive_sectional_curvature
      (I := I) (M := M)

namespace Metric.Sphere.Quotient

open DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_subsingleton_deckGroup_iff_exists_injective_proj :
    (∃ P : SphericalSpaceFormQuotientModel CapCore.ThreeSpaceModel M, Subsingleton P.quotient.Γ) ↔
      (∃ P : SphericalSpaceFormQuotientModel CapCore.ThreeSpaceModel M, Function.Injective P.quotient.proj) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, (RoundSphereQuotient.subsingleton_deckGroup_iff_injective_proj P.quotient).mp hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, (RoundSphereQuotient.subsingleton_deckGroup_iff_injective_proj P.quotient).mpr hP⟩

theorem subsingleton_deckGroup_of_subsingleton_fundamentalGroup
    (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) (x₀ : D.Q)
    (h : Subsingleton (FundamentalGroup D.Q x₀)) : Subsingleton D.Γ :=
  (RoundSphereQuotient.subsingleton_deckGroup_iff_subsingleton_fundamentalGroup
    D x₀ (by norm_num)).mpr h

theorem not_subsingleton_fundamentalGroup_of_not_subsingleton_deckGroup
    (D : RoundSphereQuotient (EuclideanSpace ℝ (Fin 4)) 3) (x₀ : D.Q)
    (h : ¬ Subsingleton D.Γ) : ¬ Subsingleton (FundamentalGroup D.Q x₀) :=
  fun h' => h (subsingleton_deckGroup_of_subsingleton_fundamentalGroup D x₀ h')

end Metric.Sphere.Quotient

end DifferentialGeometry.Geometry

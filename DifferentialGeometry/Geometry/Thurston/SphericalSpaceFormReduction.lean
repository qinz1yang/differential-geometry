module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismConjugateRaw
public import DifferentialGeometry.Geometry.Thurston.SphericalStructureStandard
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.ClosedModel
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry
  (exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature)
open scoped Manifold ContDiff

attribute [local instance] uliftChartedSpace isManifold_ulift

universe u

namespace DifferentialGeometry.Geometry.SphericalSpaceFormReduction

theorem exists_sphericalSpaceForm_diffeomorph_of_sphericalStructure
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : GeometricStructure W.model W.Carrier) (hG : G.model = .spherical) :
    ∃ H : SphericalSpaceFormGroup,
      Nonempty (W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ H.manifold.Carrier) := by
  obtain ⟨Q, e, -⟩ := ThreeManifold.exists_closedModel_of_boundary_eq_empty W hboundary
  let S := G.pullback e.symm
  have hA : HasThurstonAtlas S.metric .spherical := (show S.model = .spherical from hG) ▸ S.atlas
  obtain ⟨H, ⟨f⟩⟩ :=
    exists_orientedDiffeomorph_sphericalSpaceForm_of_constantPositiveSectionalCurvature
      Q S.metric (constantPositiveSectionalCurvatureMetric_of_hasThurstonAtlas_spherical hA)
  exact ⟨H, ⟨e.trans f.1⟩⟩

theorem nonempty_rawGraphPresentation_spaceForm_known (H : SphericalSpaceFormGroup)
    (hH : IsCyclic H.group ∨ ∃ (n : ℕ) (_ : NeZero n)
      (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      H = conjSphericalSpaceFormGroup (QuaternionPrism.spaceForm n) φ) :
    Nonempty (RawGraphPresentation (NoCuts.carrier H.manifold.ulift.{0, u})) := by
  rcases hH with hcyc | ⟨n, hn, φ, rfl⟩
  · exact rawGraphPresentation_of_sphericalSpaceForm_cyclic H
  · exact QuaternionPrismConjugateRaw.nonempty_rawGraphPresentation_conjugatePrism n φ

theorem nonempty_rawGraphPresentation_of_diffeomorph_spaceForm_known
    (W : CompactCarrier.{u}) (H : SphericalSpaceFormGroup)
    (hH : IsCyclic H.group ∨ ∃ (n : ℕ) (_ : NeZero n)
      (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      H = conjSphericalSpaceFormGroup (QuaternionPrism.spaceForm n) φ)
    (e : W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ H.manifold.Carrier) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨R⟩ := nonempty_rawGraphPresentation_spaceForm_known.{u} H hH
  have : PreconnectedSpace (NoCuts.carrier H.manifold.ulift.{0, u}).Carrier :=
    inferInstanceAs (PreconnectedSpace H.manifold.ulift.{0, u}.Carrier)
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph R
    ((uliftDiffeomorph.{0, u} (𝓡 3) H.manifold.Carrier).symm.trans e.symm)

end DifferentialGeometry.Geometry.SphericalSpaceFormReduction

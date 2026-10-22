import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereJointCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem connectedSpace_sphereW_E2E : ConnectedSpace sphereW.Carrier :=
  inferInstance

theorem sphere_fc42_E2E :
    Nonempty (RawGraphPresentation sphereW) ∨
      (sphereW.model.boundary sphereW.Carrier = ∅ ∧
        ∃ g' : SmoothRiemannianMetric sphereW.model sphereW.Carrier,
          DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0) :=
  exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct sphereW
    sphereJointCertificate sphereJointCertificate_rimProduct

theorem sphereStrongCertificate_raw_or_aux_nonneg_E2E :
    Nonempty (RawGraphPresentation sphereW) ∨
      (sphereW.model.boundary sphereW.Carrier = ∅ ∧
        ∃ g' : SmoothRiemannianMetric sphereW.model sphereW.Carrier,
          DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0) :=
  StrongCertificate.raw_or_aux_nonneg sphereW sphereStrongCertificate

theorem sphereStrongCertificate_vertex_ne_closedZero_E2E
    (k : Fin sphereStrongCertificate.1.vertexCount) (C : ClosedZeroPiece sphereW) :
    sphereStrongCertificate.1.vertex k ≠ .closedZero C := by
  intro h
  change Fin 3 at k
  fin_cases k <;> cases h

theorem sphereStrongCertificate_not_slimOverCircle_E2E :
    ¬ ∃ (k : Fin sphereStrongCertificate.1.vertexCount) (P : PieceEmbedding sphereW)
      (p : P.Piece → Circle) (hp : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ p)
      (hsub : ∀ q, Surjective (mfderiv (𝓡∂ 3) (𝓡 1) p q))
      (fib : SlimFibre P p) (hcl : (𝓡∂ 3).boundary P.Piece = ∅),
      sphereStrongCertificate.1.vertex k = .slim P (.overCircle p hp hsub fib hcl) := by
  rintro ⟨k, P, p, hp, hsub, fib, hcl, h⟩
  change Fin 3 at k
  fin_cases k <;> cases h

theorem sphereStrongCertificate_sphereMeasure_pos_E2E :
    0 < sphereStrongCertificate.1.sphereMeasure := by
  change 0 < 1 + _
  omega

theorem sphereStrongCertificate_raw_E2E : Nonempty (RawGraphPresentation sphereW) :=
  nonempty_rawGraphPresentation_of_rimProduct_of_steps
    exists_solidTorus_of_ballHandleCycle_of_rimProduct
    DecompositionCertificate.exists_sphereRecursionStep
    DecompositionCertificate.exists_internalSphereCut_puncturedRP3
    DecompositionCertificate.exists_internalSphereCut_sphereInterval
    exists_rawGraphPresentation_of_sphereCut_separating
    (fun W _ => exists_rawGraphPresentation_of_sphereCut_nonseparating W) sphereW
    sphereStrongCertificate.1 sphereStrongCertificate_vertex_ne_closedZero_E2E
    sphereStrongCertificate.2

theorem sphereStrongCertificate_fc42_route_E2E :
    (¬ ∃ k C, sphereStrongCertificate.1.vertex k = .closedZero C) ∧
      0 < sphereStrongCertificate.1.sphereMeasure ∧ Nonempty (RawGraphPresentation sphereW) :=
  ⟨fun ⟨k, C, h⟩ => sphereStrongCertificate_vertex_ne_closedZero_E2E k C h,
    sphereStrongCertificate_sphereMeasure_pos_E2E, sphereStrongCertificate_raw_E2E⟩

theorem sphere_raw_or_closedGeometric_E2E :
    Nonempty (RawGraphPresentation sphereW) ∨
      (sphereW.model.boundary sphereW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure sphereW.model sphereW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  DifferentialGeometry.Geometry.Collapse.raw_or_closedGeometric_of_raw_or_aux_nonneg sphereW
    sphereStrongCertificate_raw_or_aux_nonneg_E2E

theorem sphere_geometrizes_E2E : Geometrizes standardThreeSphereLift.{0} := by
  obtain ⟨G⟩ := sphereStrongCertificate_raw_E2E
  exact geometrizes_of_rawGraphPresentation standardThreeSphereLift.{0} G

theorem sphere_raw_clifford_E2E : Nonempty (RawGraphPresentation sphereW) :=
  ⟨standardThreeSphereLiftRawGraphPresentation.{0}⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

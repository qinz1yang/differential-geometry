module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Cycle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSphereCutProjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelNonsepApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelSepApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationOfRimProduct

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

theorem exists_sphereStep [ConnectedSpace W.Carrier] (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hμ : 0 < D.sphereMeasure) :
    ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
      Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
      ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
          (X.componentTori DQ i),
        D'.sphereMeasure < D.sphereMeasure ∧ (∀ k C, D'.vertex k ≠ .closedZero C) ∧
        (D.RimProduct → D'.RimProduct) :=
  D.exists_sphereStep_of_steps hμ (D.exists_sphereRecursionStep hnz)
    (fun hσ _ hk _ _ _ _ _ hv => D.exists_internalSphereCut_puncturedRP3 hnz hσ hk hv)
    (fun hσ _ hk _ _ hv => D.exists_internalSphereCut_sphereInterval hnz hσ hk hv)

end DecompositionCertificate

theorem exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (D : DecompositionCertificate W E) (hprod : D.RimProduct) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0) :=
  exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct_of_steps
    exists_solidTorus_of_ballHandleCycle_of_rimProduct
    DecompositionCertificate.exists_sphereRecursionStep
    DecompositionCertificate.exists_internalSphereCut_puncturedRP3
    DecompositionCertificate.exists_internalSphereCut_sphereInterval
    exists_rawGraphPresentation_of_sphereCut_separating
    (fun W _ => exists_rawGraphPresentation_of_sphereCut_nonseparating W) W D hprod

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

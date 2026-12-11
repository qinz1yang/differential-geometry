module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecCircle

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem CircleRegion.exists_restrictBase {W : CompactCarrier.{u}} (R : CircleRegion W)
    (O : TopologicalSpace.Opens R.Base) (hcorner : R.cornerBase ⊆ O)
    (hround : {b | R.rounding b ≤ 0} ⊆ O) (hchart : ∀ k, (R.cornerChart k).target ⊆ O) :
    ∃ R' : CircleRegion W, R'.region = R.region ∧ R'.rounded = R.rounded ∧
      (R'.domain : Set W.Carrier) = Subtype.val '' (R.proj ⁻¹' (O : Set R.Base)) :=
  ⟨R.restrictBase O hcorner hround hchart, R.region_restrictBase hcorner hround hchart,
    R.rounded_restrictBase hcorner hround hchart, R.restrictBase_domain hcorner hround hchart⟩

theorem DecompositionCertificate.exists_liftedCircleRegion {W : CompactCarrier.{u}} {n : ℕ}
    {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E) (c : Fin D.sphereSeamCount)
    (X : SphereCutCapped W (D.sphereSeam c) E) :
    ∃ R' : CircleRegion X.Q, R'.region = X.transport '' D.circ.region ∧
      R'.rounded = X.transport '' D.circ.rounded :=
  ⟨D.liftCircleRegion c X, D.region_liftCircleRegion c X, D.rounded_liftCircleRegion c X⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

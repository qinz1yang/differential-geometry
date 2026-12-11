module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Counts

attribute [local instance] uliftChartedSpace isManifold_ulift

theorem exists_rawGraphPresentation_counts_of_sphereTwoTimesCircle_diffeomorph
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (e : W.Carrier ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 0 := by
  let C := Geometrization.carrier sphereTwoTimesCircleLift.ulift.{0, u}
  let d : C.Carrier ≃ₘ⟮C.model, W.model⟯ W.Carrier :=
    (sphereTwoTimesCircleUliftProduct.{u}.trans
      ((uliftDiffeomorph (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
        sphereOneDiffeomorphCircle.symm)).trans e.symm
  have : PreconnectedSpace C.Carrier :=
    (d.toHomeomorph.connectedSpace_iff.mpr inferInstance).toPreconnectedSpace
  obtain ⟨G, h, hc, hp, -⟩ :=
    Geometrization.exists_rawGraphPresentation_of_carrierDiffeomorph sphereTwoTimesCircleUliftRawGraphPresentation.{u} d
  exact ⟨G, hc, hp, h⟩

end Counts

theorem exists_rawGraphPresentation_of_sphereBundle (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier] (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (f : ClosureSphere.{u} → W.Carrier) (hf : IsSmoothEmbedding (𝓡 2) W.model ∞ f)
    (hr : range f = p ⁻¹' {1}) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 0 := by
  obtain ⟨e⟩ := exists_sphereTwoTimesCircle_of_sphereBundle W hW p hp hsub f hf hr
  exact exists_rawGraphPresentation_counts_of_sphereTwoTimesCircle_diffeomorph W e

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereBundleApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusBundleRaw

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_and_torusPresentation_of_torusBundle (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier] (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (f : Torus → W.Carrier) (hf : IsSmoothEmbedding torusModel W.model ∞ f)
    (hr : range f = p ⁻¹' {1}) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∧ ∃ T : TorusPresentation W,
      T.components.count = 1 ∧ T.pairing.count = 1 ∧ T.externalCount = 0 ∧
      (∀ c, T.leftPiece c = T.rightPiece c) ∧
      ∀ i, Nonempty ((T.Component i).Carrier ≃ₘ⟮(T.Component i).model,
        annulusCircleCarrier.{u}.model⟯ annulusCircleCarrier.{u}.Carrier) := by
  obtain ⟨D, h1, hs, hself, he⟩ := exists_selfSeam_cutData_of_torusBundle W hW p hp hsub f hf hr
  exact exists_rawGraphPresentation_of_selfSeam_torusProduct D h1 hs hself he

theorem exists_rawGraphPresentation_of_circleBundle (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier] (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (hfibre : (∃ f : Torus → W.Carrier, IsSmoothEmbedding torusModel W.model ∞ f ∧
        range f = p ⁻¹' {1}) ∨
      ∃ f : ClosureSphere.{u} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ f ∧
        range f = p ⁻¹' {1}) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  rcases hfibre with ⟨f, hf, hr⟩ | ⟨f, hf, hr⟩
  · exact exists_rawGraphPresentation_of_torusBundle W hW p hp hsub f hf hr
  · obtain ⟨G, -⟩ := exists_rawGraphPresentation_of_sphereBundle W hW p hp hsub f hf hr
    exact ⟨G⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

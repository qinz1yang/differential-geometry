module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutRawApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusBundleCut

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_of_torusBundle (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (f : Torus → W.Carrier) (hf : IsSmoothEmbedding torusModel W.model ∞ f)
    (hr : range f = p ⁻¹' {1}) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨D, h1, hs, hself, he⟩ := exists_selfSeam_cutData_of_torusBundle W hW p hp hsub f hf hr
  exact (exists_rawGraphPresentation_of_selfSeam_torusProduct D h1 hs hself he).1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

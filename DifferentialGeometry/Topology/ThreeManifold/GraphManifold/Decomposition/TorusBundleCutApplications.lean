module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusBundleCut
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CutSystem
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionApplications
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_torusPresentation_of_torusBundle (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (f : Torus → W.Carrier) (hf : IsSmoothEmbedding torusModel W.model ∞ f)
    (hr : range f = p ⁻¹' {1}) :
    ∃ T : TorusPresentation W, T.components.count = 1 ∧ T.pairing.count = 1 ∧
      T.externalCount = 0 ∧ ∀ c, T.leftPiece c = T.rightPiece c := by
  obtain ⟨D, h1, hs, hself, -⟩ := exists_selfSeam_cutData_of_torusBundle W hW p hp hsub f hf hr
  obtain ⟨T, hc, hpc, he, hlr, -⟩ := exists_torusPresentation_of_selfSeam_cutData D h1 hs hself
  exact ⟨T, hc, hpc, he, hlr⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

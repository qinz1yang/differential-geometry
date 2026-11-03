module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimAxialCoordinate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Edges

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}}

theorem EdgeComponentModels.exists_intervalBase_twoSidedCoordinate {P : EdgeBundle W}
    (M : EdgeComponentModels P) (i : Fin M.intervalCount) :
    ∃ (V : Set P.Base) (φ : P.Base → ℝ) (ε : ℝ), IsOpen V ∧ 0 < ε ∧
      range (M.intervalBase i) ⊆ V ∧ ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ V ∧
      (∀ t, φ (M.intervalBase i t) = t) ∧ InjOn φ V ∧
      (∀ c ∈ V, Surjective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c)) ∧
      φ '' V = Ioo (-ε) (1 + ε) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo (-ε) (1 + ε) → IsCompact (V ∩ φ ⁻¹' K) :=
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.exists_axialCoordinate (M.intervalBase i) (M.intervalBase_embedding i).contMDiff
    (M.intervalBase_embedding i).isEmbedding.injective
    (fun t => (M.intervalBase_embedding i).isImmersion.mfderiv_injective (by simp) t)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

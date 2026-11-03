module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleBundleTrivialization
public import DifferentialGeometry.Geometry.Bundle.SmoothSubmersionTrivialization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem exists_stageTrivialization_of_chart {W : CompactCarrier.{u}} (Q : SmoothSubmersion W 2)
    (σ' : ℝ² → Q.Base) (φ : ℝ² × Circle → W.Carrier) (hσinj : Injective σ')
    (hφ : IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) W.model ∞ φ)
    (hmem : ∀ x z, φ (x, z) ∈ Q.parent)
    (hproj : ∀ x z (h : φ (x, z) ∈ Q.parent), Q.proj ⟨φ (x, z), h⟩ = σ' x)
    (hrange : ∀ (p : W.Carrier) (hp : p ∈ Q.parent), Q.proj ⟨p, hp⟩ ∈ range σ' →
      p ∈ range φ) :
    ∃ N : TopologicalSpace.Opens Q.Base, (N : Set Q.Base) = range σ' ∧
      ∃ T : (TopologicalSpace.Opens.comap Q.proj N)
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (N × Circle), ∀ x, ((T x).1).val = Q.proj x.val := by
  classical
  let φ' : ℝ² × Circle → Q.parent := fun p => ⟨φ p, hmem p.1 p.2⟩
  have hφ' : IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) W.model ∞ φ' :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen _ _ Q.parent φ' hφ
  have hproj' : ∀ x z, Q.proj (φ' (x, z)) = σ' x :=
    fun x z => hproj x z (hmem x z)
  have hrange' : Q.proj ⁻¹' (Set.range σ') = Set.range φ' := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq⟩ := hrange p.val p.2 hp
      exact ⟨q, Subtype.ext hq⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, (hproj' q.1 q.2).symm⟩
  obtain ⟨N, hN, ⟨Ψ, hΨ⟩, T, hT⟩ :=
    DifferentialGeometry.exists_smoothTrivialization_of_prodChart
      (U := ℝ²) (F := Circle) (B := Q.Base) (E := Q.parent)
      (IU := 𝓡 2) (IF := 𝓡 1) (IB := W.model) (JB := 𝓡 2)
      Q.proj Q.proj_smooth Q.proj_submersion φ' hφ' σ' hσinj hproj' hrange' rfl (by simp)
  exact ⟨N, hN, T, hT⟩

theorem exists_circleCutTriv_of_charts {W : CompactCarrier.{u}} (Q : SmoothSubmersion W 2)
    (htriv : ∀ b : Q.Base, ∃ N : TopologicalSpace.Opens Q.Base, b ∈ N ∧
      ∃ T : (TopologicalSpace.Opens.comap Q.proj N)
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (N × Circle), ∀ x, ((T x).1).val = Q.proj x.val)
    (V : TopologicalSpace.Opens Q.Base) :
    ∃ nb : V → TopologicalSpace.Opens V, (∀ c, c ∈ nb c) ∧
      ∃ tr : ∀ c, (TopologicalSpace.Opens.comap (Q.restrictProj V) (nb c))
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (nb c × Circle),
        ∀ c x, ((tr c x).1).val = Q.restrictProj V x.val := by
  choose N hN T hT using htriv
  let R : CircleBundle W :=
    { Base := Q.Base
      domain := Q.parent
      domain_interior := Q.parent_interior
      proj := Q.proj
      proj_smooth := Q.proj_smooth
      proj_submersion := Q.proj_submersion
      neighborhood := N
      mem_neighborhood := hN
      trivialization := T
      projection_trivialization := hT
      cbase := ∅
      cbase_compact := isCompact_empty }
  exact ⟨R.stageNeighborhood V, R.mem_stageNeighborhood V,
    R.stageTrivialization V, R.stageProjection_trivialization V⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

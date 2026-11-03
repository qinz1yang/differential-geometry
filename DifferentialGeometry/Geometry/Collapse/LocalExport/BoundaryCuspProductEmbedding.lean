module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreOnChain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPiece

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem product_embedding_of_same_product {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hE : ∀ i : Fin S.boundaryCollar.cusp.count,
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ S.boundaryCollar.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ S.boundaryCollar.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier))) :
    ∀ i : Fin S.boundaryCollar.cusp.count, ∃ Φ : Torus × Icc (0 : ℝ) 1 → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧
        range Φ = C.toChain.cuspCore i ∧
        (range fun t => Φ (t, iccEnd false)) = S.boundaryCollar.cusp.component i ∧
        (range fun t => Φ (t, iccEnd true)) = C.toChain.cuspFront i := by
  intro i
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i
  have hX : IsCompact (C.toChain.cuspCore i) := hcomp.compact_core
  obtain ⟨cs, hman, hval, hbd, D, h0, h1, hemb⟩ := hE i
  let _ := cs
  have hcompSub : S.boundaryCollar.cusp.component i ⊆ C.toChain.cuspCore i := by
    intro x hx
    rw [← hcomp.boundary_label] at hx
    exact hx.1
  have hfrontSub : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hX.isClosed.frontier_subset
    have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
      hcomp.relative_frontier_eq
    rw [hf] at h
    exact h
  refine ⟨fun p => (D p : W.Carrier), hemb, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (D p).2
    · intro hx
      obtain ⟨p, hp⟩ := D.surjective ⟨x, hx⟩
      exact ⟨p, congrArg Subtype.val hp⟩
  · exact range_end_of_product D _ hcompSub (fun p => by rw [h0 p, iccEnd_false_val])
  · exact range_end_of_product D _ hfrontSub (fun p => by rw [h1 p, iccEnd_true_val])

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

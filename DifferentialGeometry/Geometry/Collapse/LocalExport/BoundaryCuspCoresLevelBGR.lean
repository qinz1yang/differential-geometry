import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreProductEmbeddingLevelOCX
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreProductEmbeddingOCX
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFnDataBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPiecesChainApplicationsBGR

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
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspPieceLevel_of_same_product {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.packet.cusp.count)
    (hE : ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ S.packet.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ S.packet.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier)) ∧
        ∃ a : ℝ, a < 40 ∧ ∀ p, S.packet.toBoundaryCollarPacket.coreLevel i
          (chainBoundaryU C.toChain.E i) (D p : W.Carrier) = a + (40 - a) * (p.2 : ℝ)) :
    ∃ (P : PieceEmbedding W)
      (prod : (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece),
      range P.map = C.toChain.cuspCore i ∧
      (range fun t : Torus => P.map (prod (t, iccEnd false))) = S.packet.cusp.component i ∧
      (range fun t : Torus => P.map (prod (t, iccEnd true))) = C.toChain.cuspFront i ∧
      (∃ a : ℝ, a < 40 ∧ ∀ p, S.packet.toBoundaryCollarPacket.coreLevel i
        (chainBoundaryU C.toChain.E i) (P.map (prod p)) = a + (40 - a) * (p.2 : ℝ)) ∧
      ∃ F0 F1 : ModelBoundaryFace P,
        F1.1 = range (fun t : Torus => prod (t, iccEnd true)) ∧
        F0.1 = range (fun t : Torus => prod (t, iccEnd false)) ∧
        ∀ F : ModelBoundaryFace P, F = F1 ∨ F = F0 := by
  obtain ⟨cs, hman, hval, hbd, D, h0, h1, hemb, a, ha, hlev⟩ := hE
  let _ := cs
  have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i
  have hX : IsCompact (C.toChain.cuspCore i) := hcomp.compact_core
  obtain ⟨F0, F1, hF1, hF0, hall⟩ := exists_modelFaces_of_product hX D hval hemb hbd h0 h1
  have hcompSub : S.packet.cusp.component i ⊆ C.toChain.cuspCore i := by
    intro x hx
    rw [← hcomp.boundary_label] at hx
    exact hx.1
  have hfrontSub : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hX.isClosed.frontier_subset
    have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
      hcomp.relative_frontier_eq
    rw [hf] at h
    exact h
  refine ⟨pieceOfProduct hX D hval hemb, D, ?_, ?_, ?_, ⟨a, ha, fun p => hlev p⟩, F0, F1, hF1,
    hF0, hall⟩
  · exact Subtype.range_coe
  · exact range_end_of_product D _ hcompSub (fun p => by rw [h0 p, iccEnd_false_val])
  · exact range_end_of_product D _ hfrontSub (fun p => by rw [h1 p, iccEnd_true_val])

theorem cuspCoresDataLevel_of_same_product {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hE : ∀ i : Fin S.packet.cusp.count,
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ S.packet.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ S.packet.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier)) ∧
        ∃ a : ℝ, a < 40 ∧ ∀ p, S.packet.toBoundaryCollarPacket.coreLevel i
          (chainBoundaryU C.toChain.E i) (D p : W.Carrier) = a + (40 - a) * (p.2 : ℝ)) :
    ∃ (piece : Fin S.packet.cusp.count → PieceEmbedding W)
      (product : ∀ i, (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ (piece i).Piece),
      (∀ i, range (piece i).map = C.toChain.cuspCore i) ∧
      (∀ i, (range fun t : Torus => (piece i).map (product i (t, iccEnd false))) =
        S.packet.cusp.component i) ∧
      (∀ i, (range fun t : Torus => (piece i).map (product i (t, iccEnd true))) =
        C.toChain.cuspFront i) ∧
      (∀ i, ∃ a : ℝ, a < 40 ∧ ∀ p, S.packet.toBoundaryCollarPacket.coreLevel i
        (chainBoundaryU C.toChain.E i) ((piece i).map (product i p)) =
          a + (40 - a) * (p.2 : ℝ)) ∧
      (Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map)) ∧
      ∀ Et : BoundaryTori W S.packet.cusp.count,
        (∀ i t, (piece i).map (product i (t, iccEnd false)) = Et.torusMap i t) →
        (∀ i, (Et.collar i).target ⊆ range (piece i).map) →
        (∀ i, Disjoint (closure (Et.collar i).target)
          (range fun t : Torus => (piece i).map (product i (t, iccEnd true)))) →
        Nonempty (CuspCores W Et) := by
  have hpt := fun i => C.cuspPieceLevel_of_same_product hrd hrd4 hrdc hprem hθ i (hE i)
  choose piece product hrange hend0 hend1 hlev hfaces using hpt
  choose F0 F1 hF1 hF0 hFall using hfaces
  have hfn := fun i => C.cuspFnData hrd hrd4 hrdc hprem hθ i
  choose near fn hnear hsm hreg hfront hcore using hfn
  have hspec := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
  have hdisj : Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map) :=
    fun i j hij => by
      change Disjoint (range (piece i).map) (range (piece j).map)
      rw [hrange, hrange]
      exact hspec.pairwise_disjoint i j hij
  refine ⟨piece, product, hrange, hend0, hend1, hlev, hdisj, ?_⟩
  intro Et hext hown hclos
  refine ⟨{ ports := ?_
            piece := piece
            product := product
            external_end := hext
            collar_owned := hown
            collar_closure_off := hclos
            disjoint := hdisj
            cuspFn := fn
            near := near
            near_interior := hnear
            fn_smooth := hsm
            fn_regular := hreg
            internal_eq := fun i => by rw [hend1 i]; exact hfront i
            near_eq := fun i => by rw [hrange i]; exact hcore i
            internalModelFace := F1
            internalModelFace_eq := hF1
            externalModelFace := F0
            externalModelFace_eq := hF0
            modelFace_cases := hFall }⟩
  rw [← S.packet.cusp.covers]
  ext x
  simp only [BoundaryTori.image, mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    rw [← hend0 i] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨i, t, (hext i t).symm⟩
  · rintro ⟨i, t, ht⟩
    refine ⟨i, ?_⟩
    rw [← hend0 i, ← ht]
    exact ⟨t, hext i t⟩

theorem cuspCoresDataLevel {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ (piece : Fin S.packet.cusp.count → PieceEmbedding W)
      (product : ∀ i, (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ (piece i).Piece),
      (∀ i, range (piece i).map = C.toChain.cuspCore i) ∧
      (∀ i, (range fun t : Torus => (piece i).map (product i (t, iccEnd false))) =
        S.packet.cusp.component i) ∧
      (∀ i, (range fun t : Torus => (piece i).map (product i (t, iccEnd true))) =
        C.toChain.cuspFront i) ∧
      (∀ i, ∃ a : ℝ, a < 40 ∧ ∀ p, S.packet.toBoundaryCollarPacket.coreLevel i
        (chainBoundaryU C.toChain.E i) ((piece i).map (product i p)) =
          a + (40 - a) * (p.2 : ℝ)) ∧
      (Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map)) ∧
      ∀ Et : BoundaryTori W S.packet.cusp.count,
        (∀ i t, (piece i).map (product i (t, iccEnd false)) = Et.torusMap i t) →
        (∀ i, (Et.collar i).target ⊆ range (piece i).map) →
        (∀ i, Disjoint (closure (Et.collar i).target)
          (range fun t : Torus => (piece i).map (product i (t, iccEnd true)))) →
        Nonempty (CuspCores W Et) :=
  C.cuspCoresDataLevel_of_same_product hrd hrd4 hrdc hprem hθ
    (C.labelled_product_embedding_level_on_chain hrd hrd4 hrdc hprem hθ)

theorem product_embedding_frozen {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.packet.cusp.count, ∃ Φ : Torus × Icc (0 : ℝ) 1 → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧
        range Φ = C.toChain.cuspCore i ∧
        (range fun t => Φ (t, iccEnd false)) = S.packet.cusp.component i ∧
        (range fun t => Φ (t, iccEnd true)) = C.toChain.cuspFront i :=
  C.product_embedding_of_same_product hrd hrd4 hrdc hprem hθ
    (C.labelled_product_embedding_on_chain hrd hrd4 hrdc hprem hθ)

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse

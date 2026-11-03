module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageProjectionExistence
public import DifferentialGeometry.Topology.Manifold.SmoothChartBaseManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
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

theorem chartPiece_univ :
    ∃ (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (O' : Set (EuclideanSpace ℝ (Fin 2))), ContDiff ℝ ∞ κ ∧ IsOpen O' ∧
      (id (0 : EuclideanSpace ℝ (Fin 2))) ∈ O' ∧ ContDiffOn ℝ ∞ φ (ball 0 1) ∧
      (∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, φ b ∈ (univ : Set _) ∩ O' ∧ κ (φ b) = b) ∧
      ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ∩ O', κ y ∈ ball (0 : EuclideanSpace ℝ
          (Fin 2)) 1 ∧
        φ (κ y) = y :=
  DifferentialGeometry.Topology.Manifold.exists_chartPiece_of_embedding (B := univ) (O := univ)
    (σ := id) contDiff_id IsEmbedding.id
    (by rw [fderiv_id]; exact fun _ _ h => h) isOpen_univ (by simp)

theorem chartedBase_univ :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥(univ : Set (EuclideanSpace ℝ (Fin 2))),
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ↥(univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (Subtype.val : ↥(univ : Set (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2)) :=
  by
  obtain ⟨cs, hM, hv, -, -⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_smoothChartedBase.{0, 0, 0, 0, 0}
    (E := EuclideanSpace ℝ (Fin 2)) (univ : Set (EuclideanSpace ℝ (Fin 2)))
    (fun y _ => ⟨fun x => x + y, univ, by simp, contDiff_id.add contDiff_const,
      (Homeomorph.addRight y).isEmbedding, fun x => by rw [fderiv_add_const, fderiv_fun_id]; exact
        fun _ _ h => h, isOpen_univ, by
        ext z
        simp only [mem_range, mem_inter_iff, mem_univ, and_self, iff_true]
        exact ⟨z - y, sub_add_cancel z y⟩⟩)
  exact ⟨cs, hM, hv⟩

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem exists_boundaryStageProjs (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    (∃ (Q : SmoothSubmersion W 2)
      (ι : Q.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc Q (C.toChain.stageMap 0) ι (dec.bases.source 0) ∧
        range ι = dec.bases.base 0) ∧
    (∃ (Q : SmoothSubmersion W 1)
      (ι : Q.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc Q (C.toChain.stageMap 2) ι (dec.bases.source 2) ∧
        range ι = dec.bases.base 2) ∧
    ∃ (E : EdgeHeightSubmersion W)
      (ι : E.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc E.toSmoothSubmersion (C.toChain.stageMap 1) ι dec.bases.edgeParent ∧
        range ι = dec.bases.base 1 ∧ (∀ x : E.parent, E.height x = C.toChain.heightRatio x) ∧
        E.level = 4 * Δ :=
  ⟨C.exists_circleStage dec, C.exists_slimStage dec, C.exists_edgeStage dec hint⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

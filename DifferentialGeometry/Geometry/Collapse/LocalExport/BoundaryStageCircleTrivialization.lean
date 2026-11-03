module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutCover
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutProperness
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleBundleChartTrivialization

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

section Triv

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
  {dec : BoundaryDecompositionSourceBufferedFive C} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

include P in
theorem BoundaryStageGeometryOfBufferedDecomposition.circle_charts :
    ∀ b : P.stageGeometry.circle.Base, ∃ N : TopologicalSpace.Opens P.stageGeometry.circle.Base,
      b ∈ N ∧ ∃ T : (TopologicalSpace.Opens.comap P.stageGeometry.circle.proj N)
        ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (N × Circle),
        ∀ x, ((T x).1).val = P.stageGeometry.circle.proj x.val := by
  intro b
  obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, hφ, hrφ, hf⟩ :=
    dec.fibres.circle_chart (P.ιcircle b) (P.circle_range ⟨b, rfl⟩)
  have hpar : (P.circle.parent : Set W.Carrier) = dec.bases.source 0 :=
    P.circle_ident.parent_eq
  have hφX : ∀ (x : ℝ²) (z : Circle), φ (x, z) ∈ P.circle.parent := fun x z => by
    have h : φ (x, z) ∈ range φ := mem_range_self _
    rw [hrφ] at h
    rw [← SetLike.mem_coe, hpar]
    exact h.1
  have hι : ∀ (x : ℝ²) (z : Circle) (h : φ (x, z) ∈ P.circle.parent),
      P.ιcircle (P.circle.proj ⟨φ (x, z), h⟩) = σ x := fun x z h => by
    rw [P.circle_ident.proj_eq]
    exact hf x z
  let σ' : ℝ² → P.circle.Base := fun x => P.circle.proj ⟨φ (x, 1), hφX x 1⟩
  have hσ'ι : ∀ x, P.ιcircle (σ' x) = σ x := fun x => hι x 1 (hφX x 1)
  have hσinj : Injective σ' := fun x x' hx =>
    he.injective (by rw [← hσ'ι x, ← hσ'ι x', hx])
  have hproj : ∀ (x : ℝ²) (z : Circle) (h : φ (x, z) ∈ P.circle.parent),
      P.circle.proj ⟨φ (x, z), h⟩ = σ' x := fun x z h =>
    P.circle_ident.emb.injective (by rw [hι x z h, hσ'ι x])
  have hrange : ∀ (p : W.Carrier) (hp : p ∈ P.circle.parent),
      P.circle.proj ⟨p, hp⟩ ∈ range σ' → p ∈ range φ := by
    rintro p hp ⟨x, hx⟩
    have hfp : C.stageMap 0 p = σ x := by
      rw [← P.circle_ident.proj_eq ⟨p, hp⟩, ← hx, hσ'ι x]
    have hX : p ∈ dec.bases.source 0 := by
      rw [← hpar]
      exact hp
    rw [hrφ]
    exact ⟨hX, ⟨x, hfp.symm⟩⟩
  obtain ⟨N, hNr, T, hT⟩ := exists_stageTrivialization_of_chart P.circle σ' φ hσinj hφ hφX
    hproj hrange
  refine ⟨N, ?_, T, hT⟩
  rw [← SetLike.mem_coe, hNr]
  exact ⟨0, P.circle_ident.emb.injective ((hσ'ι 0).trans h0)⟩

include P in
theorem BoundaryStageGeometryOfBufferedDecomposition.exists_circleTrivFields :
    ∃ nb : P.cut.circleBaseOpen → TopologicalSpace.Opens P.cut.circleBaseOpen,
      (∀ c, c ∈ nb c) ∧
      ∃ tr : ∀ c, (TopologicalSpace.Opens.comap
          (P.stageGeometry.circle.restrictProj P.cut.circleBaseOpen) (nb c))
          ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (nb c × Circle),
        ∀ c x, ((tr c x).1).val =
          P.stageGeometry.circle.restrictProj P.cut.circleBaseOpen x.val :=
  exists_circleCutTriv_of_charts P.stageGeometry.circle P.circle_charts
    P.cut.circleBaseOpen

end Triv

section Facts

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}

include C in
theorem exists_circleCutFacts (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec) :
    Nonempty (CircleCutFacts P.stageGeometry P.cut) := by
  obtain ⟨nb, hmem, tr, hp⟩ := P.exists_circleTrivFields
  exact ⟨{ neighborhood := nb
           mem_neighborhood := hmem
           trivialization := tr
           projection_trivialization := hp
           proper := P.circle_proper
           cbase_compact := C.circle_cbase_compact P geom
           saturation := C.cut_saturation P geom }⟩

end BoundaryStageChainWithBounds

end Facts

end DifferentialGeometry.Geometry.Collapse

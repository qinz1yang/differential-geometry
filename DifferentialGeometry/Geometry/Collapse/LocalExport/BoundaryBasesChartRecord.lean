module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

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

namespace BoundaryStageSlot

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

def zeroSet : BoundaryStageSlot D st Kj Ξ sg cw →
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
  | .active O => O.zeroSet
  | .inactive _ _ => ∅

end BoundaryStageSlot

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def edgeAxis (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp (S.edgeVector j)

def slimAxis (j : S.SlimIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp (S.slimVector j)

theorem edgeKappa_eq_inv_rho_smul_edgeAxis (j : S.EdgeIdx) :
    S.edgeKappa j = (S.rho j.1)⁻¹ • S.edgeAxis j :=
  rfl

theorem slimKappa_eq_inv_rho_smul_slimAxis (j : S.SlimIdx) :
    S.slimKappa j = (S.rho j.1)⁻¹ • S.slimAxis j := by
  unfold slimKappa slimAxis
  rfl

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

def markedPatchUnion : Fin 3 → Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  ![⋃ i : S.CircleIdx, markedPatch (C.toChain.slot 0).zeroSet
      (S.circleVector i) (S.circleMarker i) (S.rho i.1) 1,
    ⋃ i : S.EdgeIdx, markedPatch (C.toChain.slot 1).zeroSet
      (S.edgeAxis i) (S.edgeMarker i) (S.rho i.1) Δ,
    ⋃ i : S.SlimIdx, markedPatch (C.toChain.slot 2).zeroSet
      (S.slimAxis i) (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ)]

def laterMarkedPatch (st : Fin 3) :
    Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :=
  C.toChain.later st '' C.markedPatchUnion st

structure BoundaryBaseChartCover
    (σc : S.CircleIdx → ℝ² →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (σe : S.EdgeIdx → ℝ →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
    (σs : S.SlimIdx → ℝ →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) : Prop where
  base_eq : ∀ st, C.baseSet st = C.laterMarkedPatch st ∩ S.ratioSet st
  circle_smooth : ∀ i, ContDiffOn ℝ ∞ (σc i) (ball 0 (11 / 2 * 1))
  circle_mem : ∀ i, ∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
    σc i b ∈ C.laterMarkedPatch 0 ∩ markedCondition (S.circleVector i)
      (S.circleMarker i) (S.rho i.1) 1 ∧ S.circleKappa i (σc i b) = b
  circle_inv : ∀ i, ∀ y ∈ C.laterMarkedPatch 0 ∩ markedCondition (S.circleVector i)
      (S.circleMarker i) (S.rho i.1) 1,
    S.circleKappa i y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧ σc i (S.circleKappa i y) = y
  circle_cover : C.laterMarkedPatch 0 ⊆ ⋃ i, markedCondition (S.circleVector i)
    (S.circleMarker i) (S.rho i.1) 1
  edge_smooth : ∀ i, ContDiffOn ℝ ∞ (σe i) (ball 0 (11 / 2 * Δ))
  edge_mem : ∀ i, ∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
    σe i b ∈ C.laterMarkedPatch 1 ∩ markedCondition (S.edgeAxis i)
      (S.edgeMarker i) (S.rho i.1) Δ ∧ S.edgeKappa i (σe i b) = b
  edge_inv : ∀ i, ∀ y ∈ C.laterMarkedPatch 1 ∩ markedCondition (S.edgeAxis i)
      (S.edgeMarker i) (S.rho i.1) Δ,
    S.edgeKappa i y ∈ ball (0 : ℝ) (11 / 2 * Δ) ∧ σe i (S.edgeKappa i y) = y
  edge_cover : C.laterMarkedPatch 1 ⊆ ⋃ i, markedCondition (S.edgeAxis i)
    (S.edgeMarker i) (S.rho i.1) Δ
  slim_smooth : ∀ i, ContDiffOn ℝ ∞ (σs i) (ball 0 (11 / 2 * (10 ^ 5 * Δ)))
  slim_mem : ∀ i, ∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
    σs i b ∈ C.laterMarkedPatch 2 ∩ markedCondition (S.slimAxis i)
      (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ) ∧ S.slimKappa i (σs i b) = b
  slim_inv : ∀ i, ∀ y ∈ C.laterMarkedPatch 2 ∩ markedCondition (S.slimAxis i)
      (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ),
    S.slimKappa i y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      σs i (S.slimKappa i y) = y
  slim_cover : C.laterMarkedPatch 2 ⊆ ⋃ i, markedCondition (S.slimAxis i)
    (S.slimMarker i) (S.rho i.1) (10 ^ 5 * Δ)
  later_isEmbedding : ∀ st,
    IsEmbedding (fun x : C.toChain.nativeStageMap st '' C.baseSource st =>
      C.toChain.later st x)
  edgeParent_sub : C.edgeParentSet ⊆ C.toChain.stageMap 1 ⁻¹' C.baseSet 1

theorem baseSource_eq_empty_of_isEmpty [IsEmpty S.CircleIdx] [IsEmpty S.EdgeIdx]
    [IsEmpty S.SlimIdx] (st : Fin 3) : C.baseSource st = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  fin_cases st
  · obtain ⟨j, -⟩ := Set.mem_iUnion.mp hp.1
    exact isEmptyElim j
  · obtain ⟨j, -⟩ := Set.mem_iUnion.mp hp.1
    exact isEmptyElim j
  · obtain ⟨j, -⟩ := Set.mem_iUnion.mp hp.1
    exact isEmptyElim j

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

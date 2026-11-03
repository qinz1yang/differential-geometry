module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceSlimCut

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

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
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryZeroDomains

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (Z : BoundaryZeroDomains C Bs)
include Z

theorem M₁_saturated (st : Fin 3) (hst : st ≠ 1) :
    C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st =
      Bs.source st ∩ C.stageMap st ⁻¹' (C.stageMap st '' (C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source st)) := by
  ext q
  constructor
  · rintro ⟨hqM, hqX⟩
    exact ⟨hqX, q, ⟨hqM, hqX⟩, rfl⟩
  · rintro ⟨hqX, p, ⟨hpM, hpX⟩, hpq⟩
    exact ⟨Z.face_saturated st hst p hpX q hqX hpq.symm hpM, hqX⟩

theorem slimSource_inter_preimage :
    Bs.source 2 ∩ C.stageMap 2 ⁻¹' Bs.slimBaseDomain = C.zeroDomainCuspCoreInteriorComplement ∩ Bs.source 2 :=
  (Z.M₁_saturated 2 (by decide)).symm

theorem slimPieceOf_subset_M₁
    (Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) :
    Bs.slimPieceOf Kset ⊆ C.zeroDomainCuspCoreInteriorComplement := by
  rintro q ⟨hqX, -, hqD⟩
  have hq : q ∈ Bs.source 2 ∩ C.stageMap 2 ⁻¹' Bs.slimBaseDomain := ⟨hqX, hqD⟩
  rw [Z.slimSource_inter_preimage] at hq
  exact hq.1

end BoundaryZeroDomains

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)

theorem emptyDecomposition_corollaries
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    C.zeroDomainCuspCoreInteriorComplement ∩ (C.emptyDecomposition hc hF hz0).bases.source 0 =
        (C.emptyDecomposition hc hF hz0).bases.source 0 ∩ C.stageMap 0 ⁻¹'
          (C.stageMap 0 '' (C.zeroDomainCuspCoreInteriorComplement ∩ (C.emptyDecomposition hc hF hz0).bases.source 0)) ∧
      (C.emptyDecomposition hc hF hz0).bases.source 2 ∩
          C.stageMap 2 ⁻¹' (C.emptyDecomposition hc hF hz0).bases.slimBaseDomain =
        C.zeroDomainCuspCoreInteriorComplement ∩ (C.emptyDecomposition hc hF hz0).bases.source 2 ∧
      (C.emptyDecomposition hc hF hz0).bases.slimPieceOf ∅ ⊆ C.zeroDomainCuspCoreInteriorComplement ∧
      (C.emptyDecomposition hc hF hz0).slim.piece ⊆ C.zeroDomainCuspCoreInteriorComplement :=
  ⟨(C.emptyDecomposition hc hF hz0).zero.M₁_saturated 0 (by decide),
    (C.emptyDecomposition hc hF hz0).zero.slimSource_inter_preimage,
    (C.emptyDecomposition hc hF hz0).zero.slimPieceOf_subset_M₁ ∅,
    (C.emptyDecomposition hc hF hz0).zero.slimPieceOf_subset_M₁
      (C.emptyDecomposition hc hF hz0).slim.K₃⟩

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

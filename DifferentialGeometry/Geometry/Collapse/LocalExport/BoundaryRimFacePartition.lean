module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderFacePartition
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderInSource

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
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

section Kc

variable {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

namespace CompactSlimChoice

theorem pieces_of_rim (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc)
    (hrim : Kc.remainder ⊆ Bs.source 0 ∧ Kc.verticalFace ⊆ Kc.remainder ∧
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ⊆ Kc.remainder) :
    Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.stageMap 1 p) = 0 :=
  Kc.pieces_of_rest er hrim.1 hrim.2.1 hrim.2.2.1 hrim.2.2.2

theorem pieces_of_rim3 (Z : BoundaryZeroDomains C Bs)
    (Kc : CompactSlimChoice Bs) (er : RelativeEdgeRestriction Kc)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hγ34 : γ ≤ 3 / 4) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hrim : Kc.verticalFace ⊆ Kc.remainder ∧
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ⊆ Kc.remainder) :
    Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩ C.stageMap 0 ⁻¹' (C.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.stageMap 1 p) = 0 :=
  Kc.pieces_of_rim er
    ⟨Kc.remainder_subset_source Z hΔ hΛ hμ hσc hσs hσs1 hγ34 hLΛ, hrim⟩

end CompactSlimChoice

end Kc

namespace BoundaryStageChainWithBounds

section Iff

variable {C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj}

theorem forall_rim_conditions_iff :
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.remainder ⊆ Bs.source 0 ∧ Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder) ↔
    ((∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.remainder ⊆ Bs.source 0) ∧
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder) ∧
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace) ∧
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
        Kc.remainder)) :=
  ⟨fun h => ⟨fun Bs WF Z Kc => (h Bs WF Z Kc).1, fun Bs WF Z Kc => (h Bs WF Z Kc).2.1,
      fun Bs WF Z Kc => (h Bs WF Z Kc).2.2.1, fun Bs WF Z Kc => (h Bs WF Z Kc).2.2.2⟩,
    fun h Bs WF Z Kc => ⟨h.1 Bs WF Z Kc, h.2.1 Bs WF Z Kc, h.2.2.1 Bs WF Z Kc,
      h.2.2.2 Bs WF Z Kc⟩⟩

theorem forall_rim_three_conditions_iff :
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder) ↔
    ((∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder) ∧
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace) ∧
    (∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
        Kc.remainder)) :=
  ⟨fun h => ⟨fun Bs WF Z Kc => (h Bs WF Z Kc).1, fun Bs WF Z Kc => (h Bs WF Z Kc).2.1,
      fun Bs WF Z Kc => (h Bs WF Z Kc).2.2⟩,
    fun h Bs WF Z Kc => ⟨h.1 Bs WF Z Kc, h.2.1 Bs WF Z Kc, h.2.2 Bs WF Z Kc⟩⟩

end Iff

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem face_partition_of_rim {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000)
    (h3βc : 3 * βc ≤ β 2) (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hrim : Kc.remainder ⊆ Bs.source 0 ∧ Kc.verticalFace ⊆ Kc.remainder ∧
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
        Kc.remainder) :
    (∀ x ∈ frontier Kc.M₂, ∃ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier Kc.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
        Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder) ∧
    ∀ i : Fin S.boundaryCollar.cusp.count,
      (∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y ∧
        C.toChain.cuspFront i ⊆ Kc.piece) ∨
        (∃ x ∈ Kc.remainder, C.toChain.cuspFront i =
            connectedComponentIn (frontier Kc.remainder) x ∧
          Disjoint (C.toChain.cuspFront i) Kc.edgePiece) :=
  C.face_partition_of_remainder_without_circleBaseCorners WF Z hrd hrd4 hrdc hprem hθ Kc er hΔ hΛ hμ hτ hσc hn
    hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ h3βc hγ hγ34 hC hrim.1 hrim.2.1 hrim.2.2.1
    hrim.2.2.2

theorem face_partition_of_rim3 {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000)
    (h3βc : 3 * βc ≤ β 2) (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hrim : Kc.verticalFace ⊆ Kc.remainder ∧
      Kc.remainder ∩ frontier Kc.M₂ ⊆
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
        Kc.remainder) :
    (∀ x ∈ frontier Kc.M₂, ∃ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier Kc.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
        Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder) ∧
    ∀ i : Fin S.boundaryCollar.cusp.count,
      (∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y ∧
        C.toChain.cuspFront i ⊆ Kc.piece) ∨
        (∃ x ∈ Kc.remainder, C.toChain.cuspFront i =
            connectedComponentIn (frontier Kc.remainder) x ∧
          Disjoint (C.toChain.cuspFront i) Kc.edgePiece) :=
  C.face_partition_of_rim WF Z hrd hrd4 hrdc hprem hθ Kc er hΔ hΛ hμ hτ hσc hn hT hσs
    hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ h3βc hγ hγ34 hC
    ⟨Kc.remainder_subset_source Z (by linarith) hΛ hμ hσc hσs hσs1 hγ34 hLΛ, hrim⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

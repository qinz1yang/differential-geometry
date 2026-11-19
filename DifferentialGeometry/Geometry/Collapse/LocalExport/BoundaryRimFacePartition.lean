module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFacePartitionOfRows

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

attribute [local instance] interiorCharted interiorManifold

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

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

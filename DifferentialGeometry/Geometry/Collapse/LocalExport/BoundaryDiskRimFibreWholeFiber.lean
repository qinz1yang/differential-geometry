module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimSourceZero

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem wholeDiskBoundary_eq_wholeCircleFiber (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    {Bs : Bases C.toChain} (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.toChain.heightRatio p = 4 * Δ →
      p ∈ Bs.source 0 ∧
        Bs.fibre 1 y ∩ {q | C.toChain.heightRatio q = 4 * Δ} =
          Bs.fibre 0 (C.toChain.stageMap 0 p) :=
  WF.diskRim_of_rim_subset_source fun _ _ _ hp hT =>
    C.rim_mem_source_zero h3βc hβ2 hγ hγ34 hc hC Bs hp.1 hT

theorem wholeDiskBoundary_eq_wholeCircleFiber_of_wholeFiberSpec (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    {Bs : Bases C.toChain} (WF : WholeFiberSpec C.toChain Bs) :
    ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.toChain.heightRatio p = 4 * Δ →
      p ∈ Bs.source 0 ∧
        Bs.fibre 1 y ∩ {q | C.toChain.heightRatio q = 4 * Δ} =
          Bs.fibre 0 (C.toChain.stageMap 0 p) :=
  C.wholeDiskBoundary_eq_wholeCircleFiber h3βc hβ2 hγ hγ34 hc hC WF.toBoundarySmoothWholeFiberSpec

theorem diskRim (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (dec : Decomposition C.toChain) :
    ∀ y ∈ dec.bases.base 1, ∀ p ∈ dec.bases.fibre 1 y, C.toChain.heightRatio p = 4 * Δ →
      p ∈ dec.bases.source 0 ∧ dec.bases.fibre 1 y ∩ {q | C.toChain.heightRatio q = 4 * Δ} =
        dec.bases.fibre 0 (C.toChain.stageMap 0 p) :=
  C.wholeDiskBoundary_eq_wholeCircleFiber_of_wholeFiberSpec h3βc hβ2 hγ hγ34 hc hC dec.fibres

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

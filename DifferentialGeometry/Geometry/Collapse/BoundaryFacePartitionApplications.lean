module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontTorus
public import DifferentialGeometry.Geometry.Collapse.BoundaryFacePartition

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

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem hdisk_of_partition {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1 / 1000000)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hG6 : Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩
        C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : ∀ y ∈ C.toChain.stageMap 0 '' Kc.remainder,
      y ∉ relInterior (Bs.base 0) (C.toChain.stageMap 0 '' Kc.remainder) →
      ∃ (O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (L : Finset (CircleFaceLabel Kc))
        (φ : CircleFaceLabel Kc →
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
        IsOpen O ∧ y ∈ O ∧ 1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0 ∧
          {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧ φ f y' = 0} =
            {y' | y' ∈ O ∧ y' ∈ C.toChain.stageMap 0 '' Kc.remainder ∧
              Bs.fibre 0 y' ⊆ circleFaceSet Kc f}) ∧
        (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
          fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) ∧
        (C.toChain.stageMap 0 '' Kc.remainder) ∩ O =
          {y' | y' ∈ O ∩ Bs.base 0 ∧ ∀ f ∈ L, φ f y' ≤ 0} ∧
        (∀ f, Bs.fibre 0 y ⊆ circleFaceSet Kc f → f ∈ L)) :
    ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece := fun i hi =>
  C.cuspFront_disjoint_edgePiece WF Z hrd hrd4 hrdc hprem hθ Kc er hG6.2.1
    (C.face_partition_part1 WF Z hrd hrd4 hrdc hprem hθ Kc er h3βc hβ2 hγ hγ34 hC hG6
      hG6c) i hi

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

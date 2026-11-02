import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimPiece
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChartEndpoints
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimBaseAtlas
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChartIntervals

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

theorem exists_boundaryCompactSlimChoice_with_faces_and_cuspFront {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ Kc : CompactSlimChoice Bs,
      (Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∧
        frontier Kc.M₂ = (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece) ∪
          (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) ∧
        Disjoint (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece)
          (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement)) ∧
      (∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
        ∃ y ∈ Kc.K₃ ∩ Bs.slimBaseDomain, C.toChain.cuspFront i = Bs.fibre 2 y ∧
          C.toChain.cuspFront i ⊆ Kc.piece ∧
          C.toChain.cuspFront i ⊆ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece ∧
          Disjoint (C.toChain.cuspFront i) Kc.M₂) ∧
      Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  obtain ⟨At⟩ := WF.slimBase_graphAtlas
  obtain ⟨Ki⟩ := C.exists_slimChartIntervals WF Z hrd hrd4 hrdc hprem hθ At
  obtain ⟨Kc, hK, -⟩ := exists_compactSlimChoice_of_intervals WF Ki
  refine ⟨Kc, slimCut_faces Z Kc.slimCut, fun i hi => ?_,
    BoundaryStageChain.M₂Of_subset_buffer (Bs := Bs) Kc.K₃⟩
  obtain ⟨y, hy, hfib, hS, hrel, -, hdis⟩ :=
    C.cuspTorus_clause WF Z hrd hrd4 hrdc hprem hθ Kc.slimCut i hi
  exact ⟨y, hy, hfib, hS, hrel, hdis⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

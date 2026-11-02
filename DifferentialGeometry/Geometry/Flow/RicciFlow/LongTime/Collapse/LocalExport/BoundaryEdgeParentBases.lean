import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBasesCore
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCoreSourceDistance
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentBases
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundarySlimChart

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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

include C in
theorem exists_boundaryBases_with_wholeFiberSpec_and_edgeParent (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K) (hn : 32 * (1000000 * Δ) ≤ (n : ℝ))
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs ∧
      Bs.edgeParent = C.edgeParentSet_near_four_delta := by
  have hσ : σc ≤ 1 / 4 := by linarith
  have hc' : c 2 < 1 / 1000 := by linarith
  obtain ⟨hU, hcut, hsub, hrk⟩ :=
    C.basesCore_edgeParent hβ2 hγ hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1
  exact C.exists_bases_wholeFiberSpec_and_edgeParent_eq_of_core hc hC hε0 hε hγc hγc1 hβc1
    (C.basesCore hβ2 hγ hσ hb) (fun st _ hp => C.baseSource_plateau st hp)
    C.baseSet_eq_later_native
    (C.basesCore_hemb hβ2 hγ hd hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1)
    C.edgeParentSet_near_four_delta hU hcut hsub hrk
    (fun _ hy => C.circle_chart hc' hβ2 hγ hd hy)
    (fun _ hy => C.slim_chart hc' hK hy)
    (fun _ hy => C.edge_chart hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1 hy)
    (C.basesCore_source_buffered hβ2 hγ hσ hb hn)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChart
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChartRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundarySlimChart

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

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

theorem slim_stage (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) :
    ∀ y ∈ C.baseSet 2,
      Nonempty ((C.baseSource 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} : Set W.Carrier) ≃ₜ
          ClosureSphere.{0}) ∨
        Nonempty ((C.baseSource 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} : Set W.Carrier) ≃ₜ
          Circle × Circle) := by
  intro _ hy
  exact (C.slim_chart hc hK hy).elim
    (fun h => Or.inl (SmoothProductChartAt.nonempty_fibre_homeomorph h))
    (fun h => Or.inr (SmoothProductChartAt.nonempty_fibre_homeomorph h))

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

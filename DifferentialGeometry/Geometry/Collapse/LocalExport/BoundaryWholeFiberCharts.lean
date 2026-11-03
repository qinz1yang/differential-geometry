module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres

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

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

structure BoundarySmoothWholeFiberSpec (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : Bases C) : Prop where
  circle_chart : ∀ y ∈ Bs.base 0, SmoothProductChartAt W.model (𝓡 1) (F := Circle) 2
    (C.stageMap 0) (Bs.source 0) (Bs.base 0) y
  slim_chart : ∀ y ∈ Bs.base 2,
    SmoothProductChartAt W.model (𝓡 2) (F := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0}) 1
        (C.stageMap 2) (Bs.source 2) (Bs.base 2) y ∨
      SmoothProductChartAt W.model ((𝓡 1).prod (𝓡 1)) (F := Circle × Circle) 1
        (C.stageMap 2) (Bs.source 2) (Bs.base 2) y
  edge_chart : ∀ y ∈ Bs.base 1, SmoothDiskChartAt W.model 1 (C.stageMap 1) C.heightRatio
    (4 * Δ) (Bs.source 1) (Bs.base 1) y
  source_buffered : ∀ st, Bs.source st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p}

theorem WholeFiberSpec.toBoundarySmoothWholeFiberSpec {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C} (WF : WholeFiberSpec C Bs) :
    BoundarySmoothWholeFiberSpec C Bs where
  circle_chart := WF.circle_chart
  slim_chart := WF.slim_chart
  edge_chart := WF.edge_chart
  source_buffered := fun st _ hp =>
    lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)
      (WF.source_buffered st hp)

namespace BoundarySmoothWholeFiberSpec

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}
  (WF : BoundarySmoothWholeFiberSpec C Bs)
include WF

theorem toWholeFiberSpec
    (h10 : ∀ st, Bs.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p}) :
    WholeFiberSpec C Bs where
  circle_chart := WF.circle_chart
  slim_chart := WF.slim_chart
  edge_chart := WF.edge_chart
  source_buffered := h10

theorem circle_fibre : ∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle) :=
  fun y hy => (WF.circle_chart y hy).nonempty_fibre_homeomorph

theorem slim_fibre : ∀ y ∈ Bs.base 2,
    Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle) := by
  intro y hy
  rcases WF.slim_chart y hy with h | h
  · obtain ⟨e⟩ := h.nonempty_fibre_homeomorph
    exact Or.inl ⟨e.trans Homeomorph.ulift⟩
  · exact Or.inr h.nonempty_fibre_homeomorph

theorem edge_fibre : ∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
    Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
      Bs.fibre 1 y ∩ {p | C.heightRatio p = 4 * Δ} :=
  fun y hy => (WF.edge_chart y hy).fibre_disk_rim

end BoundarySmoothWholeFiberSpec

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem emptySmoothWholeFiberSpec (hc : ∀ st, S.stageCentres st = ∅)
    (hF : Continuous S.boundaryOriginalMap) :
    BoundarySmoothWholeFiberSpec C (C.emptyBases hc hF) :=
  (C.emptyWholeFiberSpec hc hF).toBoundarySmoothWholeFiberSpec

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

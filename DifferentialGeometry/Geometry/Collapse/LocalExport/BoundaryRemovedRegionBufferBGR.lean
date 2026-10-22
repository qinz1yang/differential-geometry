import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.NoncollapseLocalization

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

namespace BoundaryCollarPacket

variable {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ} (P : BoundaryCollarPacket W g K A w₀ ε)

theorem isOpen_cuspNbhd35_BGR (b : Fin P.cusp.count) : IsOpen (P.cuspNbhd35_BCG6K b) := by
  have h : P.cuspNbhd35_BCG6K b = ⋃ y ∈ P.cusp.component b, riemannianBallOf g y 35 := by
    ext x
    simp only [cuspNbhd35_BCG6K, mem_iUnion, riemannianBallOf, exists_prop]
    rfl
  rw [h]
  exact isOpen_biUnion fun y _ => isOpen_riemannianBallOf g y 35

theorem mem_cuspNbhd35_of_distanceToBoundary_lt_BGR {p : W.Carrier}
    (hp : distanceToBoundary W g p < ENNReal.ofReal 35) :
    ∃ b : Fin P.cusp.count, p ∈ P.cuspNbhd35_BCG6K b := by
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp hp
  have hqb : (q : W.Carrier) ∈ ⋃ i, P.cusp.component i := by
    rw [P.cusp.covers]
    exact q.2
  obtain ⟨b, hb⟩ := mem_iUnion.mp hqb
  refine ⟨b, q, hb, ?_⟩
  rw [riemannianEDistOf_comm]
  exact hq

end BoundaryCollarPacket

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryGaf02Chain

variable (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem M₁_subset_buffer_BGR (Z : Set W.Carrier) :
    (interior (Z ∪ C.cuspCores_BIF))ᶜ ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  intro p hp
  change ENNReal.ofReal 35 ≤ distanceToBoundary W g p
  apply le_of_not_gt
  intro hlt
  obtain ⟨i, hi⟩ := S.packet.toBoundaryCollarPacket.mem_cuspNbhd35_of_distanceToBoundary_lt_BGR
    hlt
  refine hp (interior_maximal ?_ (S.packet.toBoundaryCollarPacket.isOpen_cuspNbhd35_BGR i) hi)
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl hx⟩)

end BoundaryGaf02Chain

theorem BoundaryInitialCoresSpec.M₁_subset_buffer_BGR
    {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} (ZC : BoundaryInitialCoresSpec C) :
    ZC.M₁ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  C.M₁_subset_buffer_BGR ZC.union

end DifferentialGeometry.Geometry.Collapse

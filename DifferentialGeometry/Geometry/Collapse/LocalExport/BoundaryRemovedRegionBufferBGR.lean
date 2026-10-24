import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization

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

namespace BoundaryCollarPacket

variable {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ} (P : BoundaryCollarPacket W g K A w₀ ε)

theorem isOpen_cuspNbhd35 (b : Fin P.cusp.count) : IsOpen (P.cuspNbhd35 b) := by
  have h : P.cuspNbhd35 b = ⋃ y ∈ P.cusp.component b, riemannianBallOf g y 35 := by
    ext x
    simp only [cuspNbhd35, mem_iUnion, riemannianBallOf, exists_prop]
    rfl
  rw [h]
  exact isOpen_biUnion fun y _ => isOpen_riemannianBallOf g y 35

theorem mem_cuspNbhd35_of_distanceToBoundary_lt {p : W.Carrier}
    (hp : distanceToBoundary W g p < ENNReal.ofReal 35) :
    ∃ b : Fin P.cusp.count, p ∈ P.cuspNbhd35 b := by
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
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryGaf02Chain

variable (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem M₁_subset_buffer (Z : Set W.Carrier) :
    (interior (Z ∪ C.cuspCores))ᶜ ⊆
      {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  intro p hp
  change ENNReal.ofReal 35 ≤ distanceToBoundary W g p
  apply le_of_not_gt
  intro hlt
  obtain ⟨i, hi⟩ := S.packet.toBoundaryCollarPacket.mem_cuspNbhd35_of_distanceToBoundary_lt
    hlt
  refine hp (interior_maximal ?_ (S.packet.toBoundaryCollarPacket.isOpen_cuspNbhd35 i) hi)
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl hx⟩)

end BoundaryGaf02Chain

theorem BoundaryInitialCoresSpec.M₁_subset_buffer
    {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ} (ZC : BoundaryInitialCoresSpec C) :
    ZC.M₁ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  C.M₁_subset_buffer ZC.union

end DifferentialGeometry.Geometry.Collapse

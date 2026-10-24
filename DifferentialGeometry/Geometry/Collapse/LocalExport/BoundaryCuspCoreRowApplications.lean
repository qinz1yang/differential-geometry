import DifferentialGeometry.Geometry.Collapse.Inhabitants.SmallBoundaryPackets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreSpec
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreChain
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceInhabitants
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreApplications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

universe u

section Packet

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ}

namespace BoundaryCollarPacket

theorem original_boundaryCuspCoreComponent (P : BoundaryCollarPacket W g K A w₀ ε)
    (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    P.BoundaryCuspCoreComponent P.originalBoundaryU P.originalBoundaryV b :=
  boundaryCuspCoreComponent hε (P.contMDiff_originalBoundaryU b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.original_BI_BCG6K (by norm_num) b) (P.original_BFM_BCG6K b)
    (P.original (by norm_num) b)

end BoundaryCollarPacket

end Packet

local instance connectedSpace_annulusCircleCarrier_row :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_boundaryCuspCoreComponent (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryExportPacket annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧ ∀ b,
          P.toBoundaryCollarPacket.BoundaryCuspCoreComponent P.originalBoundaryU
            P.originalBoundaryV b := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  exact ⟨a, ha, A, hA, P, hc, fun b =>
    P.toBoundaryCollarPacket.original_boundaryCuspCoreComponent le_rfl b⟩

section Supply

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem chainBoundary_boundaryOriginalMap :
    chainBoundaryU S.boundaryOriginalMap =
        S.packet.toBoundaryCollarPacket.originalBoundaryU ∧
      chainBoundaryV S.boundaryOriginalMap =
        S.packet.toBoundaryCollarPacket.originalBoundaryV :=
  S.packet.toBoundaryCollarPacket.chainBoundary_original_eq S.interiorMapW

theorem supply_original_cuspCore_row :
    (∀ i, S.packet.toBoundaryCollarPacket.BoundaryCuspCoreComponent
        (chainBoundaryU S.boundaryOriginalMap) (chainBoundaryV S.boundaryOriginalMap)
        i) ∧
      BoundaryCollarPacket.BoundaryGeometricOutput S.packet.toBoundaryCollarPacket
        (chainBoundaryU S.boundaryOriginalMap) (chainBoundaryV S.boundaryOriginalMap)
        S.zeroBall := by
  obtain ⟨eU, eV⟩ := S.chainBoundary_boundaryOriginalMap
  rw [eU, eV]
  exact S.row_supply
    (fun i => S.packet.toBoundaryCollarPacket.contMDiff_originalBoundaryU i)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (fun i => S.packet.toBoundaryCollarPacket.original_BI_BCG6K (by norm_num) i)
    (fun i => S.packet.toBoundaryCollarPacket.original_BFM_BCG6K i)
    (fun i => S.packet.toBoundaryCollarPacket.original (by norm_num) i)

end BoundarySupplyCore

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM}

namespace BoundaryGaf02Chain

variable {D : BoundaryAugmentedData S S.emptySlots} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem E_eq_boundaryOriginalMap_of_emptySlots : C.E = S.boundaryOriginalMap := by
  rw [E_eq]
  simp only [Ψ, BoundarySupply.emptySlots_adjust, Function.id_comp]

theorem emptySlots_cuspCore_row_chain :
    ((∀ i, S.packet.toBoundaryCollarPacket.BoundaryCuspCoreComponent
        (chainBoundaryU C.E) (chainBoundaryV C.E) i) ∧
      BoundaryCollarPacket.BoundaryGeometricOutput S.packet.toBoundaryCollarPacket
        (chainBoundaryU C.E) (chainBoundaryV C.E)
        S.toBoundarySupplyCore.zeroBall) ∧
      ∀ ZC : BoundaryInitialCoresSpec C,
        BoundaryCollarPacket.BoundaryGeometricOutput S.packet.toBoundaryCollarPacket
          (chainBoundaryU C.E) (chainBoundaryV C.E) ZC.core := by
  have hE := C.E_eq_boundaryOriginalMap_of_emptySlots
  obtain ⟨eU, eV⟩ := S.toBoundarySupplyCore.chainBoundary_boundaryOriginalMap
  have hU : chainBoundaryU C.E = S.packet.toBoundaryCollarPacket.originalBoundaryU := by
    rw [hE]
    exact eU
  have hV : chainBoundaryV C.E = S.packet.toBoundaryCollarPacket.originalBoundaryV := by
    rw [hE]
    exact eV
  have hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.E i) := fun i => by
    rw [hU]
    exact S.packet.toBoundaryCollarPacket.contMDiff_originalBoundaryU i
  have hBI : ∀ (i : Fin S.packet.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.E p)).1 -
          (S.packet.toBoundaryCollarPacket.block i p).1| < 1 / 10000000 ∧
        |(augmentedBoundaryCoord i (C.E p)).2 -
          (S.packet.toBoundaryCollarPacket.block i p).2| < 1 / 10000000 := fun i p => by
    have h1 : (augmentedBoundaryCoord i (C.E p)).1 =
        S.packet.toBoundaryCollarPacket.originalBoundaryU i p := congrFun (congrFun hU i) p
    have h2 : (augmentedBoundaryCoord i (C.E p)).2 =
        S.packet.toBoundaryCollarPacket.originalBoundaryV i p := congrFun (congrFun hV i) p
    rw [h1, h2]
    exact S.packet.toBoundaryCollarPacket.original_BI_BCG6K (by norm_num) i p
  have hBFM : ∀ (i : Fin S.packet.cusp.count),
      ∀ p ∈ S.packet.toBoundaryCollarPacket.safeBand i,
        (augmentedBoundaryCoord i (C.E p)).2 = 1 := fun i p hp => by
    have h2 : (augmentedBoundaryCoord i (C.E p)).2 =
        S.packet.toBoundaryCollarPacket.originalBoundaryV i p := congrFun (congrFun hV i) p
    rw [h2]
    exact S.packet.toBoundaryCollarPacket.original_BFM_BCG6K i p hp
  have hBD : ∀ (i : Fin S.packet.cusp.count),
      ∀ x ∈ S.packet.toBoundaryCollarPacket.collarBand i,
      38 ≤ S.packet.toBoundaryCollarPacket.height i x →
      S.packet.toBoundaryCollarPacket.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.E i y -
            S.packet.toBoundaryCollarPacket.height i y) x v| ≤
          1 / 1000000 * Real.sqrt (g.inner x v v) := fun i => by
    rw [hU]
    exact S.packet.toBoundaryCollarPacket.original (by norm_num) i
  exact ⟨C.row_chain hu (by norm_num) (by norm_num) (by norm_num) hBI hBFM hBD,
    fun ZC => C.output_chain_initialCores hu (by norm_num) (by norm_num)
      (by norm_num) hBI hBFM hBD ZC⟩

end BoundaryGaf02Chain

end Supply

end DifferentialGeometry.Geometry.Collapse

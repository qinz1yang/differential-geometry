import DifferentialGeometry.Geometry.Collapse.Inhabitants.SmallBoundaryCollars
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

namespace BoundaryCollar

theorem original_boundaryCuspCoreComponent (P : BoundaryCollar W g K A w₀ ε)
    (hε : ε ≤ 1 / 1000) (b : Fin P.cusp.count) :
    P.BoundaryCuspCoreComponent P.originalBoundaryU P.originalBoundaryV b :=
  boundaryCuspCoreComponent hε (P.contMDiff_originalBoundaryU b)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (P.originalBoundaryU_V_abs_sub_block_lt (by norm_num) b) (P.originalBoundaryV_eq_one_of_mem_safeBand b)
    (P.original (by norm_num) b)

end BoundaryCollar

end Packet

local instance connectedSpace_annulusCircleCarrier_row :
    ConnectedSpace annulusCircleCarrier.{u}.Carrier :=
  connectedSpace_productSet (Or.inl rfl)

theorem doubleCusp_boundaryCuspCoreComponent (K : ℕ) (hK : 2 ≤ K) :
    ∃ a : ℝ, ∃ ha : 0 < a, ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧
      ∃ P : BoundaryCollarWithProductOrSeparation annulusCircleCarrier.{u} (doubleCuspMetric.{u} a ha) K A
          (1 / 6408) (1 / 1000),
        P.cusp.count = 2 ∧ ∀ b,
          P.toBoundaryCollar.BoundaryCuspCoreComponent P.originalBoundaryU
            P.originalBoundaryV b := by
  obtain ⟨a, ha, A, hA, P, hc⟩ := exists_doubleCuspBoundaryExport.{u} K hK (1 / 6408) (1 / 1000)
    (by norm_num) le_rfl (by norm_num) le_rfl
  exact ⟨a, ha, A, hA, P, hc, fun b =>
    P.toBoundaryCollar.original_boundaryCuspCoreComponent le_rfl b⟩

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
        S.boundaryCollar.toBoundaryCollar.originalBoundaryU ∧
      chainBoundaryV S.boundaryOriginalMap =
        S.boundaryCollar.toBoundaryCollar.originalBoundaryV :=
  S.boundaryCollar.toBoundaryCollar.chainBoundary_original_eq S.interiorMapW

theorem supply_original_cuspCore_row :
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU S.boundaryOriginalMap) (chainBoundaryV S.boundaryOriginalMap)
        i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU S.boundaryOriginalMap) (chainBoundaryV S.boundaryOriginalMap)
        S.zeroBall := by
  obtain ⟨eU, eV⟩ := S.chainBoundary_boundaryOriginalMap
  rw [eU, eV]
  exact S.row_supply
    (fun i => S.boundaryCollar.toBoundaryCollar.contMDiff_originalBoundaryU i)
    (εd := 1 / 10000000) (c₃ := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (fun i => S.boundaryCollar.toBoundaryCollar.originalBoundaryU_V_abs_sub_block_lt (by norm_num) i)
    (fun i => S.boundaryCollar.toBoundaryCollar.originalBoundaryV_eq_one_of_mem_safeBand i)
    (fun i => S.boundaryCollar.toBoundaryCollar.original (by norm_num) i)

end BoundarySupplyCore

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM}

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem E_eq_boundaryOriginalMap_of_emptySlots : C.E = S.boundaryOriginalMap := by
  rw [E_eq]
  simp only [Ψ, BoundarySupply.emptySlots_adjust, Function.id_comp]

theorem emptySlots_cuspCore_row_chain :
    ((∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.E) (chainBoundaryV C.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.E) (chainBoundaryV C.E)
        S.toBoundarySupplyCore.zeroBall) ∧
      ∀ ZC : BoundaryInitialCoresSpec C,
        BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
          (chainBoundaryU C.E) (chainBoundaryV C.E) ZC.core := by
  have hE := C.E_eq_boundaryOriginalMap_of_emptySlots
  obtain ⟨eU, eV⟩ := S.toBoundarySupplyCore.chainBoundary_boundaryOriginalMap
  have hU : chainBoundaryU C.E = S.boundaryCollar.toBoundaryCollar.originalBoundaryU := by
    rw [hE]
    exact eU
  have hV : chainBoundaryV C.E = S.boundaryCollar.toBoundaryCollar.originalBoundaryV := by
    rw [hE]
    exact eV
  have hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.E i) := fun i => by
    rw [hU]
    exact S.boundaryCollar.toBoundaryCollar.contMDiff_originalBoundaryU i
  have hBI : ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.E p)).1 -
          (S.boundaryCollar.toBoundaryCollar.block i p).1| < 1 / 10000000 ∧
        |(augmentedBoundaryCoord i (C.E p)).2 -
          (S.boundaryCollar.toBoundaryCollar.block i p).2| < 1 / 10000000 := fun i p => by
    have h1 : (augmentedBoundaryCoord i (C.E p)).1 =
        S.boundaryCollar.toBoundaryCollar.originalBoundaryU i p := congrFun (congrFun hU i) p
    have h2 : (augmentedBoundaryCoord i (C.E p)).2 =
        S.boundaryCollar.toBoundaryCollar.originalBoundaryV i p := congrFun (congrFun hV i) p
    rw [h1, h2]
    exact S.boundaryCollar.toBoundaryCollar.originalBoundaryU_V_abs_sub_block_lt (by norm_num) i p
  have hBFM : ∀ (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.E p)).2 = 1 := fun i p hp => by
    have h2 : (augmentedBoundaryCoord i (C.E p)).2 =
        S.boundaryCollar.toBoundaryCollar.originalBoundaryV i p := congrFun (congrFun hV i) p
    rw [h2]
    exact S.boundaryCollar.toBoundaryCollar.originalBoundaryV_eq_one_of_mem_safeBand i p hp
  have hBD : ∀ (i : Fin S.boundaryCollar.cusp.count),
      ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          1 / 1000000 * Real.sqrt (g.inner x v v) := fun i => by
    rw [hU]
    exact S.boundaryCollar.toBoundaryCollar.original (by norm_num) i
  exact ⟨C.row_chain hu (by norm_num) (by norm_num) (by norm_num) hBI hBFM hBD,
    fun ZC => C.output_chain_initialCores hu (by norm_num) (by norm_num)
      (by norm_num) hBI hBFM hBD ZC⟩

end BoundaryStageChain

end Supply

end DifferentialGeometry.Geometry.Collapse

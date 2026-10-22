import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreDefs
import DifferentialGeometry.Geometry.Metric.Cfs15StageOutput
import DifferentialGeometry.Geometry.Fibration.ActualAdjustmentChoice
import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization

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
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots_BIF S}

namespace BoundarySupplyCore

def scaleMarker_BIF (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz W g δn n B oM) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl S.scaleTag_BAUGA)

def heightCoord_BIF (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz W g δn n B oM)
    (z : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) : ℝ :=
  (blockVectorCLM (V := fun _ : S.IntTag_BAUGA ⊕ Fin S.packet.cusp.count => ℝ²)
    (Sum.inl S.edgeTag_BAUGA) z) 0

theorem scaleMarker_boundaryOriginalMap_BIF (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s
    b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W g δn n B oM) (p : W.Carrier) :
    S.scaleMarker_BIF (S.boundaryOriginalMap p) = S.rho p := by
  simp [scaleMarker_BIF, blockMarkerCLM, BoundarySupplyCore.boundaryOriginalMap,
    boundaryOriginalMap_BAUGA, boundaryAugmentedMap_BAUGA, interiorMapW_BAUGA, intSlotW_BAUGA]

end BoundarySupplyCore

namespace BoundaryInteriorSlots_BIF

def adjust (Φ : BoundaryInteriorSlots_BIF S) (st : Fin 3)
    (a : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
      BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
      BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  adjustmentMap (Φ.stageQ st) (fun y => (Φ.stageQ st).starProjection (a y)) (Φ.cutoff st)

theorem adjust_id (Φ : BoundaryInteriorSlots_BIF S) (st : Fin 3) :
    Φ.adjust st (fun y => y) = id := by
  funext x
  have h : (Φ.stageQ st).starProjection ((Φ.stageQ st).starProjection x) =
      (Φ.stageQ st).starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
  simp [adjust, adjustmentMap, h]

end BoundaryInteriorSlots_BIF

inductive BoundaryStageSlot_BIF (D : BoundaryAugmentedData S Φ) (st : Fin 3) (Kj : ℕ)
    (Ξ sg cw : ℝ) : Type
  | active (O : Cfs15StageOutput (gafStageDim st) Kj Ξ cw (Φ.stageCloud st)
        (Φ.stageCloudEnlarged st) (D.stageRadius st sg) (D.stagePlane st)) :
      BoundaryStageSlot_BIF D st Kj Ξ sg cw
  | inactive (hcore : Φ.stageCore st = ∅) (henl : Φ.stageEnlargement st = ∅) :
      BoundaryStageSlot_BIF D st Kj Ξ sg cw

namespace BoundaryStageSlot_BIF

variable {D : BoundaryAugmentedData S Φ} {st : Fin 3} {Kj : ℕ} {Ξ sg cw : ℝ}

def map : BoundaryStageSlot_BIF D st Kj Ξ sg cw →
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
      BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)
  | .active O => O.ambient
  | .inactive _ _ => fun y => y

theorem stageCloud_eq_empty_of_inactive (hc : Φ.stageCore st = ∅)
    (he : Φ.stageEnlargement st = ∅) :
    Φ.stageCloud st = ∅ ∧ Φ.stageCloudEnlarged st = ∅ := by
  exact ⟨Set.image_eq_empty.mpr hc, Set.image_eq_empty.mpr he⟩

end BoundaryStageSlot_BIF

structure BoundaryGaf02Chain (D : BoundaryAugmentedData S Φ) (Kj : ℕ) (Ξ Sg eg c cw : Fin 3 → ℝ)
    (bcut bder κ : ℝ) : Type where
  numbers : (∀ j, 0 < Ξ j ∧ 0 < Sg j ∧ 128 * (Ξ j)⁻¹ * Sg j ≤ 1 / 5 ∧ 0 ≤ eg j ∧
      Sg j ≤ Ξ j / 10000 ∧ 0 ≤ cw j) ∧
    5 / 3 * Ξ 0 * Sg 0 < c 0 ∧ c 0 ≤ 1 / 512 ∧
    (5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0) < c 0 ∧
    c 0 ≤ 4 * κ / 5 ∧ c 0 ≤ 3 * Sg 1 / 10 ∧
    (c 0 + (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0)) < c 1 ∧ c 1 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) +
        Ξ 1 * (bder + c 0) + eg 1 + 2 * c 0) < c 1 ∧
    c 1 ≤ 4 * κ / 5 ∧ c 1 ≤ 3 * Sg 2 / 10 ∧
    (c 1 + (5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1)) < c 2 ∧ c 2 ≤ 1 / 512 ∧
    ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) +
        Ξ 2 * (bder + c 1) + eg 2 + 2 * c 1) < c 2
  slot : ∀ st, BoundaryStageSlot_BIF D st Kj (Ξ st) (Sg st) (cw st)
  cutoff_bindings :
    letI := inducedMetricSpace S.completion.metric
    (ContDiff ℝ ∞ (Φ.cutoff 0) ∧ (∀ z, Φ.cutoff 0 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres_BIF 0, dist p j < 200 * S.rho j ∧
          ‖S.circleEta_BIF j p‖ < 6) → Φ.cutoff 0 (S.boundaryOriginalMap p.val) = 1) ∧
      (∀ p : W.Carrier, S.boundaryOriginalMap p ∈ tsupport (Φ.cutoff 0) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 0,
          dist q j < 200 * S.rho j ∧ ‖S.circleEta_BIF j q‖ ≤ 13 / 2) ∧
      ∀ p : W.Carrier, ‖fderiv ℝ (Φ.cutoff 0) (S.boundaryOriginalMap p)‖ ≤ bcut / S.rho p) ∧
    (ContDiffOn ℝ ∞ (Φ.cutoff 1) {z | 0 < S.scaleMarker_BIF z} ∧
      (∀ z, Φ.cutoff 1 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres_BIF 1, dist p j < 100 * Δ * S.rho j ∧
          |S.edgeEta_BIF j p| < 6 * Δ ∧ S.edgeHeightRaw p < 6 * Δ) →
        Φ.cutoff 1 (Φ.adjust 0 (slot 0).map (S.boundaryOriginalMap p.val)) = 1) ∧
      (∀ p : W.Carrier, Φ.adjust 0 (slot 0).map (S.boundaryOriginalMap p) ∈ tsupport (Φ.cutoff 1) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 1,
          dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta_BIF j q| < 7 * Δ ∧
            S.edgeHeightRaw q < 7 * Δ) ∧
      ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < S.scaleMarker_BIF ((1 - t) • S.boundaryOriginalMap p +
          t • Φ.adjust 0 (slot 0).map (S.boundaryOriginalMap p)) ∧
        ‖fderiv ℝ (Φ.cutoff 1) ((1 - t) • S.boundaryOriginalMap p +
          t • Φ.adjust 0 (slot 0).map (S.boundaryOriginalMap p))‖ ≤ bcut / S.rho p) ∧
    (ContDiff ℝ ∞ (Φ.cutoff 2) ∧ (∀ z, Φ.cutoff 2 z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : W.pieceInterior ⊤, (∃ j ∈ S.stageCentres_BIF 2,
          dist p j < 1000000 * Δ * S.rho j ∧ |S.slimEta_BIF j p| < 6 * (10 ^ 5 * Δ)) →
        Φ.cutoff 2 (Φ.adjust 1 (slot 1).map (Φ.adjust 0 (slot 0).map
          (S.boundaryOriginalMap p.val))) = 1) ∧
      (∀ p : W.Carrier,
        Φ.adjust 1 (slot 1).map (Φ.adjust 0 (slot 0).map (S.boundaryOriginalMap p)) ∈
          tsupport (Φ.cutoff 2) →
        ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 2,
          dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta_BIF j q| < 7 * (10 ^ 5 * Δ)) ∧
      ∀ p : W.Carrier, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (Φ.cutoff 2) ((1 - t) • S.boundaryOriginalMap p +
          t • Φ.adjust 1 (slot 1).map (Φ.adjust 0 (slot 0).map (S.boundaryOriginalMap p)))‖ ≤
          bcut / S.rho p)

namespace BoundaryGaf02Chain

variable {D : BoundaryAugmentedData S Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)

def Ψ (st : Fin 3) : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) →
    BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  Φ.adjust st (C.slot st).map

def g₁ : W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  C.Ψ 0 ∘ S.boundaryOriginalMap

def g₂ : W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  C.Ψ 1 ∘ C.g₁

def E : W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  C.Ψ 2 ∘ C.g₂

def stage : Fin 4 → W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  ![S.boundaryOriginalMap, C.g₁, C.g₂, C.E]

def scale (p : W.Carrier) : ℝ :=
  S.scaleMarker_BIF (C.E p)

def height (p : W.Carrier) : ℝ :=
  S.heightCoord_BIF (C.E p)

def heightRatio (p : W.Carrier) : ℝ :=
  C.height p / C.scale p

def markerPair (i : Fin S.packet.cusp.count) (p : W.Carrier) : ℝ × ℝ :=
  augmentedBoundaryCoord_BC7C i (C.E p)

def cuspCore_BIF (i : Fin S.packet.cusp.count) : Set W.Carrier :=
  S.packet.toBoundaryCollarPacket.cuspCore_BCG6K i (fun k p => (C.markerPair k p).1)
    (fun k p => (C.markerPair k p).2)

def cuspFront_BIF (i : Fin S.packet.cusp.count) : Set W.Carrier :=
  S.packet.toBoundaryCollarPacket.cuspFront_BCG6K i (fun k p => (C.markerPair k p).1)
    (fun k p => (C.markerPair k p).2)

def cuspCores_BIF : Set W.Carrier :=
  ⋃ i, C.cuspCore_BIF i

theorem stage_zero : C.stage 0 = S.boundaryOriginalMap :=
  rfl

theorem E_eq : C.E = C.Ψ 2 ∘ C.Ψ 1 ∘ C.Ψ 0 ∘ S.boundaryOriginalMap :=
  rfl

theorem Ψ_eq_id_of_inactive (st : Fin 3) {hc : Φ.stageCore st = ∅}
    {he : Φ.stageEnlargement st = ∅} (h : C.slot st = .inactive hc he) : C.Ψ st = id := by
  rw [Ψ, h]
  exact Φ.adjust_id st

theorem markerPair_eq (i : Fin S.packet.cusp.count) (p : W.Carrier) :
    C.markerPair i p = ((C.E p (Sum.inr i)).fst 0, (C.E p (Sum.inr i)).snd) :=
  rfl

end BoundaryGaf02Chain

end DifferentialGeometry.Geometry.Collapse

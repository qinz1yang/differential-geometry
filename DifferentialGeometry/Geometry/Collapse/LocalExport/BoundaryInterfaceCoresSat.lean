module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceInhabitants

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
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
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

structure BoundaryInitialCoresSpecSat (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : BoundaryStageBases C) : Type extends BoundaryInitialCoresSpec C where
  face_saturated : ∀ st : Fin 3, st ≠ 1 → ∀ p ∈ Bs.source st, ∀ q ∈ Bs.source st,
    C.stageMap st q = C.stageMap st p →
    p ∉ interior ((⋃ k, core k) ∪ C.cuspCores) →
    q ∉ interior ((⋃ k, core k) ∪ C.cuspCores)

namespace BoundaryInitialCoresSpecSat

variable {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryStageBases C}
  (Z : BoundaryInitialCoresSpecSat C Bs)

theorem mem_M₁_of_stageMap_eq {st : Fin 3} (hst : st ≠ 1) {p q : W.Carrier}
    (hp : p ∈ Z.M₁) (hpX : p ∈ Bs.source st) (hqX : q ∈ Bs.source st)
    (hpq : C.stageMap st q = C.stageMap st p) : q ∈ Z.M₁ :=
  Z.face_saturated st hst p hpX q hqX hpq hp

theorem M₁_saturated (st : Fin 3) (hst : st ≠ 1) :
    Z.M₁ ∩ Bs.source st =
      Bs.source st ∩ C.stageMap st ⁻¹' (C.stageMap st '' (Z.M₁ ∩ Bs.source st)) := by
  ext q
  constructor
  · rintro ⟨hqM, hqX⟩
    exact ⟨hqX, q, ⟨hqM, hqX⟩, rfl⟩
  · rintro ⟨hqX, p, ⟨hpM, hpX⟩, hpq⟩
    exact ⟨Z.mem_M₁_of_stageMap_eq hst hpM hpX hqX hpq.symm, hqX⟩

end BoundaryInitialCoresSpecSat

def BoundaryInitialCoresSpec.toSat_of_source_empty
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryStageBases C}
    (ZC : BoundaryInitialCoresSpec C) (h : ∀ st, st ≠ 1 → Bs.source st = ∅) :
    BoundaryInitialCoresSpecSat C Bs where
  toBoundaryInitialCoresSpec := ZC
  face_saturated := fun st hst p hp => by
    rw [h st hst] at hp
    exact (notMem_empty p hp).elim

theorem BoundaryInitialCoresSpec.toSat_of_source_empty_toSpec
    {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryStageBases C}
    (ZC : BoundaryInitialCoresSpec C) (h : ∀ st, st ≠ 1 → Bs.source st = ∅) :
    (ZC.toSat_of_source_empty h).toBoundaryInitialCoresSpec = ZC :=
  rfl

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S S.emptySlots} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
  (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)
  (hz0 : letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.family.zero.centres = ∅)

def emptyInitialCoresSat : BoundaryInitialCoresSpecSat C (C.emptyBoundaryBases hc hF) :=
  (C.emptyInitialCores hz0).toSat_of_source_empty fun _ _ => rfl

theorem emptyInitialCoresSat_toSpec :
    (C.emptyInitialCoresSat hc hF hz0).toBoundaryInitialCoresSpec =
      C.emptyInitialCores hz0 :=
  rfl

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse

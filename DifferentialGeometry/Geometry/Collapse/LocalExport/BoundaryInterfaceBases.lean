import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceChain
import DifferentialGeometry.Topology.Attachment.Defs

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
    δn n B oM} {Φ : BoundaryInteriorSlots_BIF S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace BoundaryGaf02Chain

def stageMap (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) (st : Fin 3) :
    W.Carrier → BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count) :=
  fun p => Φ.stageProj st (C.E p)

end BoundaryGaf02Chain

structure BoundaryGaf02Bases (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) : Type where
  source : Fin 3 → Set W.Carrier
  isOpen_source : ∀ st, st ≠ 1 → IsOpen (source st)
  base : Fin 3 → Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))
  image_eq : ∀ st, C.stageMap st '' source st = base st
  circle_source_eq : source 0 = C.stageMap 0 ⁻¹' base 0
  edge_source_eq : source 1 = C.stageMap 1 ⁻¹' base 1 ∩ {p | C.heightRatio p ≤ 4 * Δ}
  slim_source_eq : source 2 = C.stageMap 2 ⁻¹' base 2
  circle_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 0, dist q j < 200 * S.rho j →
      ‖S.circleEta_BIF j q‖ ≤ 7 / 2 → q.val ∈ source 0
  edge_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 1, dist q j < 100 * Δ * S.rho j →
      |S.edgeEta_BIF j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q ≤ 7 / 2 * Δ → q.val ∈ interior (source 1)
  slim_original_subset :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 2, dist q j < 1000000 * Δ * S.rho j →
      |S.slimEta_BIF j q| ≤ 350000 * Δ → q.val ∈ source 2
  edge_entry :
    letI := inducedMetricSpace S.completion.metric
    ∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres_BIF 1, dist q j < 100 * Δ * S.rho j →
      |S.edgeEta_BIF j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q < 5 * Δ →
      C.heightRatio q.val ≤ 4 * Δ → q.val ∈ source 1
  heightRatio_continuous : Continuous C.heightRatio
  circle_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 0, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 0,
      dist q j < 200 * S.rho j ∧ ‖S.circleEta_BIF j q‖ < 401 / 100
  edge_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 1, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 1,
      dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta_BIF j q| < 401 / 100 * Δ ∧
        S.edgeHeightRaw q < 401 / 100 * Δ
  slim_localization :
    letI := inducedMetricSpace S.completion.metric
    ∀ p ∈ source 2, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres_BIF 2,
      dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta_BIF j q| < 401 / 100 * (10 ^ 5 * Δ)
  proper : ∀ st, ∀ Kc ⊆ base st, IsCompact Kc → IsCompact (source st ∩ C.stageMap st ⁻¹' Kc)
  rank_eq : ∀ st, ∀ p ∈ source st, Module.finrank ℝ (LinearMap.range
    ((mvfderiv W.model (C.stageMap st) p :
        TangentSpace W.model p →L[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) :
      TangentSpace W.model p →ₗ[ℝ] BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))) =
    gafStageDim st
  base_subset_zeroSet : ∀ st (O : Cfs15StageOutput (gafStageDim st) Kj (Ξ st) (cw st)
      (Φ.stageCloud st) (Φ.stageCloudEnlarged st) (D.stageRadius st (Sg st)) (D.stagePlane st)),
    C.slot st = .active O →
      base st ⊆ cfs15ZeroSet_C15 (Ξ st) (D.stageRadius st (Sg st)) (D.stagePlane st) O.hI
  inactive_empty : ∀ st (hc : Φ.stageCore st = ∅) (he : Φ.stageEnlargement st = ∅),
    C.slot st = .inactive hc he → source st = ∅ ∧ base st = ∅

namespace BoundaryGaf02Bases

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}

def fibre (Bs : BoundaryGaf02Bases C) (st : Fin 3)
    (y : BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count)) : Set W.Carrier :=
  Bs.source st ∩ C.stageMap st ⁻¹' {y}

end BoundaryGaf02Bases

structure BoundaryWholeFiberSpec (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ)
    (Bs : BoundaryGaf02Bases C) : Prop where
  circle_fibre : ∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)
  slim_fibre : ∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)
  edge_fibre : ∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
    Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
      Bs.fibre 1 y ∩ {p | C.heightRatio p = 4 * Δ}
  source_buffered : ∀ st, Bs.source st ⊆ {p | ENNReal.ofReal 10 < distanceToBoundary W g p}

structure BoundaryInitialCoresSpec (C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ) :
    Type where
  count : ℕ
  core : Fin count → Set W.Carrier
  centre : Fin count → W.pieceInterior ⊤
  centre_mem : ∀ k,
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    centre k ∈ S.family.zero.centres
  core_subset_ball : ∀ k,
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∃ hk : centre k ∈ S.family.zero.centres,
      core k ⊆ riemannianBallOf g (centre k).val (S.family.zero.zero (centre k) hk).radius
  zero_cover :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ z (hz : z ∈ S.family.zero.centres), ∃ k, centre k = z ∧
      ∀ q : W.pieceInterior ⊤, dist q z < 38 / 100 * (S.family.zero.zero z hz).radius →
        q.val ∈ interior (core k)
  isCompact_core : ∀ k, IsCompact (core k)
  pairwise_disjoint : Pairwise (Disjoint on core)
  face_type : ∀ k, Nonempty (frontier (core k) ≃ₜ Metric.sphere (0 : E3) 1) ∨
    Nonempty (frontier (core k) ≃ₜ Circle × Circle)

namespace BoundaryInitialCoresSpec

variable {C : BoundaryGaf02Chain D Kj Ξ Sg eg c cw bcut bder κ}

def union (ZC : BoundaryInitialCoresSpec C) : Set W.Carrier :=
  ⋃ k, ZC.core k

end BoundaryInitialCoresSpec

end DifferentialGeometry.Geometry.Collapse

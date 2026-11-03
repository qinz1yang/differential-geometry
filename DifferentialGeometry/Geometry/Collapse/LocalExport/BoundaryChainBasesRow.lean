module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEScaleB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts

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
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem chain_row :
    (∀ st : Fin 3, DP.toBoundaryAugmentedData.EnhancedPlaneSpecWithComparableRadii Γ Sg eg st) ∧
    ((∀ k : Fin 4, ContMDiff W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
        (C.toChain.stage k)) ∧
      (∀ (k : Fin 3) (p : W.Carrier),
        ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
      (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
            mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v))) ∧
    ((∀ (k : Fin 3) (q : W.pieceInterior ⊤) (m : S.MarkerIdx),
        S.rho (S.markerCentre m) < S.rho q / 16 →
        S.markerCLM m (C.toChain.stage k.succ q.val) = 0) ∧
      (∀ (k : Fin 4) (m : S.MarkerIdx) (p : W.pieceInterior ⊤),
        S.intCutoff (S.markerTag m) p = 0 →
        |blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
            (Sum.inl (S.markerTag m)) (C.toChain.stage k p.val)| ≤
          S.rho (S.markerCentre m) / 32) ∧
      (∀ (m : S.MarkerIdx) (p : W.pieceInterior ⊤),
        S.intCutoff (S.markerTag m) p = 0 →
        ∀ z ∈ segment ℝ (S.boundaryOriginalMap p.val) (C.toChain.E p.val),
        |blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
            (Sum.inl (S.markerTag m)) z| ≤ S.rho (S.markerCentre m) / 32)) ∧
    ((∀ p : W.Carrier, C.toChain.scale p = S.scaleMarker (C.toChain.g₁ p) ∧
        |C.toChain.scale p - S.rho p| < c 0 * S.rho p ∧ 0 < C.toChain.scale p) ∧
      (100 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) ∧
        ∀ p : W.Carrier, MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.scale p ∧
          |C.toChain.scale p - S.rho p| ≤
            100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * S.rho p ∧
          (∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
            100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v)) ∧
          0 < C.toChain.scale p)) ∧
    ((∀ (st : Fin 3) (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
        (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (t : S.IntTag),
        t ∉ S.stageTags st →
        (actualSlots S).adjust st a z (Sum.inl t) = z (Sum.inl t)) ∧
      (∀ (st : Fin 3) (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
        C.toChain.Ψ st z - z ∈ (actualSlots S).stageQ st)) ∧
    (Continuous C.toChain.heightRatio ∧
      ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ bder * Real.sqrt (g.inner p v v)) :=
  ⟨fun st => DP.spec st,
    ⟨C.stage_smooth, C.stage_error_lt, C.stage_derivative_lt⟩,
    ⟨C.small_marker_zero, C.prefix_am0, C.segment_am0⟩,
    ⟨C.scale_pos, C.scaleBlend_bounds⟩,
    ⟨fun st a z t ht => adjust_keeps_block S st a z t ht,
      fun st z => C.keeps_orthogonal_coordinates st z⟩,
    ⟨C.continuous_heightRatio, C.norm_mvfderiv_boundaryOriginalMap_le⟩⟩

theorem bases_row {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    ((∀ st : Fin 3, st ≠ 1 → IsOpen (Bs.source st)) ∧
      (∀ st : Fin 3, C.toChain.stageMap st '' Bs.source st = Bs.base st) ∧
      Bs.source 0 = C.toChain.stageMap 0 ⁻¹' Bs.base 0 ∧
      Bs.source 2 = C.toChain.stageMap 2 ⁻¹' Bs.base 2 ∧
      Bs.source 1 = C.toChain.stageMap 1 ⁻¹' Bs.base 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} ∧
      (∀ st : Fin 3, ∀ p ∈ Bs.source st, Module.finrank ℝ (LinearMap.range
        ((mvfderiv W.model (C.toChain.stageMap st) p :
          TangentSpace W.model p →L[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
          TangentSpace W.model p →ₗ[ℝ]
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) = gafStageDim st)) ∧
    ((∀ st : Fin 3, Bs.base st = Bs.later st '' Bs.nativeBase st) ∧
      (∀ (st : Fin 3) (p : W.Carrier),
        C.toChain.stageMap st p = Bs.later st (C.toChain.nativeStageMap st p)) ∧
      (∀ st : Fin 3, IsEmbedding (fun x : Bs.nativeBase st => Bs.later st x)) ∧
      (∀ st : Fin 3, InjOn (Bs.later st) (Bs.nativeBase st))) ∧
    (letI := inducedMetricSpace S.completion.metric;
      (∀ p ∈ Bs.source 0, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 0,
        dist q j < 200 * S.rho j ∧ ‖S.circleEta j q‖ < 401 / 100) ∧
      (∀ p ∈ Bs.source 1, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 1,
        dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta j q| < 401 / 100 * Δ ∧
          S.edgeHeightRaw q < 401 / 100 * Δ) ∧
      (∀ p ∈ Bs.source 2, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 2,
        dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta j q| < 401 / 100 * (10 ^ 5 * Δ))) ∧
    (letI := inducedMetricSpace S.completion.metric;
      (∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 0, dist q j < 200 * S.rho j →
        ‖S.circleEta j q‖ ≤ 7 / 2 → q.val ∈ Bs.source 0) ∧
      (∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 1, dist q j < 100 * Δ * S.rho j →
        |S.edgeEta j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q ≤ 7 / 2 * Δ →
          q.val ∈ interior (Bs.source 1)) ∧
      (∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 2, dist q j < 1000000 * Δ * S.rho j →
        |S.slimEta j q| ≤ 350000 * Δ → q.val ∈ Bs.source 2)) ∧
    ((∀ (st : Fin 3) (Kc : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))),
        Kc ⊆ Bs.base st → IsCompact Kc →
          IsCompact (Bs.source st ∩ C.toChain.stageMap st ⁻¹' Kc)) ∧
      (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
      (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
      (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
        Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
          Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
    (∀ st : Fin 3, Bs.source st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p}) :=
  ⟨⟨Bs.isOpen_source, Bs.image_eq, Bs.circle_source_eq, Bs.slim_source_eq, Bs.edge_source_eq,
      Bs.rank_eq⟩,
    ⟨Bs.split.base_eq, Bs.split.stageMap_eq_later_nativeStageMap, Bs.split.later_isEmbedding, Bs.later_injOn⟩,
    ⟨Bs.circle_localization, Bs.edge_localization, Bs.slim_localization⟩,
    ⟨Bs.circle_original_subset, Bs.edge_original_subset, Bs.slim_original_subset⟩,
    ⟨Bs.proper, WF.circle_fibre, WF.slim_fibre, WF.edge_fibre⟩,
    WF.source_buffered⟩

theorem row {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    (
      (∀ st : Fin 3, DP.toBoundaryAugmentedData.EnhancedPlaneSpecWithComparableRadii Γ Sg eg st) ∧
      ((∀ k : Fin 4, ContMDiff W.model
          𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
          (C.toChain.stage k)) ∧
        (∀ (k : Fin 3) (p : W.Carrier),
          ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
        (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
          ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
              mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v))) ∧
      ((∀ (k : Fin 3) (q : W.pieceInterior ⊤) (m : S.MarkerIdx),
          S.rho (S.markerCentre m) < S.rho q / 16 →
          S.markerCLM m (C.toChain.stage k.succ q.val) = 0) ∧
        (∀ (k : Fin 4) (m : S.MarkerIdx) (p : W.pieceInterior ⊤),
          S.intCutoff (S.markerTag m) p = 0 →
          |blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
              (Sum.inl (S.markerTag m)) (C.toChain.stage k p.val)| ≤
            S.rho (S.markerCentre m) / 32) ∧
        (∀ (m : S.MarkerIdx) (p : W.pieceInterior ⊤),
          S.intCutoff (S.markerTag m) p = 0 →
          ∀ z ∈ segment ℝ (S.boundaryOriginalMap p.val) (C.toChain.E p.val),
          |blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
              (Sum.inl (S.markerTag m)) z| ≤ S.rho (S.markerCentre m) / 32)) ∧
      ((∀ p : W.Carrier, C.toChain.scale p = S.scaleMarker (C.toChain.g₁ p) ∧
          |C.toChain.scale p - S.rho p| < c 0 * S.rho p ∧ 0 < C.toChain.scale p) ∧
        (100 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) ∧
          ∀ p : W.Carrier, MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.scale p ∧
            |C.toChain.scale p - S.rho p| ≤
              100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * S.rho p ∧
            (∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
              100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v)) ∧
            0 < C.toChain.scale p)) ∧
      ((∀ (st : Fin 3) (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →
            BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
          (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (t : S.IntTag),
          t ∉ S.stageTags st →
          (actualSlots S).adjust st a z (Sum.inl t) = z (Sum.inl t)) ∧
        (∀ (st : Fin 3) (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
          C.toChain.Ψ st z - z ∈ (actualSlots S).stageQ st)) ∧
      (Continuous C.toChain.heightRatio ∧
        ∀ (p : W.Carrier) (v : TangentSpace W.model p),
          ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ bder * Real.sqrt (g.inner p v v)) ) ∧
    (
      ((∀ st : Fin 3, st ≠ 1 → IsOpen (Bs.source st)) ∧
        (∀ st : Fin 3, C.toChain.stageMap st '' Bs.source st = Bs.base st) ∧
        Bs.source 0 = C.toChain.stageMap 0 ⁻¹' Bs.base 0 ∧
        Bs.source 2 = C.toChain.stageMap 2 ⁻¹' Bs.base 2 ∧
        Bs.source 1 = C.toChain.stageMap 1 ⁻¹' Bs.base 1 ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} ∧
        (∀ st : Fin 3, ∀ p ∈ Bs.source st, Module.finrank ℝ (LinearMap.range
          ((mvfderiv W.model (C.toChain.stageMap st) p :
            TangentSpace W.model p →L[ℝ]
              BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
            TangentSpace W.model p →ₗ[ℝ]
              BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) = gafStageDim st)) ∧
      ((∀ st : Fin 3, Bs.base st = Bs.later st '' Bs.nativeBase st) ∧
        (∀ (st : Fin 3) (p : W.Carrier),
          C.toChain.stageMap st p = Bs.later st (C.toChain.nativeStageMap st p)) ∧
        (∀ st : Fin 3, IsEmbedding (fun x : Bs.nativeBase st => Bs.later st x)) ∧
        (∀ st : Fin 3, InjOn (Bs.later st) (Bs.nativeBase st))) ∧
      (letI := inducedMetricSpace S.completion.metric;
        (∀ p ∈ Bs.source 0, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 0,
          dist q j < 200 * S.rho j ∧ ‖S.circleEta j q‖ < 401 / 100) ∧
        (∀ p ∈ Bs.source 1, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 1,
          dist q j < 100 * Δ * S.rho j ∧ |S.edgeEta j q| < 401 / 100 * Δ ∧
            S.edgeHeightRaw q < 401 / 100 * Δ) ∧
        (∀ p ∈ Bs.source 2, ∃ q : W.pieceInterior ⊤, q.val = p ∧ ∃ j ∈ S.stageCentres 2,
          dist q j < 1000000 * Δ * S.rho j ∧ |S.slimEta j q| < 401 / 100 * (10 ^ 5 * Δ))) ∧
      (letI := inducedMetricSpace S.completion.metric;
        (∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 0, dist q j < 200 * S.rho j →
          ‖S.circleEta j q‖ ≤ 7 / 2 → q.val ∈ Bs.source 0) ∧
        (∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 1, dist q j < 100 * Δ * S.rho j →
          |S.edgeEta j q| ≤ 7 / 2 * Δ → S.edgeHeightRaw q ≤ 7 / 2 * Δ →
            q.val ∈ interior (Bs.source 1)) ∧
        (∀ q : W.pieceInterior ⊤, ∀ j ∈ S.stageCentres 2, dist q j < 1000000 * Δ * S.rho j →
          |S.slimEta j q| ≤ 350000 * Δ → q.val ∈ Bs.source 2)) ∧
      ((∀ (st : Fin 3) (Kc : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))),
          Kc ⊆ Bs.base st → IsCompact Kc →
            IsCompact (Bs.source st ∩ C.toChain.stageMap st ⁻¹' Kc)) ∧
        (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
        (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
          Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
        (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
          Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
            Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
      (∀ st : Fin 3, Bs.source st ⊆ {p | ENNReal.ofReal 5 < distanceToBoundary W g p}) ) :=
  by
    constructor
    · exact C.chain_row
    · exact C.bases_row WF

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

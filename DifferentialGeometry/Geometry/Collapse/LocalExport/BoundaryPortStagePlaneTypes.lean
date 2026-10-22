import DifferentialGeometry.Geometry.Fibration.ActualStagePlaneTypes
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyEdgeApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortQuantitativeApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortPacketsResidualApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortActiveSupportPacket
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleGram
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCloudPackets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCloudPacketsApplications
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCloudPlaneCoherence
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortConstantComparison
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeComparisonList
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeConstantComparison
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeSupportLink
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstCloudCoverage
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstComparisonList
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphAssembly
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphEdgeGroup
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphTags
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphTagsScalar
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFullMarkerContributors
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMapBridge
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortHeightComparison
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortModelMarkerPlanes
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRawAlignment
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRetainedMarkerCloud
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSegmentLocalization
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimConstantComparison
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimDerivative
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageClouds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageFirstPruning
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageFirstTest
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageSmallMarkers
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageTargets
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSupportRows
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroConstantComparison
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeeting
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroMeetingTcp
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroRawTcp
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortZeroAdaptedPhysicalTest
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeight
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeSupportCount
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementStrictBCF2K

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricNC14_PLNt_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNt_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNt_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

def tcpTG_PLN_BAUGP
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (eg : ℝ)
    (Ψ : ℝ² → BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²)) (η : X → ℝ²)
    (c : X) : Prop :=
  ∀ x ∈ ball c (200 * ρ c), ‖η x‖ ≤ 8 →
    ‖(ρ c)⁻¹ • cgpGlobalMap_BAUGP P.toLocalPacketsOnB P.zero x - Ψ (η x)‖ < eg ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(ρ c)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap_BAUGP P.toLocalPacketsOnB P.zero) x w -
          fderiv ℝ Ψ (η x) (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        eg * Real.sqrt ((ρ c)⁻¹ ^ 2 * g.inner x w w)

def tcpNormalSpec_PLN_BAUGP
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (eg : ℝ)
    (W : Submodule ℝ (BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²))) (i q :
        X) :
    Prop :=
  let Pq := W.orthogonalProjectionOnto.comp
    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap_BAUGP P.toLocalPacketsOnB P.zero) q)
  Function.Surjective Pq ∧
  (∀ v, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap_BAUGP P.toLocalPacketsOnB P.zero) q v -
      (Pq v : BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)) ∧
  (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
    1 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
  ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)

open Classical in
structure FirstStagePlanes_PLN_BAUGP
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (Γ sg eg : ℝ) extends
    StagePlaneData_PLN X (BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²)) ℝ²
      P.toLocalPacketsOnB.circle.finite_centres.toFinset (gafCloud_BAUGP P.toLocalPacketsOnB P.zero
          0)
      (gafCloudEnlarged_BAUGP P.toLocalPacketsOnB P.zero 0) where
  Ac : P.toLocalPacketsOnB.circle.finite_centres.toFinset →
    CGPTag_BAUGP P.toLocalPacketsOnB P.zero → ℝ² →L[ℝ] ℝ²
  cc : P.toLocalPacketsOnB.circle.finite_centres.toFinset → CGPTag_BAUGP P.toLocalPacketsOnB P.zero
      → ℝ²
  A1 : P.toLocalPacketsOnB.circle.finite_centres.toFinset →
    CGPTag_BAUGP P.toLocalPacketsOnB P.zero → ℝ² →L[ℝ] ℝ
  c1 : P.toLocalPacketsOnB.circle.finite_centres.toFinset → CGPTag_BAUGP P.toLocalPacketsOnB P.zero
      → ℝ
  Bτ : P.toLocalPacketsOnB.circle.finite_centres.toFinset → ℝ² →L[ℝ] ℝ
  cτ : P.toLocalPacketsOnB.circle.finite_centres.toFinset → ℝ
  model_eq : ∀ a, model a = tcpModelGraph_BAUGP P.toLocalPacketsOnB P.zero a.1
    (tcpListedTags_BAUGP P.toLocalPacketsOnB P.zero a.1) (tcpListedEdges_BAUGP P.toLocalPacketsOnB
        a.1)
    (Ac a) (cc a) (A1 a) (c1 a) (Bτ a) (cτ a)
  prune_eq : ∀ a, prune a = blockRestrict (firstKeepTags_GAF5_BAUGP P.toLocalPacketsOnB P.zero (ρ
      a.1))
  coord_eq : ∀ a, coord a =
    cgpCircleCoord_BAUGP P.toLocalPacketsOnB a.1 ((Set.Finite.mem_toFinset _).mp a.2)
  model_bounds : ∀ a u, ‖fderiv ℝ (prune a ∘ model a) u‖ ≤ tcpGraphConst ∧
    ‖fderiv ℝ (fderiv ℝ (prune a ∘ model a)) u‖ ≤ tcpGraphConst
  model_tg : ∀ a, tcpTG_PLN_BAUGP P eg (prune a ∘ model a) (coord a) a.1
  rpre_spec : ∀ x : gafCloudEnlarged_BAUGP P.toLocalPacketsOnB P.zero 0,
    rpre x ∈ gafStageEnlargement_BAUGP P.toLocalPacketsOnB P.zero 0 ∧
      cgpProjMap_BAUGP P.toLocalPacketsOnB P.zero (gafStageTags_BAUGP P.toLocalPacketsOnB P.zero 0)
          (rpre x) =
        x.1
  pre_spec : ∀ x : gafCloud_BAUGP P.toLocalPacketsOnB P.zero 0,
    pre x ∈ ball (ref x).1 (200 * ρ (ref x).1) ∧ ‖coord (ref x) (pre x)‖ ≤ 7 ∧
      cgpProjMap_BAUGP P.toLocalPacketsOnB P.zero (gafStageTags_BAUGP P.toLocalPacketsOnB P.zero 0)
          (pre x) =
        x.1
  dimension : ∀ x ∈ gafCloud_BAUGP P.toLocalPacketsOnB P.zero 0,
    Module.finrank ℝ (toStagePlaneData_PLN.plane x) = gafStageDim 0 ∧
      toStagePlaneData_PLN.plane x ≤ gafStageQ_BAUGP P.toLocalPacketsOnB P.zero 0
  cloudy : ∀ sel : BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²) → X,
    (∀ x ∈ gafCloudEnlarged_BAUGP P.toLocalPacketsOnB P.zero 0,
      cgpProjMap_BAUGP P.toLocalPacketsOnB P.zero (gafStageTags_BAUGP P.toLocalPacketsOnB P.zero 0)
          (sel x) =
        x) →
    ∀ x ∈ gafCloud_BAUGP P.toLocalPacketsOnB P.zero 0,
      hausdorffEDist (gafCloudEnlarged_BAUGP P.toLocalPacketsOnB P.zero 0 ∩ ball x (sg * ρ (sel x)
          / Γ))
        ((AffineSubspace.mk' x (toStagePlaneData_PLN.plane x) :
            Set (BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²))) ∩
          ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))
  normal : ∀ x (hx : x ∈ gafCloud_BAUGP P.toLocalPacketsOnB P.zero 0),
    ∀ q, cgpGlobalMap_BAUGP P.toLocalPacketsOnB P.zero q = x →
      tcpNormalSpec_PLN_BAUGP P eg (toStagePlaneData_PLN.plane x) (ref ⟨x, hx⟩).1 q
  scale_zero : ∀ x ∈ gafCloud_BAUGP P.toLocalPacketsOnB P.zero 0,
    toStagePlaneData_PLN.plane x ≤ LinearMap.ker ((blockMarkerCLM
      (V := fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²)
      (cgpScaleTag_BAUGP P.toLocalPacketsOnB P.zero) :
        BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²) →L[ℝ] ℝ) :
      BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²) →ₗ[ℝ] ℝ)
  small_pp : ∀ x ∈ gafCloud_BAUGP P.toLocalPacketsOnB P.zero 0, ∀ q,
    cgpProjMap_BAUGP P.toLocalPacketsOnB P.zero (gafStageTags_BAUGP P.toLocalPacketsOnB P.zero 0)
        q = x →
    ∀ a : CGPMarkerIndex_BAUGP P.toLocalPacketsOnB,
      ρ (cgpMarkerCentre_BAUGP P.toLocalPacketsOnB a) < ρ q / 5 →
      toStagePlaneData_PLN.plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²)
        (cgpMarkerTag_BAUGP P.toLocalPacketsOnB P.zero a) :
          BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²) →L[ℝ] ℝ) :
        BlockSpace (fun _ : CGPTag_BAUGP P.toLocalPacketsOnB P.zero => ℝ²) →ₗ[ℝ] ℝ)

section Exits

variable {P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz U₁ U₂ Ue₁ Ue₂} {Γ sg eg : ℝ}

end Exits

end DifferentialGeometry.Geometry.Collapse

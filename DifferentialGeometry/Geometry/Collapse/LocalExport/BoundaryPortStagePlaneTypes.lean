module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageFirstPruning
public import DifferentialGeometry.Geometry.Fibration.StagePlaneData

@[expose] public section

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
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNt_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNt_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric
        𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

def stageGraphComparison
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (eg : ℝ)
    (Ψ : ℝ² → BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) (η : X → ℝ²)
    (c : X) : Prop :=
  ∀ x ∈ ball c (200 * ρ c), ‖η x‖ ≤ 8 →
    ‖(ρ c)⁻¹ • globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero x - Ψ (η x)‖ < eg ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(ρ c)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) x w -
          fderiv ℝ Ψ (η x) (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        eg * Real.sqrt ((ρ c)⁻¹ ^ 2 * g.inner x w w)

def stageNormalClauses
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (eg : ℝ)
    (W : Submodule ℝ (BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) (i q :
        X) :
    Prop :=
  let Pq := W.orthogonalProjectionOnto.comp
    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) q)
  Function.Surjective Pq ∧
  (∀ v, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) q v -
      (Pq v : BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)) ∧
  (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
    1 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
  ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)

open Classical in
structure FirstStagePlaneFamily
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (Γ sg eg : ℝ) extends
    StagePlaneData X (BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ℝ²
      P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset (stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero
          0)
      (stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0) where
  Ac : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset →
    BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ² →L[ℝ] ℝ²
  cc : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset → BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      → ℝ²
  scalarBlockLinearMap : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset →
    BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero → ℝ² →L[ℝ] ℝ
  c1 : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset → BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero
      → ℝ
  Bτ : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset → ℝ² →L[ℝ] ℝ
  cτ : P.toLocalChartFamilyWithEdgeFamilyOn.circle.finite_centres.toFinset → ℝ
  model_eq : ∀ a, model a = blockModelGraph P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1
    (listedBlockTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero a.1) (listedEdgeTags P.toLocalChartFamilyWithEdgeFamilyOn
        a.1)
    (Ac a) (cc a) (scalarBlockLinearMap a) (c1 a) (Bτ a) (cτ a)
  prune_eq : ∀ a, prune a = blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ
      a.1))
  coord_eq : ∀ a, coord a =
    circleCoord P.toLocalChartFamilyWithEdgeFamilyOn a.1 ((Set.Finite.mem_toFinset _).mp a.2)
  model_bounds : ∀ a u, ‖fderiv ℝ (prune a ∘ model a) u‖ ≤ tcpGraphConst ∧
    ‖fderiv ℝ (fderiv ℝ (prune a ∘ model a)) u‖ ≤ tcpGraphConst
  model_tg : ∀ a, stageGraphComparison P eg (prune a ∘ model a) (coord a) a.1
  rpre_spec : ∀ x : stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
    rpre x ∈ stageEnlargement P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 ∧
      projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
          (rpre x) =
        x.1
  pre_spec : ∀ x : stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
    pre x ∈ ball (ref x).1 (200 * ρ (ref x).1) ∧ ‖coord (ref x) (pre x)‖ ≤ 7 ∧
      projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
          (pre x) =
        x.1
  dimension : ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
    Module.finrank ℝ (toStagePlaneData.plane x) = gafStageDim 0 ∧
      toStagePlaneData.plane x ≤ stageTarget P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0
  cloudy : ∀ sel : BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) → X,
    (∀ x ∈ stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
      projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
          (sel x) =
        x) →
    ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
      hausdorffEDist (stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 ∩ ball x (sg * ρ (sel x)
          / Γ))
        ((AffineSubspace.mk' x (toStagePlaneData.plane x) :
            Set (BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) ∩
          ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))
  normal : ∀ x (hx : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0),
    ∀ q, globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q = x →
      stageNormalClauses P eg (toStagePlaneData.plane x) (ref ⟨x, hx⟩).1 q
  scale_zero : ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
    toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
      (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
      (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) :
        BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
      BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ)
  small_pp : ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0, ∀ q,
    projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
        q = x →
    ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) < ρ q / 5 →
      toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
        (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) :
          BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
        BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ)

section Exits

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz U₁ U₂ Ue₁ Ue₂} {Γ sg eg : ℝ}

end Exits

end DifferentialGeometry.Geometry.Collapse

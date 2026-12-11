module

public import DifferentialGeometry.Analysis.Calculus.FDeriv.Fixed
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortFirstGraphModel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortRetainedMarkerCloud
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortStageSmallMarkers
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageFirstPruning
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageOneCutoff
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneData

@[expose] public section

section SegmentLocalization
set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem globalBlockMap_marker_block
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (i : MarkerIndex L)
        (p : X) :
    blockVectorCLM (V := fun _ : BlockTag L Z => ℝ²) (markerTag L Z i)
        (globalBlockMap L Z p) =
        (ρ (markerCentre L i) * markerCutoff L i p) • blockCoord L Z
            (markerTag L Z i) p ∧
      blockMarkerCLM (V := fun _ : BlockTag L Z => ℝ²) (markerTag L Z i)
          (globalBlockMap L Z p) =
        ρ (markerCentre L i) * markerCutoff L i p := by
  rcases i with j | j | j <;> exact ⟨rfl, rfl⟩

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN
  LocalChartFamilyWithZeroModelsOn.instChartedN LocalChartFamilyWithZeroModelsOn.instMetricC

end DifferentialGeometry.Geometry.Collapse
end
end SegmentLocalization

section StageFirstPruning
set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end Generic

section Family

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)

open Classical in
def firstStageKeepTags (r : ℝ) : Finset (BlockTag L Z) :=
  Finset.univ.filter fun t => ∀ a : MarkerIndex L, markerTag L Z a = t →
    r / 2 < ρ (markerCentre L a)

open Classical in
theorem first_keep_own (j : L.circle.finite_centres.toFinset) :
    (.inl j : BlockTag L Z) ∈ firstStageKeepTags L Z (ρ j.1) := by
  rw [firstStageKeepTags, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun a ha => ?_⟩
  have hr := hρ j.1
  rcases a with j' | j' | j'
  · have hj : j' = j := Sum.inl_injective ha
    subst hj
    change ρ j'.1 / 2 < ρ j'.1
    linarith only [hr]
  · exact absurd ha (by simp [markerTag])
  · exact absurd ha (by simp [markerTag])

open Classical in
theorem first_keep_marker {r : ℝ} (a : MarkerIndex L)
    (ha : ρ (markerCentre L a) ≤ r / 2) : markerTag L Z a ∉
        firstStageKeepTags L Z r := by
  rw [firstStageKeepTags, Finset.mem_filter]
  rintro ⟨-, h⟩
  exact absurd (h a rfl) (not_lt.mpr ha)

open Classical in
theorem first_prune_marker {r : ℝ} (a : MarkerIndex L)
    (ha : ρ (markerCentre L a) ≤ r / 2) (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) :
    blockMarkerCLM (markerTag L Z a) (DifferentialGeometry.Geometry.Metric.blockRestrict (firstStageKeepTags L Z r) y) =
        0 := by
  rw [blockMarkerCLM_apply, DifferentialGeometry.Geometry.Metric.blockRestrict_apply, ite_eq_right (first_keep_marker L Z a
      ha)]
  rfl

open Classical in
theorem first_prune_global_map (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hΛ200 : Λ * 200 ≤ 1 / 4) {i x : X}
    (hx : x ∈ ball i (200 * ρ i)) :
    DifferentialGeometry.Geometry.Metric.blockRestrict (firstStageKeepTags L Z (ρ i)) (globalBlockMap L Z x) =
        globalBlockMap L Z x := by
  refine PiLp.ext fun t => ?_
  rw [DifferentialGeometry.Geometry.Metric.blockRestrict_apply]
  split_ifs with ht
  · rfl
  · rw [firstStageKeepTags, Finset.mem_filter] at ht
    push Not at ht
    obtain ⟨a, rfl, ha⟩ := ht (Finset.mem_univ _)
    have hcut : markerCutoff L a x = 0 := by
      by_contra hne
      have h1 := ratio_bounds_of_cutoff_ne_zero L hΔ hΛ hsmall a x hne
      have h2 := scale_mem_of_dist_lt L.lipschitz_scale hΛ (hρ i) (mem_ball.mp hx) hΛ200
      have hri := hρ i
      linarith only [hri, ha, h1.2, h2.1]
    have hb := globalBlockMap_marker_block L Z a x
    rw [hcut, mul_zero, zero_smul] at hb
    rw [blockVectorCLM_apply] at hb
    rw [blockMarkerCLM_apply] at hb
    symm
    apply WithLp.ofLp_injective
    exact Prod.ext hb.1 hb.2

open Classical in
theorem first_prune_mvfderiv (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4) (hΛ200 : Λ * 200 ≤ 1 / 4) {i x : X}
    (hx : x ∈ ball i (200 * ρ i)) (w : TangentSpace 𝓘(ℝ, E3) x) :
    DifferentialGeometry.Geometry.Metric.blockRestrict (firstStageKeepTags L Z (ρ i)) (mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z)
        x w) =
      mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) x w :=
  clm_mvfderiv_eq_of_eventually_eq _
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy =>
      first_prune_global_map L Z hΔ hΛ hsmall hΛ200 hy) w

end Family

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN
  LocalChartFamilyWithZeroModelsOn.instChartedN LocalChartFamilyWithZeroModelsOn.instMetricC

end Packets

end DifferentialGeometry.Geometry.Collapse
end
end StageFirstPruning

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN
  LocalChartFamilyWithZeroModelsOn.instChartedN LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {U₁ U₂ Ue₁ Ue₂ : Set X}

def stageGraphComparison
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (eg : ℝ)
    (Ψ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) (η : X → ℝ²)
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
    (W : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) (i q :
        X) :
    Prop :=
  let Pq := W.orthogonalProjectionOnto.comp
    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) q)
  Function.Surjective Pq ∧
  (∀ v, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero) q v -
      (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)) ∧
  (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
    1 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
  ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)

open Classical in
structure FirstStagePlaneFamily
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        ζ Λz U₁ U₂ Ue₁ Ue₂) (Γ sg eg : ℝ) extends
    StagePlaneData X (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)) ℝ²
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
  prune_eq : ∀ a, prune a = DifferentialGeometry.Geometry.Metric.blockRestrict (firstStageKeepTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero (ρ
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
  cloudy : ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) → X,
    (∀ x ∈ stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
      projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
          (sel x) =
        x) →
    ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
      hausdorffEDist (stageCloudEnlarged P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0 ∩ ball x (sg * ρ (sel x)
          / Γ))
        ((AffineSubspace.mk' x (toStagePlaneData.plane x) :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²))) ∩
          ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))
  normal : ∀ x (hx : x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0),
    ∀ q, globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero q = x →
      stageNormalClauses P eg (toStagePlaneData.plane x) (ref ⟨x, hx⟩).1 q
  scale_zero : ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0,
    toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
      (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
      (scaleBlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ)
  small_pp : ∀ x ∈ stageCloud P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0, ∀ q,
    projectedGlobalMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero (stageTags P.toLocalChartFamilyWithEdgeFamilyOn P.zero 0)
        q = x →
    ∀ a : MarkerIndex P.toLocalChartFamilyWithEdgeFamilyOn,
      ρ (markerCentre P.toLocalChartFamilyWithEdgeFamilyOn a) < ρ q / 5 →
      toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²)
        (markerTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero a) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag P.toLocalChartFamilyWithEdgeFamilyOn P.zero => ℝ²) →ₗ[ℝ] ℝ)

section Exits

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz U₁ U₂ Ue₁ Ue₂} {Γ sg eg : ℝ}

end Exits

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Collapse.Fibration.FirstGraphData
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageFirstPruning
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneData

@[expose] public section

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

def tangentGraphApproximation
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (eg : ℝ)
    (Ψ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (η : X → ℝ²)
    (c : X) : Prop :=
  ∀ x ∈ ball c (200 * ρ c), ‖η x‖ ≤ 8 →
    ‖(ρ c)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero x - Ψ (η x)‖ < eg ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(ρ c)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) x w -
          fderiv ℝ Ψ (η x) (mvfderiv 𝓘(ℝ, E3) η x w)‖ ≤
        eg * Real.sqrt ((ρ c)⁻¹ ^ 2 * g.inner x w w)

def tcpNormalSpec
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (eg : ℝ)
    (W : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (i q : X) :
    Prop :=
  let Pq := W.orthogonalProjectionOnto.comp
    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q)
  Function.Surjective Pq ∧
  (∀ v, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
      (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)) ∧
  (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
    1 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
  ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)

def egpNormalSpec
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (eg : ℝ)
    (W : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (i q : X) :
    Prop :=
  (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
    ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
      W.starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
  (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
    ‖W.starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
  (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
    1 / 2 ≤ ‖W.starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
      (cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
  (∀ k ∈ W, ∃ w : TangentSpace 𝓘(ℝ, E3) q,
    W.starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)

def sgpNormalSpec
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (eg : ℝ)
    (W : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) (i q : X) :
    Prop :=
  let Pq := W.orthogonalProjectionOnto.comp ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
    (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
  Function.Surjective Pq ∧
  (∀ v, ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤
    eg * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)) ∧
  (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
    1 / 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
  ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner q v v)

open Classical in
structure FirstStagePlanes
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (Γ sg eg : ℝ) extends
    StagePlaneData X (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ℝ²
      P.toLocalChartFamily.circle.finite_centres.toFinset (gafCloud P.toLocalChartFamily P.zero 0)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 0) where
  Ac : P.toLocalChartFamily.circle.finite_centres.toFinset →
    GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ² →L[ℝ] ℝ²
  cc : P.toLocalChartFamily.circle.finite_centres.toFinset → GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ²
  scalarLinearCoefficient : P.toLocalChartFamily.circle.finite_centres.toFinset →
    GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ² →L[ℝ] ℝ
  c1 : P.toLocalChartFamily.circle.finite_centres.toFinset → GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ
  Bτ : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ² →L[ℝ] ℝ
  cτ : P.toLocalChartFamily.circle.finite_centres.toFinset → ℝ
  model_eq : ∀ a, model a = tcpModelGraph P.toLocalChartFamily P.zero a.1
    (tcpListedTags P.toLocalChartFamily P.zero a.1) (tcpListedEdges P.toLocalChartFamily a.1)
    (Ac a) (cc a) (scalarLinearCoefficient a) (c1 a) (Bτ a) (cτ a)
  prune_eq : ∀ a, prune a = DifferentialGeometry.Geometry.Metric.blockRestrict (firstKeepTags P.toLocalChartFamily P.zero (ρ a.1))
  coord_eq : ∀ a, coord a =
    cgpCircleCoord P.toLocalChartFamily a.1 ((Set.Finite.mem_toFinset _).mp a.2)
  model_bounds : ∀ a u, ‖fderiv ℝ (prune a ∘ model a) u‖ ≤ tcpGraphConst ∧
    ‖fderiv ℝ (fderiv ℝ (prune a ∘ model a)) u‖ ≤ tcpGraphConst
  model_tg : ∀ a, tangentGraphApproximation P eg (prune a ∘ model a) (coord a) a.1
  rpre_spec : ∀ x : gafCloudEnlarged P.toLocalChartFamily P.zero 0,
    rpre x ∈ gafStageEnlargement P.toLocalChartFamily P.zero 0 ∧
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) (rpre x) =
        x.1
  pre_spec : ∀ x : gafCloud P.toLocalChartFamily P.zero 0,
    pre x ∈ ball (ref x).1 (200 * ρ (ref x).1) ∧ ‖coord (ref x) (pre x)‖ ≤ 7 ∧
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) (pre x) =
        x.1
  dimension : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
    Module.finrank ℝ (toStagePlaneData.plane x) = gafStageDim 0 ∧
      toStagePlaneData.plane x ≤ gafStageQ P.toLocalChartFamily P.zero 0
  cloudy : ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
    (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) (sel x) =
        x) →
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩ ball x (sg * ρ (sel x) / Γ))
        ((AffineSubspace.mk' x (toStagePlaneData.plane x) :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))
  normal : ∀ x (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 0),
    ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      tcpNormalSpec P eg (toStagePlaneData.plane x) (ref ⟨x, hx⟩).1 q
  scale_zero : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
    toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
      (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpScaleTag P.toLocalChartFamily P.zero) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)
  small_pp : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q = x →
    ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
      toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)

open Classical in
structure EdgeStagePlanes
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (Γ sg eg : ℝ) extends
    StagePlaneData X (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ℝ
      P.toLocalChartFamily.edge.finite_centres.toFinset (gafCloud P.toLocalChartFamily P.zero 1)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 1) where
  sgn : P.toLocalChartFamily.edge.finite_centres.toFinset → GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ
  trans : P.toLocalChartFamily.edge.finite_centres.toFinset →
    GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ
  model_eq : ∀ a, model a = egpModelGraph P.toLocalChartFamily P.zero a.1 (sgn a) (trans a)
  prune_eq : ∀ a, prune a = ContinuousLinearMap.id ℝ _
  coord_eq : ∀ a, coord a = P.edge.coord a.1
  sgn_le : ∀ a t, |sgn a t| ≤ 1
  model_bounds : ∀ a u, ‖fderiv ℝ (prune a ∘ model a) u‖ ≤ egpGraphConst ∧
    ‖fderiv ℝ (fderiv ℝ (prune a ∘ model a)) u‖ ≤ egpGraphConst
  model_lower : ∀ a u (v : ℝ), ‖v‖ ≤ ‖fderiv ℝ (prune a ∘ model a) u v‖
  model_mem_Q : ∀ a u, DifferentialGeometry.Geometry.Metric.blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
    ((prune a ∘ model a) u) = (prune a ∘ model a) u
  model_tg : ∀ a, ∀ x ∈ ball a.1 (100 * Δ * ρ a.1), |coord a x| ≤ 8 * Δ →
    cgpHeight P.toLocalChartFamily x ≤ 8 * Δ →
    ‖(ρ a.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) x -
        (prune a ∘ model a) (coord a x)‖ < eg ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ a.1)⁻¹ ^ 2 * g.inner x w w = 1 →
      ‖(ρ a.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) x w -
        fderiv ℝ (prune a ∘ model a) (coord a x) (mvfderiv 𝓘(ℝ, E3) (coord a) x w)‖ < eg
  rpre_spec : ∀ x : gafCloudEnlarged P.toLocalChartFamily P.zero 1,
    rpre x ∈ gafStageEnlargement P.toLocalChartFamily P.zero 1 ∧
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) (rpre x) =
        x.1
  pre_spec : ∀ x : gafCloud P.toLocalChartFamily P.zero 1,
    pre x ∈ ball (ref x).1 (100 * Δ * ρ (ref x).1) ∧ |coord (ref x) (pre x)| ≤ 7 * Δ ∧
      cgpHeight P.toLocalChartFamily (pre x) ≤ 7 * Δ ∧
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) (pre x) =
        x.1
  dimension : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
    Module.finrank ℝ (toStagePlaneData.plane x) = gafStageDim 1 ∧
      toStagePlaneData.plane x ≤ gafStageQ P.toLocalChartFamily P.zero 1
  cloudy : ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
    (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) (sel x) =
        x) →
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 1 ∩ ball x (sg * ρ (sel x) / Γ))
        ((AffineSubspace.mk' x (toStagePlaneData.plane x) :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))
  normal : ∀ x (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 1), ∀ q : X,
    cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
      egpNormalSpec P eg (toStagePlaneData.plane x) (ref ⟨x, hx⟩).1 q
  small_pp : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q = x →
    ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
      toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)

open Classical in
structure SlimStagePlanes
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (Γ sg eg : ℝ) extends
    StagePlaneData X (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ℝ
      P.toLocalChartFamily.slim.finite_centres.toFinset (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) where
  sgn : P.toLocalChartFamily.slim.finite_centres.toFinset → X → ℝ
  trans : P.toLocalChartFamily.slim.finite_centres.toFinset → X → ℝ
  zsgn : P.toLocalChartFamily.slim.finite_centres.toFinset → X → ℝ
  ztrans : P.toLocalChartFamily.slim.finite_centres.toFinset → X → ℝ
  model_eq : ∀ a, model a = sgpFullGraph P.toLocalChartFamily P.zero a (sgn a) (trans a) (zsgn a)
    (ztrans a)
  prune_eq : ∀ a, prune a = ContinuousLinearMap.id ℝ _
  coord_eq : ∀ a, coord a = (P.slim.centre a.1 ((Set.Finite.mem_toFinset _).mp a.2)).coord
  sgn_le : ∀ a j, |sgn a j| ≤ 1
  zsgn_le : ∀ a k, |zsgn a k| ≤ 1
  model_bounds : ∀ a u, ‖fderiv ℝ (prune a ∘ model a) u‖ ≤ sgpGraphBound ∧
    ‖fderiv ℝ (fderiv ℝ (prune a ∘ model a)) u‖ ≤ sgpGraphBound
  model_mem_Q : ∀ a u, DifferentialGeometry.Geometry.Metric.blockRestrict (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
    ((prune a ∘ model a) u) = (prune a ∘ model a) u
  model_tg : ∀ a, ∀ x ∈ ball a.1 (10 ^ 6 * Δ * ρ a.1), |coord a x| ≤ 8 * 10 ^ 5 * Δ →
    ‖(ρ a.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        (prune a ∘ model a) (coord a x)‖ < eg ∧
    ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(ρ a.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
        fderiv ℝ (prune a ∘ model a) (coord a x) (mvfderiv 𝓘(ℝ, E3) (coord a) x w)‖ ≤
      eg * Real.sqrt ((ρ a.1)⁻¹ ^ 2 * g.inner x w w)
  rpre_spec : ∀ x : gafCloudEnlarged P.toLocalChartFamily P.zero 2,
    rpre x ∈ gafStageEnlargement P.toLocalChartFamily P.zero 2 ∧
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) (rpre x) =
        x.1
  pre_spec : ∀ x : gafCloud P.toLocalChartFamily P.zero 2,
    pre x ∈ ball (ref x).1 (10 ^ 6 * Δ * ρ (ref x).1) ∧
      |coord (ref x) (pre x)| ≤ 7 * (10 ^ 5 * Δ) ∧
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) (pre x) =
        x.1
  dimension : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
    Module.finrank ℝ (toStagePlaneData.plane x) = gafStageDim 2 ∧
      toStagePlaneData.plane x ≤ gafStageQ P.toLocalChartFamily P.zero 2
  cloudy : ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
    (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) (sel x) =
        x) →
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 2 ∩ ball x (sg * ρ (sel x) / Γ))
        ((AffineSubspace.mk' x (toStagePlaneData.plane x) :
            Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
          ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))
  normal : ∀ x (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2),
    ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x →
      sgpNormalSpec P eg (toStagePlaneData.plane x) (ref ⟨x, hx⟩).1 q
  small_pp : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
    cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q = x →
    ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
      ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
      toStagePlaneData.plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero a) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)

section Exits

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
  e T V vs ζ Λz} {Γ sg eg : ℝ}

theorem FirstStagePlanes.to_first_test_pps (A : FirstStagePlanes P Γ sg eg) :
    ∃ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      Module.finrank ℝ (plane x) = gafStageDim 0 ∧
        plane x ≤ gafStageQ P.toLocalChartFamily P.zero 0) ∧
    (∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 0) (sel x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
            ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      let Pq := (plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      plane x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpScaleTag P.toLocalChartFamily P.zero) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)  :=
  by
    refine ⟨A.toStagePlaneData.plane, A.dimension, A.cloudy, ?_, A.scale_zero, A.small_pp⟩
    intro x hx
    refine ⟨A.ref ⟨x, hx⟩, ?_⟩
    intro q hq
    rw [← tcpNormalSpec]
    exact A.normal x hx q hq

theorem EdgeStagePlanes.to_edge_test_pp (A : EdgeStagePlanes P Γ sg eg) :
    ∃ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      Module.finrank ℝ (plane x) = gafStageDim 1 ∧
        plane x ≤ gafStageQ P.toLocalChartFamily P.zero 1) ∧
    (∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 1) (sel x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 1 ∩
            ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(plane x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
        (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
          1 / 2 ≤ ‖(plane x).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
        (∀ k ∈ plane x, ∃ w : TangentSpace 𝓘(ℝ, E3) q,
            (plane x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)  :=
  by
    refine ⟨(A.toStagePlaneData).plane, A.dimension, A.cloudy, ?_, A.small_pp⟩
    intro x hx
    let i := A.ref ⟨x, hx⟩
    refine ⟨i.1, (Set.Finite.mem_toFinset P.toLocalChartFamily.edge.finite_centres).mp i.2, ?_⟩
    intro q hq
    rw [← egpNormalSpec]
    exact A.normal x hx q hq

theorem SlimStagePlanes.to_slim_test_pp (A : SlimStagePlanes P Γ sg eg) :
    ∃ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      Module.finrank ℝ (plane x) = gafStageDim 2 ∧
        plane x ≤ gafStageQ P.toLocalChartFamily P.zero 2) ∧
    (∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 2) (sel x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 2 ∩
            ball x (sg * ρ (sel x) / Γ))
          ((AffineSubspace.mk' x (plane x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
        x →
      let Pq := (plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤
        eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)  :=
  by
    refine ⟨A.toStagePlaneData.plane, A.dimension, A.cloudy, ?_, A.small_pp⟩
    intro x hx
    refine ⟨A.ref ⟨x, hx⟩, ?_⟩
    intro q hq
    rw [← sgpNormalSpec]
    exact A.normal x hx q hq

end Exits

end DifferentialGeometry.Geometry.Collapse

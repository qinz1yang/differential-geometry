import DifferentialGeometry.Geometry.Fibration.StageEdgePlanes
import DifferentialGeometry.Geometry.Fibration.StageSlimPlanes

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

local instance instMetricNC14_PLNa {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNa {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNa {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

open Classical in
theorem FirstStagePlanes.model_graph_properties
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes P Γ sg eg)
    (a : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ContDiff ℝ ∞ (A.prune a ∘ A.model a) ∧
    (∀ u, (A.prune a ∘ A.model a) u (.inl a) = WithLp.toLp 2 (u, 1)) ∧
    (∀ u, ‖fderiv ℝ (A.prune a ∘ A.model a) u‖ ≤ tcpGraphConst ∧
      ‖fderiv ℝ (fderiv ℝ (A.prune a ∘ A.model a)) u‖ ≤ tcpGraphConst) ∧
    tangentGraphApproximation P eg (A.prune a ∘ A.model a) (A.coord a) a.1 ∧
    (∀ u v, blockMarkerCLM (cgpScaleTag P.toLocalChartFamily P.zero)
      (fderiv ℝ (A.prune a ∘ A.model a) u v) = 0) ∧
    ∀ c : RetainedMarkerIndex P.toLocalChartFamily,
      ρ (cgpMarkerCentre P.toLocalChartFamily c) ≤ ρ a.1 / 2 → ∀ u v,
      blockMarkerCLM (cgpMarkerTag P.toLocalChartFamily P.zero c)
        (fderiv ℝ (A.prune a ∘ A.model a) u v) = 0 := by
  have hsm := contDiff_tcpModelGraph P.toLocalChartFamily P.zero a.1
    (tcpListedTags P.toLocalChartFamily P.zero a.1) (tcpListedEdges P.toLocalChartFamily a.1)
    (A.Ac a) (A.cc a) (A.scalarLinearCoefficient a) (A.c1 a) (A.Bτ a) (A.cτ a)
  have hd := hsm.differentiable (by simp)
  have hD : ∀ u, fderiv ℝ (A.prune a ∘ A.model a) u = (A.prune a).comp (fderiv ℝ (A.model a) u) :=
    fun u => by
      rw [fderiv_comp u (A.prune a).differentiableAt (by rw [A.model_eq a]; exact hd u),
        (A.prune a).fderiv]
  refine ⟨(A.prune a).contDiff.comp (by rw [A.model_eq a]; exact hsm), fun u => ?_,
    A.model_bounds a, A.model_tg a, fun u v => ?_, fun c hc u v => ?_⟩
  · change A.prune a (A.model a u) (.inl a) = _
    rw [A.prune_eq a, A.model_eq a, blockRestrict_apply,
      ite_eq_left (firstKeep_own P.toLocalChartFamily P.zero a)]
    exact tcpModelGraph_own _ _ _ _ _ _ _ _ _ _ _ a rfl u
  · rw [hD, ContinuousLinearMap.comp_apply, A.prune_eq a, blockMarkerCLM_apply,
      blockRestrict_apply]
    split_ifs
    · rw [A.model_eq a, tcpModelGraph_scale_fderiv]
      rfl
    · rfl
  · rw [hD, ContinuousLinearMap.comp_apply, A.prune_eq a]
    exact firstPrune_marker P.toLocalChartFamily P.zero c hc _

theorem FirstStagePlanes.stage_plane_inputs
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : FirstStagePlanes P Γ sg eg) (x₀ : X) :
    (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        (A.rsel x₀ x) = x) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      A.plane x ≤ gafStageQ P.toLocalChartFamily P.zero 0) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        A.plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) :=
  ⟨A.toStagePlaneData.rsel_spec x₀ _ fun x => (A.rpre_spec x).2,
    fun x hx => (A.dimension x hx).2, A.small_pp⟩

theorem EdgeStagePlanes.stage_plane_inputs
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : EdgeStagePlanes P Γ sg eg) (x₀ : X) :
    (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (A.rsel x₀ x) = x) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      A.plane x ≤ gafStageQ P.toLocalChartFamily P.zero 1) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        A.plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) :=
  ⟨A.toStagePlaneData.rsel_spec x₀ _ fun x => (A.rpre_spec x).2,
    fun x hx => (A.dimension x hx).2, A.small_pp⟩

theorem SlimStagePlanes.stage_plane_inputs
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Γ sg eg : ℝ} (A : SlimStagePlanes P Γ sg eg) (x₀ : X) :
    (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (A.rsel x₀ x) = x) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      A.plane x ≤ gafStageQ P.toLocalChartFamily P.zero 2) ∧
    ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q = x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        A.plane x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) :=
  ⟨A.toStagePlaneData.rsel_spec x₀ _ fun x => (A.rpre_spec x).2,
    fun x hx => (A.dimension x hx).2, A.small_pp⟩

end C14

end DifferentialGeometry.Geometry.Collapse

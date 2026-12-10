module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Collapse.Fibration.MarkerPlateau

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

theorem first (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1))
    (hηp : ‖cgpCircleCoord P.toLocalChartFamily i.1 ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 7) :
    (∀ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      (closedBall y (80 * (Ξ 0)⁻¹ * (S 0 * ρ (C.toChain.sel 0 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p)
          (8 * (Ξ 0)⁻¹ * (S 0 * ρ (C.toChain.sel 0 (cgpProjMap P.toLocalChartFamily P.zero
              (gafStageTags P.toLocalChartFamily P.zero 0) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) y = ρ i.1 ∧
        C.toChain.plane 0 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex
            P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        p)
        (S 0 * ρ (C.toChain.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
            P.toLocalChartFamily P.zero 0) p))),
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) ((C.toChain.slot 0).map z) = ρ i.1 :=
  C.toChain.marker_eq_on_tube_circle C.planes₀ C.x₀ C.sel_eq.1 C.plane_eq.1 (C.rough.sigma_le 0).le i
    hpi hηp

theorem edge (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hηp : |P.edge.coord i.1 p| ≤ 7 * Δ)
    (htp : cgpHeight P.toLocalChartFamily p ≤ 7 * Δ) :
    (∀ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      (closedBall y (80 * (Ξ 1)⁻¹ * (S 1 * ρ (C.toChain.sel 1 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p)
          (8 * (Ξ 1)⁻¹ * (S 1 * ρ (C.toChain.sel 1 (cgpProjMap P.toLocalChartFamily P.zero
              (gafStageTags P.toLocalChartFamily P.zero 1) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) y = ρ i.1 ∧
        C.toChain.plane 1 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex
            P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        p)
        (S 1 * ρ (C.toChain.sel 1 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
            P.toLocalChartFamily P.zero 1) p))),
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) ((C.toChain.slot 1).map z) = ρ
              i.1 :=
  C.toChain.edge C.planes₁ C.x₀ C.sel_eq.2.1 C.plane_eq.2.1 (C.rough.sigma_le 1).le i
    hpi hηp htp

theorem slim (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hηp : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 * (10 ^ 5 * Δ)) :
    (∀ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      (closedBall y (80 * (Ξ 2)⁻¹ * (S 2 * ρ (C.toChain.sel 2 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p)
          (8 * (Ξ 2)⁻¹ * (S 2 * ρ (C.toChain.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
              (gafStageTags P.toLocalChartFamily P.zero 2) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) y = ρ i.1 ∧
        C.toChain.plane 2 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex
            P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        p)
        (S 2 * ρ (C.toChain.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
            P.toLocalChartFamily P.zero 2) p))),
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) ((C.toChain.slot 2).map z) = ρ
              i.1 :=
  C.toChain.slim C.planes₂ C.x₀ C.sel_eq.2.2 C.plane_eq.2.2 (C.rough.sigma_le 2).le i
    hpi hηp

theorem first_plateau (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) (C.E p) = ρ i.1 :=
  (C.toChain.first_plateau C.planes₀ C.x₀ C.sel_eq.1 C.plane_eq.1
    (C.rough.sigma_le 0).le i hpi hη).2.2.2

theorem edge_plateau (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hη : |P.edge.coord i.1 p| < 6 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 6 * Δ) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) (C.E p) = ρ i.1 :=
  (C.toChain.edge_plateau C.planes₁ C.x₀ C.sel_eq.2.1 C.plane_eq.2.1
    (C.rough.sigma_le 1).le i hpi hη ht).2.2.2

theorem slim_plateau (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) (C.E p) = ρ i.1 :=
  (C.toChain.slim_plateau C.planes₂ C.x₀ C.sel_eq.2.2 C.plane_eq.2.2
    (C.rough.sigma_le 2).le i hpi hη).2.2

theorem plateau_markers (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (p : X) :
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) →
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6 →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) (C.E p) = ρ
          i.1) ∧
    (∀ i : P.toLocalChartFamily.edge.finite_centres.toFinset, p ∈ ball i.1 (100 * Δ * ρ i.1) →
      |P.edge.coord i.1 p| < 6 * Δ → cgpHeight P.toLocalChartFamily p < 6 * Δ →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl i)))
          (C.E p) = ρ i.1) ∧
    ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset, p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 6 * (10 ^ 5 * Δ) →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) (C.E
          p) = ρ i.1 :=
  ⟨fun i hpi hη => C.first_plateau i hpi hη,
    fun i hpi hη ht => C.edge_plateau i hpi hη ht,
    fun i hpi hη => C.slim_plateau i hpi hη⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

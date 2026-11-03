module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimFibres
public import DifferentialGeometry.Geometry.Fibration.StageChainCircleCharts

@[expose] public section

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem bijOn_invOn_of_chart {H E : Type*} (κ : H → E) (ψ : E → H) (A : Set H) (B : Set E)
    (hin : ∀ b ∈ B, ψ b ∈ A ∧ κ (ψ b) = b) (hout : ∀ y ∈ A, κ y ∈ B ∧ ψ (κ y) = y) :
    BijOn κ A B ∧ InvOn ψ κ A B ∧ MapsTo ψ B A := by
  refine ⟨⟨fun y hy => (hout y hy).1, fun y₁ h₁ y₂ h₂ h => ?_, fun b hb =>
    ⟨ψ b, (hin b hb).1, (hin b hb).2⟩⟩, ⟨fun y hy => (hout y hy).2, fun b hb => (hin b hb).2⟩,
    fun b hb => (hin b hb).1⟩
  rw [← (hout y₁ h₁).2, ← (hout y₂ h₂).2, h]

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

theorem edge_marker_stageMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) (p : X) :
    gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.stageMap 1 p) =
      gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.g₂ p) :=
  marker_stageQ P.toLocalChartFamily P.zero (st := 1) (t := .inr (.inr (.inl i)))
    (edge_marker_mem_cgpEdgeProjectionTags P.toLocalChartFamily P.zero i) (C.toChain.g₂ p)

theorem edge_stage_plateau (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hη : |P.edge.coord i.1 p| < 6 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 6 * Δ) :
    gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.stageMap 1 p) = ρ i.1 ∧
      gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.E p) = ρ i.1 := by
  have h3 : gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.E p) = ρ i.1 :=
    C.edge_plateau i hp hη ht
  have hk : C.toChain.E p (.inr (.inr (.inl i)) : GlobalBlockIndex P.toLocalChartFamily P.zero) =
      C.toChain.g₂ p (.inr (.inr (.inl i)) : GlobalBlockIndex P.toLocalChartFamily P.zero) :=
    (C.toChain.keeps_earlier_family_blocks p).2.2.2 i
  have h2 : gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.g₂ p) = ρ i.1 := by
    rw [gafEdgeMarker, blockMarkerCLM_apply, ← hk, ← blockMarkerCLM_apply]
    exact h3
  rw [C.edge_marker_stageMap]
  exact ⟨h2, h3⟩

theorem edgePatch_marker (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) :
    ∀ w ∈ C.toChain.edgePatch i, gafEdgeMarker P.toLocalChartFamily P.zero i w = ρ i.1 := by
  intro w hw
  obtain ⟨p, ⟨hp, hη, ht⟩, hpw⟩ := (C.toChain.edge_chart_one_sheet C.rough i).2.1 w hw
  rw [← hpw]
  exact (C.edge_stage_plateau i hp hη ht).1

theorem edgePatch_chart (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.edgePatch i,
      (gafEdgeMarker P.toLocalChartFamily P.zero i w)⁻¹ •
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i)) w =
        ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i)) w) ∧
    BijOn ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
      (C.toChain.edgePatch i) (ball 0 (11 / 2 * Δ)) ∧
    ∃ φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * Δ)) ∧
      InvOn φ ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (C.toChain.edgePatch i) (ball 0 (11 / 2 * Δ)) ∧
      MapsTo φ (ball 0 (11 / 2 * Δ)) (C.toChain.edgePatch i) := by
  obtain ⟨hbij, -, φ, hφ, hinv, hmaps, -⟩ := C.toChain.edge_chart_one_sheet C.rough i
  refine ⟨fun w hw => ?_, hbij, φ, hφ, hinv, hmaps⟩
  rw [C.edgePatch_marker i w hw, smul_apply]

theorem edgeBase_marker (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) :
    ∀ w ∈ C.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ,
      gafEdgeMarker P.toLocalChartFamily P.zero i w = ρ i.1 := by
  intro w hw
  rw [C.toChain.finalBase_inter_edge i] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  rw [(C.toChain.theta_retains_edge i w₀).2]
  exact C.edgePatch_marker i w₀ hw₀

theorem edgeBase_chart (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ,
      (gafEdgeMarker P.toLocalChartFamily P.zero i w)⁻¹ •
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i)) w =
        ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i)) w) ∧
    BijOn ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
      (C.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ) (ball 0 (11 / 2 * Δ)) ∧
    ∃ ψ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * Δ)) ∧
      InvOn ψ ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (C.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ) (ball 0 (11 / 2 * Δ)) ∧
      MapsTo ψ (ball 0 (11 / 2 * Δ)) (C.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := C.toChain.finalBase_edge_chart C.rough i
  obtain ⟨hbij, hinv, hmaps⟩ := bijOn_invOn_of_chart _ ψ _ _ hin hout
  refine ⟨fun w hw => ?_, hbij, ψ, hψ, hinv, hmaps⟩
  rw [C.edgeBase_marker i w hw, smul_apply]

theorem slimPatch_chart (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.slimPatch i,
      (gafSlimMarker P.toLocalChartFamily P.zero i w)⁻¹ •
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w =
        ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w) ∧
    BijOn ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
      (C.toChain.slimPatch i) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    ∃ φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      InvOn φ ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (C.toChain.slimPatch i) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      MapsTo φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.toChain.slimPatch i) := by
  obtain ⟨hbij, -, φ, hφ, hinv, hmaps, -⟩ := C.toChain.slim_chart_one_sheet C.rough i
  refine ⟨fun w hw => ?_, hbij, φ, hφ, hinv, hmaps⟩
  rw [C.slimPatch_marker i w hw, smul_apply]

theorem slimBase_chart (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) :
    (∀ w ∈ C.toChain.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ),
      (gafSlimMarker P.toLocalChartFamily P.zero i w)⁻¹ •
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w =
        ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w) ∧
    BijOn ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
      (C.toChain.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ))
      (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
    ∃ ψ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      InvOn ψ ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ))
        (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      MapsTo ψ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.toChain.finalBase 2 ∩ markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ)) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := C.toChain.finalBase_slim_chart C.rough i
  obtain ⟨hbij, hinv, hmaps⟩ := bijOn_invOn_of_chart _ ψ _ _ hin hout
  refine ⟨fun w hw => ?_, hbij, ψ, hψ, hinv, hmaps⟩
  rw [C.slimBase_marker i w hw, smul_apply]

theorem slim_stage_plateau (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball i.1 (1000000 * Δ * ρ i.1))
    (hη : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 6 * (10 ^ 5 * Δ)) :
    gafSlimMarker P.toLocalChartFamily P.zero i (C.toChain.stageMap 2 p) = ρ i.1 ∧
      gafSlimMarker P.toLocalChartFamily P.zero i (C.toChain.E p) = ρ i.1 := by
  have hE := C.slim_plateau i hp hη
  refine ⟨?_, hE⟩
  rw [C.stageMap_two_eq]
  rw [← hE]
  exact marker_stageQ P.toLocalChartFamily P.zero (st := 2) (t := .inr (.inl i))
    (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i) (C.toChain.E p)

theorem circle_stage_plateau (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball i.1 (200 * ρ i.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6) :
    gafCircleMarker P.toLocalChartAtlas i (C.toChain.stageMap 0 p) = ρ i.1 ∧
      gafCircleMarker P.toLocalChartAtlas i (C.toChain.E p) = ρ i.1 := by
  rw [C.stageMap_zero_eq]
  exact (C.circle_marker_and_chart i).2.2.2 p hp hη

private theorem gaf05_row_assemble_GAFD {A B C D E F G : Prop}
    (hA : A) (hB : B) (hC : C) (hchart : D ∧ E ∧ F) (hG : G) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G :=
  ⟨hA, hB, hC, hchart.1, hchart.2.1, hchart.2.2, hG⟩

theorem stageChain_marker_chart_row (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    (∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      (∀ w ∈ C.toChain.circlePatch i, gafCircleMarker P.toLocalChartAtlas i w = ρ i.1) ∧
      C.toChain.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas i)
          (gafCircleMarker P.toLocalChartAtlas i) (ρ i.1) 1 =
        C.toChain.laterTransport 0 '' C.toChain.circlePatch i ∧
      (∀ w ∈ C.toChain.finalBase 0 ∩ markedCondition
          (gafCircleVector P.toLocalChartAtlas i) (gafCircleMarker P.toLocalChartAtlas i)
            (ρ i.1) 1,
        gafCircleMarker P.toLocalChartAtlas i w = ρ i.1) ∧
      (∀ w ∈ C.toChain.finalBase 0 ∩ markedCondition
          (gafCircleVector P.toLocalChartAtlas i) (gafCircleMarker P.toLocalChartAtlas i)
            (ρ i.1) 1,
        (gafCircleMarker P.toLocalChartAtlas i w)⁻¹ • gafCircleVector P.toLocalChartAtlas i w =
          ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartAtlas i) w) ∧
      BijOn ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartAtlas i)
        (C.toChain.finalBase 0 ∩ markedCondition
          (gafCircleVector P.toLocalChartAtlas i) (gafCircleMarker P.toLocalChartAtlas i)
            (ρ i.1) 1) (ball 0 (11 / 2 * 1)) ∧
      (∃ ψ : ℝ² → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * 1)) ∧
        InvOn ψ ((ρ i.1)⁻¹ • gafCircleVector P.toLocalChartAtlas i)
          (C.toChain.finalBase 0 ∩ markedCondition
            (gafCircleVector P.toLocalChartAtlas i) (gafCircleMarker P.toLocalChartAtlas i)
              (ρ i.1) 1) (ball 0 (11 / 2 * 1)) ∧
        MapsTo ψ (ball 0 (11 / 2 * 1)) (C.toChain.finalBase 0 ∩ markedCondition
          (gafCircleVector P.toLocalChartAtlas i) (gafCircleMarker P.toLocalChartAtlas i)
            (ρ i.1) 1)) ∧
      ∀ p, p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 6 →
        gafCircleMarker P.toLocalChartAtlas i (C.toChain.stageMap 0 p) = ρ i.1 ∧
          gafCircleMarker P.toLocalChartAtlas i (C.toChain.E p) = ρ i.1) ∧
    (∀ i : P.toLocalChartFamily.edge.finite_centres.toFinset,
      (∀ w ∈ C.toChain.edgePatch i, gafEdgeMarker P.toLocalChartFamily P.zero i w = ρ i.1) ∧
      C.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ =
        C.toChain.laterTransport 1 '' C.toChain.edgePatch i ∧
      (∀ w ∈ C.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ,
        gafEdgeMarker P.toLocalChartFamily P.zero i w = ρ i.1) ∧
      (∀ w ∈ C.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ,
        (gafEdgeMarker P.toLocalChartFamily P.zero i w)⁻¹ •
            (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i)) w =
          ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i)) w) ∧
      BijOn ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
        (C.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ) (ball 0 (11 / 2 * Δ)) ∧
      (∃ ψ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * Δ)) ∧
        InvOn ψ ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (C.toChain.finalBase 1 ∩ markedCondition
            (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
            (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ) (ball 0 (11 / 2 * Δ)) ∧
        MapsTo ψ (ball 0 (11 / 2 * Δ)) (C.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero i))
          (gafEdgeMarker P.toLocalChartFamily P.zero i) (ρ i.1) Δ)) ∧
      ∀ p, p ∈ ball i.1 (100 * Δ * ρ i.1) → |P.edge.coord i.1 p| < 6 * Δ →
        cgpHeight P.toLocalChartFamily p < 6 * Δ →
        gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.stageMap 1 p) = ρ i.1 ∧
          gafEdgeMarker P.toLocalChartFamily P.zero i (C.toChain.E p) = ρ i.1) ∧
    ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      (∀ w ∈ C.toChain.slimPatch i, gafSlimMarker P.toLocalChartFamily P.zero i w = ρ i.1) ∧
      C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ) =
        C.toChain.laterTransport 2 '' C.toChain.slimPatch i ∧
      (∀ w ∈ C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ),
        gafSlimMarker P.toLocalChartFamily P.zero i w = ρ i.1) ∧
      (∀ w ∈ C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ),
        (gafSlimMarker P.toLocalChartFamily P.zero i w)⁻¹ •
            (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w =
          ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w) ∧
      BijOn ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
        (C.toChain.finalBase 2 ∩ markedCondition
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ))
        (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∃ ψ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        InvOn ψ ((ρ i.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          (C.toChain.finalBase 2 ∩ markedCondition
            (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
            (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ))
          (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        MapsTo ψ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.toChain.finalBase 2 ∩
          markedCondition (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
            (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ))) ∧
      ∀ p, p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| < 6 * (10 ^ 5 * Δ) →
        gafSlimMarker P.toLocalChartFamily P.zero i (C.toChain.stageMap 2 p) = ρ i.1 ∧
          gafSlimMarker P.toLocalChartFamily P.zero i (C.toChain.E p) = ρ i.1 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact gaf05_row_assemble_GAFD (C.circlePatch_marker i)
      (C.toChain.finalBase_inter_circle i) (C.circleBase_marker i)
      (C.circleBase_chart i)
      (fun p hp hη => C.circle_stage_plateau i hp hη)
  · exact gaf05_row_assemble_GAFD (C.edgePatch_marker i)
      (C.toChain.finalBase_inter_edge i) (C.edgeBase_marker i)
      (C.edgeBase_chart i)
      (fun p hp hη ht => C.edge_stage_plateau i hp hη ht)
  · exact gaf05_row_assemble_GAFD (C.slimPatch_marker i)
      (C.toChain.finalBase_inter_slim i) (C.slimBase_marker i)
      (C.slimBase_chart i)
      (fun p hp hη => C.slim_stage_plateau i hp hη)

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

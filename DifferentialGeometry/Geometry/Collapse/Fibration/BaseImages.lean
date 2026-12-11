module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartCircle
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartEdge
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartSlim
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainLater
public import DifferentialGeometry.Topology.Manifold.ChartPatch.Transport
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem embedded_piece_of_chart (Z : Set H) (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ)
    (Θ : H → H) (φ : E → H) (W : Set H) (hφ : ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * ℓ)))
    (hbij : BijOn (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)))
    (hinv : InvOn φ (R⁻¹ • u) (markedPatch Z u v R ℓ) (ball 0 (11 / 2 * ℓ)))
    (hmaps : MapsTo φ (ball 0 (11 / 2 * ℓ)) (markedPatch Z u v R ℓ))
    (hΘ : ∀ w ∈ markedPatch Z u v R ℓ, ContDiffAt ℝ ∞ Θ w)
    (hret : ∀ w ∈ markedPatch Z u v R ℓ, u (Θ w) = u w)
    (hW : W ∩ markedCondition u v R ℓ = Θ '' markedPatch Z u v R ℓ) :
    ContDiffOn ℝ ∞ (Θ ∘ φ) (ball 0 (11 / 2 * ℓ)) ∧
      (∀ b ∈ ball (0 : E) (11 / 2 * ℓ),
        Θ (φ b) ∈ W ∩ markedCondition u v R ℓ ∧ (R⁻¹ • u) (Θ (φ b)) = b) ∧
      ∀ y ∈ W ∩ markedCondition u v R ℓ,
        (R⁻¹ • u) y ∈ ball (0 : E) (11 / 2 * ℓ) ∧ Θ (φ ((R⁻¹ • u) y)) = y := by
  have hκΘ : ∀ w ∈ markedPatch Z u v R ℓ,
      (R⁻¹ • u) (Θ w) = (R⁻¹ • u) w := fun w hw => by
    rw [smul_apply, smul_apply, hret w hw]
  have hΘZ : MapsTo Θ (markedPatch Z u v R ℓ)
      (W ∩ markedCondition u v R ℓ) := by
    intro w hw
    rw [hW]
    exact ⟨w, hw, rfl⟩
  have hκball : ∀ y ∈ W ∩ markedCondition u v R ℓ,
      (R⁻¹ • u) y ∈ ball (0 : E) (11 / 2 * ℓ) := by
    intro y hy
    rw [hW] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hκΘ w hw]
    exact hbij.mapsTo hw
  have hΘφ : ∀ y ∈ W ∩ markedCondition u v R ℓ,
      Θ (φ ((R⁻¹ • u) y)) = y := fun y hy =>
    (theta_inverse_on_patch Z u v R ℓ Θ φ hinv hret y (hW ▸ hy)).2
  exact DifferentialGeometry.Topology.Manifold.contDiffOn_comp_of_chart_transport
    (κ := R⁻¹ • u) (Z := markedPatch Z u v R ℓ)
    (P := markedCondition u v R ℓ) (W := W) (φ := φ) (Θ := Θ)
    (r := 11 / 2 * ℓ) hφ hmaps (fun b hb => hinv.2 hb) hΘ hΘZ hκΘ hκball hΘφ

theorem open_piece_of_chart (u : H →L[ℝ] E) (v : H →L[ℝ] ℝ) (R ℓ : ℝ) (ψ : E → H)
    (W Rset : Set H) (hRset : IsOpen Rset) (hψ : ContinuousOn ψ (ball 0 (11 / 2 * ℓ)))
    (hin : ∀ b ∈ ball (0 : E) (11 / 2 * ℓ), ψ b ∈ W ∩ markedCondition u v R ℓ)
    (hout : ∀ y ∈ W ∩ markedCondition u v R ℓ,
      (R⁻¹ • u) y ∈ ball (0 : E) (11 / 2 * ℓ) ∧ ψ ((R⁻¹ • u) y) = y) :
    IsOpen (ball (0 : E) (11 / 2 * ℓ) ∩ ψ ⁻¹' Rset) ∧
      W ∩ markedCondition u v R ℓ ∩ Rset = ψ '' (ball (0 : E) (11 / 2 * ℓ) ∩ ψ ⁻¹' Rset) := by
  refine ⟨hψ.isOpen_inter_preimage isOpen_ball hRset, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyR⟩
    obtain ⟨hb, hψy⟩ := hout y hy
    exact ⟨_, ⟨hb, by rw [mem_preimage, hψy]; exact hyR⟩, hψy⟩
  · rintro ⟨b, ⟨hb, hbR⟩, rfl⟩
    exact ⟨hin b hb, hbR⟩

end Generic

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem theta_contDiffAt_circlePatch (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∀ w ∈ C.circlePatch j, ContDiffAt ℝ ∞ (C.laterTransport 0) w := fun w hw =>
  Exists.elim ((C.circle_chart_one_sheet R j).2.1 w hw) fun p hp => hp.2 ▸ C.contDiffAt_theta 0 p

theorem theta_injOn_circle (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : InjOn (C.laterTransport 0) (C.markedBase 0) :=
  injOn_theta (C.slot 0).zeroSet (gafCircleVector P.toLocalChartAtlas)
    (gafCircleMarker P.toLocalChartAtlas) (fun k => ρ k.1) (fun _ => 1) (C.laterTransport 0)
    (fun k w _ => C.theta_retains_circle k w) fun k w₁ h₁ w₂ h₂ h12 =>
      (C.circle_chart_one_sheet R k).1.injOn h₁ h₂ (by
        rw [smul_apply, smul_apply, h12])

theorem finalBase_circle_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∃ ψ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * 1)) ∧
      (∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
        ψ b ∈ C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 ∧
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (ψ b) = b) ∧
      ∀ y ∈ C.finalBase 0 ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1,
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y ∈ ball (0 : ℝ²) (11 / 2 * 1) ∧
        ψ (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y) = y := by
  have h07 := C.circle_chart_one_sheet R j
  obtain ⟨φ, hφ, hinv, hmaps, -⟩ := h07.2.2
  have hmain := embedded_piece_of_chart
    (H := DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (E := ℝ²)
    (C.slot 0).zeroSet (gafCircleVector P.toLocalChartAtlas j)
    (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 (C.laterTransport 0) φ
    (C.finalBase 0) hφ h07.1 hinv hmaps (C.theta_contDiffAt_circlePatch R j)
    (fun w _ => (C.theta_retains_circle j w).1) (C.finalBase_inter_circle j)
  exact ⟨fun x => (C.laterTransport 0) (φ x), hmain⟩

theorem finalBase_circle_cover (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    C.finalBase 0 ⊆ ⋃ j, markedCondition (gafCircleVector P.toLocalChartAtlas j)
      (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 := by
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨j, ?_, ?_⟩
  · rw [(C.theta_retains_circle j w).2]
    exact hj.2.1
  · rw [(C.theta_retains_circle j w).1]
    exact hj.2.2

def circleBase (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.finalBase 0 ∩ ⋃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
    {w | 9 / 10 * ρ j.1 < gafCircleMarker P.toLocalChartAtlas j w ∧
      ‖gafCircleVector P.toLocalChartAtlas j w‖ < 4 * 1 * gafCircleMarker P.toLocalChartAtlas j w}

theorem circleBase_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∃ ψ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * 1)) ∧
      (∀ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (ψ b) = b) ∧
      IsOpen (ball (0 : ℝ²) (11 / 2 * 1) ∩ ψ ⁻¹' (⋃ k : P.toLocalChartFamily.circle.finite_centres.toFinset,
        {w | 9 / 10 * ρ k.1 < gafCircleMarker P.toLocalChartAtlas k w ∧
          ‖gafCircleVector P.toLocalChartAtlas k w‖ <
            4 * 1 * gafCircleMarker P.toLocalChartAtlas k w})) ∧
      C.circleBase ∩ markedCondition (gafCircleVector P.toLocalChartAtlas j)
          (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 =
        ψ '' (ball (0 : ℝ²) (11 / 2 * 1) ∩ ψ ⁻¹' (⋃ k : P.toLocalChartFamily.circle.finite_centres.toFinset,
          {w | 9 / 10 * ρ k.1 < gafCircleMarker P.toLocalChartAtlas k w ∧
            ‖gafCircleVector P.toLocalChartAtlas k w‖ <
              4 * 1 * gafCircleMarker P.toLocalChartAtlas k w})) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := C.finalBase_circle_chart R j
  have hopen : IsOpen (⋃ k : P.toLocalChartFamily.circle.finite_centres.toFinset,
      {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
        9 / 10 * ρ k.1 < gafCircleMarker P.toLocalChartAtlas k w ∧
          ‖gafCircleVector P.toLocalChartAtlas k w‖ <
            4 * 1 * gafCircleMarker P.toLocalChartAtlas k w}) :=
    isOpen_iUnion fun k => (isOpen_lt continuous_const
      (gafCircleMarker P.toLocalChartAtlas k).continuous).inter
        (isOpen_lt (gafCircleVector P.toLocalChartAtlas k).continuous.norm
          (continuous_const.mul (gafCircleMarker P.toLocalChartAtlas k).continuous))
  obtain ⟨h1, h2⟩ := open_piece_of_chart _ _ (ρ j.1) 1 ψ (C.finalBase 0) _ hopen
    hψ.continuousOn (fun b hb => (hin b hb).1) hout
  refine ⟨ψ, hψ, fun b hb => (hin b hb).2, h1, ?_⟩
  rw [← h2, circleBase]
  ext y
  simp only [mem_inter_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem theta_contDiffAt_edgePatch (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.edge.finite_centres.toFinset) :
    ∀ w ∈ C.edgePatch j, ContDiffAt ℝ ∞ (C.laterTransport 1) w := fun w hw =>
  Exists.elim ((C.edge_chart_one_sheet R j).2.1 w hw) fun p hp => hp.2 ▸ C.contDiffAt_theta 1 p

theorem theta_retains_edgeAxis (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset)
    (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
    (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (C.laterTransport 1 w) = (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w ∧
      gafEdgeMarker P.toLocalChartFamily P.zero j (C.laterTransport 1 w) =
        gafEdgeMarker P.toLocalChartFamily P.zero j w :=
  ⟨by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (C.theta_retains_edge j w).1], (C.theta_retains_edge j w).2⟩

theorem theta_injOn_edge (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) : InjOn (C.laterTransport 1) (C.markedBase 1) :=
  injOn_theta (C.slot 1).zeroSet
    (fun k => axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero k))
    (gafEdgeMarker P.toLocalChartFamily P.zero) (fun k => ρ k.1) (fun _ => Δ) (C.laterTransport 1)
    (fun k w _ => C.theta_retains_edgeAxis k w) fun k w₁ h₁ w₂ h₂ h12 =>
      (C.edge_chart_one_sheet R k).1.injOn h₁ h₂ (by
        rw [smul_apply, smul_apply, h12])

theorem finalBase_edge_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.edge.finite_centres.toFinset) :
    ∃ ψ : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * Δ)) ∧
      (∀ b ∈ ball (0 : ℝ) (11 / 2 * Δ),
        ψ b ∈ C.finalBase 1 ∩ markedCondition (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) (ψ b) = b) ∧
      ∀ y ∈ C.finalBase 1 ∩ markedCondition (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ,
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) y ∈ ball (0 : ℝ) (11 / 2 * Δ) ∧
        ψ (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) y) = y := by
  have h07 := C.edge_chart_one_sheet R j
  obtain ⟨φ, hφ, hinv, hmaps, -⟩ := h07.2.2
  exact ⟨_, embedded_piece_of_chart (C.slot 1).zeroSet _ _ (ρ j.1) Δ (C.laterTransport 1) φ
    (C.finalBase 1) hφ h07.1 hinv hmaps (C.theta_contDiffAt_edgePatch R j)
    (fun w _ => (C.theta_retains_edgeAxis j w).1) (C.finalBase_inter_edge j)⟩

theorem finalBase_edge_cover (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    C.finalBase 1 ⊆ ⋃ j, markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ := by
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨j, ?_, ?_⟩
  · rw [(C.theta_retains_edgeAxis j w).2]
    exact hj.2.1
  · rw [(C.theta_retains_edgeAxis j w).1]
    exact hj.2.2

theorem theta_two_eq_id (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    C.laterTransport 2 = id := rfl

theorem finalBase_inter_slim (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    C.finalBase 2 ∩ markedCondition (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) =
      C.laterTransport 2 '' C.slimPatch j :=
  theta_image_inter_marked (C.slot 2).zeroSet
    (fun k => axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k))
    (gafSlimMarker P.toLocalChartFamily P.zero) (fun k => ρ k.1) (fun _ => 10 ^ 5 * Δ) (C.laterTransport 2)
    (fun _ _ _ => ⟨rfl, rfl⟩) j

theorem finalBase_slim_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) :
    ∃ ψ : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
        ψ b ∈ C.finalBase 2 ∩ markedCondition (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) (ψ b) = b) ∧
      ∀ y ∈ C.finalBase 2 ∩ markedCondition (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
        ψ (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y) = y := by
  have h07 := C.slim_chart_one_sheet R j
  obtain ⟨φ, hφ, hinv, hmaps, -⟩ := h07.2.2
  exact ⟨_, embedded_piece_of_chart (C.slot 2).zeroSet _ _ (ρ j.1) (10 ^ 5 * Δ) (C.laterTransport 2) φ
    (C.finalBase 2) hφ h07.1 hinv hmaps (fun _ _ => contDiffAt_id) (fun _ _ => rfl)
    (C.finalBase_inter_slim j)⟩

theorem finalBase_slim_cover (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    C.finalBase 2 ⊆ ⋃ j, markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) := by
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw
  exact mem_iUnion.mpr ⟨j, hj.2.1, hj.2.2⟩

def slimBase (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.finalBase 2 ∩ ⋃ j : P.slim.finite_centres.toFinset,
    {w | 9 / 10 * ρ j.1 < gafSlimMarker P.toLocalChartFamily P.zero j w ∧
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖ <
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero j w}

theorem slimBase_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) :
    ∃ ψ : ℝ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ b ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) (ψ b) = b) ∧
      IsOpen (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩ ψ ⁻¹' (⋃ k : P.slim.finite_centres.toFinset,
        {w | 9 / 10 * ρ k.1 < gafSlimMarker P.toLocalChartFamily P.zero k w ∧
          ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)) w‖ <
            4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero k w})) ∧
      C.slimBase ∩ markedCondition (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) =
        ψ '' (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∩ ψ ⁻¹' (⋃ k : P.slim.finite_centres.toFinset,
          {w | 9 / 10 * ρ k.1 < gafSlimMarker P.toLocalChartFamily P.zero k w ∧
            ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)) w‖ <
              4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero k w})) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := C.finalBase_slim_chart R j
  have hopen : IsOpen (⋃ k : P.slim.finite_centres.toFinset,
      {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
        9 / 10 * ρ k.1 < gafSlimMarker P.toLocalChartFamily P.zero k w ∧
          ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)) w‖ <
            4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero k w}) :=
    isOpen_iUnion fun k => (isOpen_lt continuous_const
      (gafSlimMarker P.toLocalChartFamily P.zero k).continuous).inter
        (isOpen_lt (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero k)).continuous.norm
          (continuous_const.mul (gafSlimMarker P.toLocalChartFamily P.zero k).continuous))
  obtain ⟨h1, h2⟩ := open_piece_of_chart _ _ (ρ j.1) (10 ^ 5 * Δ) ψ (C.finalBase 2) _ hopen
    hψ.continuousOn (fun b hb => (hin b hb).1) hout
  refine ⟨ψ, hψ, fun b hb => (hin b hb).2, h1, ?_⟩
  exact (Set.inter_right_comm _ _ _).trans h2

theorem theta_injOn (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (st : Fin 3) : InjOn (C.laterTransport st) (C.markedBase st) := by
  exact Fin.cases (C.theta_injOn_circle R) (fun i =>
    Fin.cases (C.theta_injOn_edge R) (fun j =>
      Fin.cases (injOn_id _) (fun k => Fin.elim0 k) j) i) st

def carrier (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3) : Set X :=
  gafStagePlateau P.toLocalChartAtlas st ∩ C.stageMap st ⁻¹' C.markedBase st

theorem restricted_fiber_eq_stage_fiber (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (R : RoughStratumCharts P Ξ S eg cw)
    (st : Fin 3) {w₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw₀ : w₀ ∈ C.markedBase st) :
    {p | p ∈ C.carrier st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      {p | p ∈ C.carrier st ∧ C.stageMap st p = w₀} :=
  rf_fiber_eq (C.stageMap st)
    (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)) (C.laterTransport st)
    (C.markedBase st) (gafStagePlateau P.toLocalChartAtlas st) (C.theta_injOn R st)
    (fun p _ _ => C.factor st p) hw₀

theorem finalBase_circle_point_chart (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) {y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : y ∈ C.finalBase 0) :
    ∃ (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
      (ψ : ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * 1)) ∧ ∃ b ∈ ball (0 : ℝ²) (11 / 2 * 1),
        ψ b = y ∧ ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) y = b := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (C.finalBase_circle_cover hy)
  obtain ⟨ψ, hψ, -, hout⟩ := C.finalBase_circle_chart R j
  exact ⟨j, ψ, hψ, _, (hout y ⟨hy, hj⟩).1, (hout y ⟨hy, hj⟩).2, rfl⟩

theorem rf_circle_stage_point (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) {p : X} (hp : p ∈ C.carrier 0) :
    {q | q ∈ C.carrier 0 ∧ (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q) =
        C.laterTransport 0 (C.stageMap 0 p)} =
      {q | q ∈ C.carrier 0 ∧ C.stageMap 0 q = C.stageMap 0 p} :=
  C.restricted_fiber_eq_stage_fiber R 0 hp.2

end StageChain

end DifferentialGeometry.Geometry.Collapse

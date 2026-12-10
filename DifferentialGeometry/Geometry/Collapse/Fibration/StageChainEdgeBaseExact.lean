module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeSlimCharts
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeInterior
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeMarkerConvention

@[expose] public section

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
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz}

namespace StageChainWithPlanes

def edgeMarkedBase (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) :=
  {w | w ∈ Ĉ.toChain.finalBase 1 ∧
    ∃ k : L.edge.finite_centres.toFinset,
      9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w}

theorem mem_edgeBase {Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw}
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)} :
    w ∈ Ĉ.edgeMarkedBase ↔ w ∈ Ĉ.toChain.finalBase 1 ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) w :=
  Iff.rfl

def edgeTotal (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) : Set X :=
  {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
      Ĉ.edgeMarkedBase} ∩
    ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})

theorem finalBase_preimage (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1) :
    ∃ (k : L.edge.finite_centres.toFinset) (p : X), p ∈ ball k.1 (100 * Δ * ρ k.1) ∧
      |L.edge.coord k.1 p| < 6 * Δ ∧ L.edge.smoothing p / ρ p < 6 * Δ ∧
      (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E p) = w := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show w₀ ∈ ⋃ j, Ĉ.toChain.edgePatch j from hw₀)
  obtain ⟨p, ⟨hp, hη, ht⟩, hpw⟩ := (Ĉ.toChain.edge_chart_one_sheet Ĉ.rough k).2.1 w₀ hk
  refine ⟨k, p, hp, hη, ht, ?_⟩
  rw [Ĉ.toChain.factor 1 p, hpw]

theorem edgeBase_marker_exact (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (i : L.edge.finite_centres.toFinset)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1)
    (hv : 9 / 10 * ρ i.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl i))) w)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl i))) w‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
        L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl i))) w) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl i))) w = ρ i.1 := by
  obtain ⟨k, p, -, -, htk, rfl⟩ := Ĉ.finalBase_preimage hw
  rw [gafStageQ_edgeMarker] at hv hu ⊢
  rw [gafStageQ_edgeVector] at hu
  obtain ⟨hball, -, hη⟩ := Ĉ.toChain.ratio_original_ge hΔ i hv hu
  exact (Ĉ.edge_stage_plateau i hball (by linarith only [hΔ, hη]) htk).2

theorem edgeBase_ge_eq_base (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    {w | w ∈ Ĉ.toChain.finalBase 1 ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) w} = Ĉ.edgeMarkedBase := by
  ext w
  constructor
  · rintro ⟨hw, k, hv, hu⟩
    have hm := Ĉ.edgeBase_marker_exact hΔ k hw hv hu
    have hrk := hρ k.1
    refine ⟨hw, k, ?_, hu⟩
    rw [hm]
    linarith only [hrk]
  · rintro ⟨hw, k, hv, hu⟩
    exact ⟨hw, k, hv.le, hu⟩

theorem edgeBase_mem_patch (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (k : L.edge.finite_centres.toFinset)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1)
    (hv : 9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
        L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) w) :
    w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
        (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ ∧
      blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w = ρ k.1 ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1 := by
  have hm := Ĉ.edgeBase_marker_exact hΔ k hw hv.le hu
  have hrk := hρ k.1
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  rw [hm] at hu
  refine ⟨⟨hw, hv, ?_⟩, hm, hu⟩
  have hax : ‖(axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k)) w‖ ≤
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ := by
    rw [Real.norm_eq_abs]
    exact EuclideanSpace.abs_proj_zero_le_norm _
  have h2 : 4 * Δ * ρ k.1 < 11 / 2 * Δ * ρ k.1 := by nlinarith only [hΔ0, hrk]
  linarith only [hax, hu, h2]

theorem mem_edgeMarkedBase_of_mem_markedPatch (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (k : L.edge.finite_centres.toFinset)
    {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ)
    (hu : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1) :
    w ∈ Ĉ.edgeMarkedBase ∧ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w = ρ k.1 := by
  have hm : blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w = ρ k.1 := Ĉ.edgeBase_marker k w hw
  refine ⟨⟨hw.1, k, ?_, ?_⟩, hm⟩
  · rw [hm]
    have hrk := hρ k.1
    linarith only [hrk]
  · rw [hm]
    exact hu

theorem edgeBase_exact_row (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    (∀ (i : L.edge.finite_centres.toFinset)
      (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)),
      w ∈ Ĉ.toChain.finalBase 1 →
      9 / 10 * ρ i.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
          L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl i))) w →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w = ρ i.1) ∧
    {w | w ∈ Ĉ.toChain.finalBase 1 ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) w} = Ĉ.edgeMarkedBase ∧
    (∀ w ∈ Ĉ.edgeMarkedBase, ∃ k : L.edge.finite_centres.toFinset,
      w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
          (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
          (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ ∧
        blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1) :=
  ⟨fun i _ hw hv hu => Ĉ.edgeBase_marker_exact hΔ i hw hv hu,
    Ĉ.edgeBase_ge_eq_base hΔ, fun _ hw => by
      obtain ⟨hW, k, hv, hu⟩ := hw
      exact ⟨k, Ĉ.edgeBase_mem_patch hΔ k hW hv hu⟩⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

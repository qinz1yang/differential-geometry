import DifferentialGeometry.Geometry.Fibration.ActualStageChainEGaf05Edge
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeInterior
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdgeMarkerConvention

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

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {L : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz}

namespace Gaf02ChainE

def edgeBase_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)) :=
  {w | w ∈ Ĉ.toChain.finalBase_BAS 1 ∧
    ∃ k : L.edge.finite_centres.toFinset,
      9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w ∧
      ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ <
        4 * Δ * blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w}

theorem mem_edgeBase_EDP23 {Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw}
    {w : BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)} :
    w ∈ Ĉ.edgeBase_EDP23 ↔ w ∈ Ĉ.toChain.finalBase_BAS 1 ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w ∧
        ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) w :=
  Iff.rfl

def edgeTotal_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) : Set X :=
  {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
      Ĉ.edgeBase_EDP23} ∩
    ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})

theorem finalBase_preimage_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw)
    {w : BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase_BAS 1) :
    ∃ (k : L.edge.finite_centres.toFinset) (p : X), p ∈ ball k.1 (100 * Δ * ρ k.1) ∧
      |L.edge.coord k.1 p| < 6 * Δ ∧ L.edge.smoothing p / ρ p < 6 * Δ ∧
      (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E p) = w := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show w₀ ∈ ⋃ j, Ĉ.toChain.edgePatch_BAS j from hw₀)
  obtain ⟨p, ⟨hp, hη, ht⟩, hpw⟩ := (Ĉ.toChain.cgp07_edge_BAS Ĉ.rough k).2.1 w₀ hk
  refine ⟨k, p, hp, hη, ht, ?_⟩
  rw [Ĉ.toChain.final_factor_BAS 1 p, hpw]

theorem edgeBase_marker_exact_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (i : L.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase_BAS 1)
    (hv : 9 / 10 * ρ i.1 ≤ blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl i))) w)
    (hu : ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl i))) w‖ < 4 * Δ * blockMarkerCLM (V := fun _ : CGPTag
        L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl i))) w) :
    blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl i))) w = ρ i.1 := by
  obtain ⟨k, p, -, -, htk, rfl⟩ := Ĉ.finalBase_preimage_EDP23 hw
  rw [gafStageQ_edgeMarker_FDC] at hv hu ⊢
  rw [gafStageQ_edgeVector_FDC] at hu
  obtain ⟨hball, -, hη⟩ := Ĉ.toChain.ratio_original_ge_EFC hΔ i hv hu
  exact (Ĉ.gaf05_edge_stage_plateau_GAFD i hball (by linarith only [hΔ, hη]) htk).2

theorem edgeBase_ge_eq_base_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    {w | w ∈ Ĉ.toChain.finalBase_BAS 1 ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w ∧
        ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) w} = Ĉ.edgeBase_EDP23 := by
  ext w
  constructor
  · rintro ⟨hw, k, hv, hu⟩
    have hm := Ĉ.edgeBase_marker_exact_EDP23 hΔ k hw hv hu
    have hrk := hρ k.1
    refine ⟨hw, k, ?_, hu⟩
    rw [hm]
    linarith only [hrk]
  · rintro ⟨hw, k, hv, hu⟩
    exact ⟨hw, k, hv.le, hu⟩

theorem edgeBase_mem_patch_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    (k : L.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase_BAS 1)
    (hv : 9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w)
    (hu : ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ < 4 * Δ * blockMarkerCLM (V := fun _ : CGPTag
        L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) w) :
    w ∈ Ĉ.toChain.finalBase_BAS 1 ∩ markedCondition_BPRE
        (axisCoordCLM_BAS.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
        (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ ∧
      blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w = ρ k.1 ∧
      ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1 := by
  have hm := Ĉ.edgeBase_marker_exact_EDP23 hΔ k hw hv.le hu
  have hrk := hρ k.1
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  rw [hm] at hu
  refine ⟨⟨hw, hv, ?_⟩, hm, hu⟩
  have hax : ‖(axisCoordCLM_BAS.comp (gafEdgeVector L.toLocalChartFamily L.zero k)) w‖ ≤
      ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) w‖ := by
    rw [Real.norm_eq_abs]
    exact abs_proj_zero_le_norm_EFC _
  have h2 : 4 * Δ * ρ k.1 < 11 / 2 * Δ * ρ k.1 := by nlinarith only [hΔ0, hrk]
  linarith only [hax, hu, h2]

theorem edgeBase_patch_iff_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw)
    (k : L.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase_BAS 1 ∩ markedCondition_BPRE
      (axisCoordCLM_BAS.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ)
    (hu : ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1) :
    w ∈ Ĉ.edgeBase_EDP23 ∧ blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w = ρ k.1 := by
  have hm : blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) w = ρ k.1 := Ĉ.gaf05_edgeBase_marker_GAFD k w hw
  refine ⟨⟨hw.1, k, ?_, ?_⟩, hm⟩
  · rw [hm]
    have hrk := hρ k.1
    linarith only [hrk]
  · rw [hm]
    exact hu

theorem edgeBase_exact_row_EDP23 (Ĉ : Gaf02ChainE L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    (∀ (i : L.edge.finite_centres.toFinset)
      (w : BlockSpace (fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)),
      w ∈ Ĉ.toChain.finalBase_BAS 1 →
      9 / 10 * ρ i.1 ≤ blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w →
      ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w‖ < 4 * Δ * blockMarkerCLM (V := fun _ : CGPTag
          L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl i))) w →
      blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl i))) w = ρ i.1) ∧
    {w | w ∈ Ĉ.toChain.finalBase_BAS 1 ∧
      ∃ k : L.edge.finite_centres.toFinset,
        9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w ∧
        ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) w} = Ĉ.edgeBase_EDP23 ∧
    (∀ w ∈ Ĉ.edgeBase_EDP23, ∃ k : L.edge.finite_centres.toFinset,
      w ∈ Ĉ.toChain.finalBase_BAS 1 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
          (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ ∧
        blockMarkerCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : CGPTag L.toLocalChartFamily L.zero => ℝ²)
          (.inr (.inr (.inl k))) w‖ < 4 * Δ * ρ k.1) :=
  ⟨fun i _ hw hv hu => Ĉ.edgeBase_marker_exact_EDP23 hΔ i hw hv hu,
    Ĉ.edgeBase_ge_eq_base_EDP23 hΔ, fun _ hw => by
      obtain ⟨hW, k, hv, hu⟩ := hw
      exact ⟨k, Ĉ.edgeBase_mem_patch_EDP23 hΔ k hW hv hu⟩⟩

end Gaf02ChainE

end DifferentialGeometry.Geometry.Collapse

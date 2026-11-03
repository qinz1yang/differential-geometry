module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseExact
public import DifferentialGeometry.Geometry.Fibration.StageChainSubmersion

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChain

variable {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}

theorem third_stage_unchanged (C : StageChain P Kj Ξ Γ S eg c cw) (p : X) :
    gafHeightVector P.toLocalChartFamily P.zero (C.E p) =
      gafHeightVector P.toLocalChartFamily P.zero (C.g₂ p) ∧
    gafScaleMarker P.toLocalChartFamily P.zero (C.E p) =
      gafScaleMarker P.toLocalChartFamily P.zero (C.g₂ p) := by
  obtain ⟨-, hs2, -, he2, -⟩ := gafStage_kept_tags P.toLocalChartFamily P.zero
  have hE : ∀ t, t ∉ gafStageTags P.toLocalChartFamily P.zero 2 → C.E p t = C.g₂ p t :=
    fun t ht => (C.keeps_orthogonal_coordinates (C.g₂ p)).2.2.2.2.2.2 t ht
  refine ⟨?_, ?_⟩
  · rw [gafHeightVector, blockVectorCLM_apply, blockVectorCLM_apply, hE _ he2]
  · rw [gafScaleMarker, blockMarkerCLM_apply, blockMarkerCLM_apply, hE _ hs2]

end StageChain

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

namespace StageChainWithPlanes

theorem edgeDomain_base_coordinate (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (k : L.edge.finite_centres.toFinset) :
    ∃ ψ : ℝ → BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²),
      ContDiffOn ℝ ∞ ψ (ball 0 (11 / 2 * Δ)) ∧
      ∀ x ∈ ball k.1 (100 * Δ * ρ k.1), |L.edge.coord k.1 x| < 5 * Δ →
        L.edge.smoothing x / ρ x < 5 * Δ →
        (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∩ markedCondition
              (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
              (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ ∧
          blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
          EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
            (Ĉ.toChain.E x)) / ρ k.1 ∈ ball (0 : ℝ) (11 / 2 * Δ) ∧
          (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) =
            ψ (EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
              (Ĉ.toChain.E x)) / ρ k.1) := by
  obtain ⟨-, hbij, ψ, hψ, hinv, -⟩ := Ĉ.edgeBase_chart k
  refine ⟨ψ, hψ, fun x hx hη ht => ?_⟩
  have hΔ0 : 0 < Δ := by
    have hΔρ : 0 < 100 * Δ * ρ k.1 := pos_of_mem_ball hx
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 100)).mp
      ((mul_pos_iff_of_pos_right (hρ k.1)).mp hΔρ)
  have hmem := (Ĉ.toChain.submersion_edge Ĉ.rough k hx hη ht).1
  have hmark := (Ĉ.edge_stage_plateau k hx (by linarith)
    (by change L.edge.smoothing x / ρ x < 6 * Δ; linarith)).2
  have hκ : ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) =
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
        (Ĉ.toChain.E x)) / ρ k.1 := by
    change (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
      GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
        ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))) = _
    rw [gafStageQ_edgeVector, div_eq_inv_mul]
    rfl
  refine ⟨hmem, hmark, ?_, ?_⟩
  · rw [← hκ]
    exact hbij.mapsTo hmem
  · rw [← hκ]
    exact (hinv.1 hmem).symm

theorem coordinate_uniqueness {Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw}
    (k : L.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw : w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
      (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ)
    {x : X} (hx : x ∈ ball k.1 (100 * Δ * ρ k.1)) (hη : |L.edge.coord k.1 x| < 5 * Δ)
    (ht : L.edge.smoothing x / ρ x < 5 * Δ) :
    (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) = w ↔
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
        (Ĉ.toChain.E x)) / ρ k.1 =
        ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k)) w := by
  have hmem := (Ĉ.toChain.submersion_edge Ĉ.rough k hx hη ht).1
  have hκ : ((ρ k.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
      ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) =
      EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
        (Ĉ.toChain.E x)) / ρ k.1 := by
    change (ρ k.1)⁻¹ * EuclideanSpace.proj (0 : Fin 2) (blockVectorCLM (V := fun _ :
      GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
        ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))) = _
    rw [gafStageQ_edgeVector, div_eq_inv_mul]
    rfl
  rw [← hκ]
  constructor
  · intro h
    rw [h]
  · intro h
    exact ((Ĉ.edgeBase_chart k).2.1).injOn hmem hw h

theorem thirdStage_fibre_eq (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ)
    {w₀ : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)}
    (hw₀ : w₀ ∈ Ĉ.toChain.markedBase 1)
    (hB : Ĉ.toChain.laterTransport 1 w₀ ∈ Ĉ.edgeMarkedBase) :
    {x | x ∈ ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∧
      (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) =
        Ĉ.toChain.laterTransport 1 w₀} =
    {x | x ∈ ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) ∧
      Ĉ.toChain.stageMap 1 x = w₀} := by
  obtain ⟨-, k, hv, hu⟩ := hB
  ext x
  constructor
  · rintro ⟨hxV, hxw⟩
    refine ⟨hxV, ?_⟩
    have hv' : 9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero
        => ℝ²) (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x)) := by
      rw [hxw]
      exact hv
    have hu' : ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
        (.inr (.inr (.inl k))) ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
          (Ĉ.toChain.E x))‖ < 4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex
            L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) := by
      rw [hxw]
      exact hu
    obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.stageTwo_ratio_localization hΔ k hv' hu' hxV
    have hΔ0 : 0 < Δ := by linarith
    have hpatch := Ĉ.toChain.edge_mem_patch_of_domain5 k hball (by linarith)
      (by change L.edge.smoothing x / ρ x < 5 * Δ; linarith)
    have hmark : Ĉ.toChain.stageMap 1 x ∈ Ĉ.toChain.markedBase 1 :=
      mem_iUnion.mpr ⟨k, hpatch⟩
    refine (Ĉ.toChain.theta_injOn Ĉ.rough 1) hmark hw₀ ?_
    rw [← Ĉ.toChain.factor 1 x]
    exact hxw
  · rintro ⟨hxV, hxw⟩
    refine ⟨hxV, ?_⟩
    rw [Ĉ.toChain.factor 1 x, hxw]

theorem itemB_row (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) :
    (∀ k : L.edge.finite_centres.toFinset, type_of% (Ĉ.edgeDomain_base_coordinate k)) ∧
    (∀ (k : L.edge.finite_centres.toFinset)
      (w : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
      (hw : w ∈ Ĉ.toChain.finalBase 1 ∩ markedCondition
        (axisCoordCLM.comp (gafEdgeVector L.toLocalChartFamily L.zero k))
        (gafEdgeMarker L.toLocalChartFamily L.zero k) (ρ k.1) Δ) {x : X}
      (hx : x ∈ ball k.1 (100 * Δ * ρ k.1)) (hη : |L.edge.coord k.1 x| < 5 * Δ)
      (ht : L.edge.smoothing x / ρ x < 5 * Δ),
      type_of% (coordinate_uniqueness (Ĉ := Ĉ) k hw hx hη ht)) ∧
    (∀ p : X, type_of% (Ĉ.toChain.third_stage_unchanged p)) ∧
    (∀ (w₀ : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
      (hw₀ : w₀ ∈ Ĉ.toChain.markedBase 1) (hB : Ĉ.toChain.laterTransport 1 w₀ ∈ Ĉ.edgeMarkedBase),
      type_of% (Ĉ.thirdStage_fibre_eq hΔ hw₀ hB)) :=
  ⟨fun k => Ĉ.edgeDomain_base_coordinate k,
    fun k _ hw _ hx hη ht => coordinate_uniqueness (Ĉ := Ĉ) k hw hx hη ht,
    fun p => Ĉ.toChain.third_stage_unchanged p,
    fun _ hw₀ hB => Ĉ.thirdStage_fibre_eq hΔ hw₀ hB⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse

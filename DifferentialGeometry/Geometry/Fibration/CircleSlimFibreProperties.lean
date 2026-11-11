module

public import DifferentialGeometry.Geometry.Fibration.StageChainBaseFibres
public import DifferentialGeometry.Geometry.Fibration.StageChainConnectedFibres

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem circle_row (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) :
    (C.toChain.circleBase = C.toChain.finalBase 0 ∩
        circleRatio P.toLocalChartAtlas ∧
      IsOpen (circleRatio P.toLocalChartAtlas)) ∧
    (∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X),
      p ∈ ball i.1 (200 * ρ i.1) → ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ ≤ 7 / 2 →
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        C.toChain.circleBase) ∧
    (∀ p : X, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
        C.toChain.circleBase →
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset, p ∈ ball i.1 (200 * ρ i.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100 ∧
        P.toLocalChartFamily.circle.cutoff i.1 p = 1) ∧
    IsProperMap (C.toChain.circleBase.restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))) ∧
    (∀ w ∈ C.toChain.circleBase,
      ∃ p, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) = w) ∧
    (∀ (i : P.toLocalChartFamily.circle.finite_centres.toFinset) (p : X),
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p))‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) →
      p ∈ circleChartDomain P.toLocalChartAtlas i ∧
        Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (C.toChain.circleChartCoord i) p)) ∧
    (∀ w ∈ C.toChain.finalBase 0, ∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) w →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w →
      ‖(ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inl i) w‖ < 4 ∧
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
            {w} =
          {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
            C.toChain.circleChartCoord i p = (ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w} ∧
        Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
            (C.toChain.E p)) ⁻¹' {w} ≃ₜ
          {p | p ∈ circleChartDomain P.toLocalChartAtlas i ∧
            cgpCoord P.toLocalChartFamily P.zero (.inl i) p = (ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inl i) w}) ∧
        IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
          (C.toChain.E p)) ⁻¹' {w}) ∧
        (∃ f : Circle → X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
          range f = (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
            (C.toChain.E p)) ⁻¹' {w}) ∧
        ∀ p ∈ circleChartDomain P.toLocalChartAtlas i, ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • cgpCoord P.toLocalChartFamily P.zero (.inl i) p +
              t • C.toChain.circleChartCoord i p =
            (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inl i) w →
          ‖cgpCoord P.toLocalChartFamily P.zero (.inl i) p‖ < 401 / 100) ∧
    ∀ w ∈ C.toChain.finalBase 0, ∀ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inl i) w →
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
        4 * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl i) w →
      ∃ w₀ ∈ C.toChain.circlePatch i, C.toChain.laterTransport 0 w₀ = w ∧
        C.toChain.stageMap 0 ⁻¹' {w₀} =
          (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
            {w} := by
  have hc := C.c_two_lt
  refine ⟨C.toStageChainWithPlanes.circleBase_relOpen,
    fun i p hp hη => C.toStageChainWithPlanes.circle_first_inclusion_base hc i hp hη,
    fun p hp => C.toStageChainWithPlanes.circle_total_subset_base hc p hp,
    (C.toChain.proper 0 _).1,
    fun w hw => C.toStageChainWithPlanes.circle_onto w hw.1,
    fun i p hm hr => C.toStageChainWithPlanes.circle_submersion hc hβ hd i p hm hr,
    fun w hW i hm hr => ?_,
    fun w hW i hm hr => C.toStageChainWithPlanes.circle_stage_fibre hc w hW i hm hr⟩
  obtain ⟨ha, heq, hhom, hconn⟩ :=
    C.toStageChainWithPlanes.circle_whole_fibre hc hβ hd w hW i hm hr
  refine ⟨ha, heq, hhom, hconn,
    C.toStageChainWithPlanes.circle_whole_fibre_smooth hc hβ hd w hW i hm hr,
    fun p hp t ht hlev => ?_⟩
  exact (C.toChain.circle_coordinate hc i hp.1 hp.2).2 t ht _ ha hlev

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse

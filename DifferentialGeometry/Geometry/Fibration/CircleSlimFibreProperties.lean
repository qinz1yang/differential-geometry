import DifferentialGeometry.Geometry.Fibration.StageChainBaseFibres
import DifferentialGeometry.Geometry.Fibration.StageChainConnectedFibres
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimLevelFibreTypes
import DifferentialGeometry.Geometry.Collapse.FiniteBlockMap
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
import DifferentialGeometry.Geometry.Fibration.BaseImages
import DifferentialGeometry.Geometry.Fibration.GlobalBlockMap
import DifferentialGeometry.Geometry.Fibration.StageChain
import DifferentialGeometry.Geometry.Fibration.StageChainSlimFibres
import DifferentialGeometry.Geometry.Fibration.StageChainCircleFibration
import DifferentialGeometry.Geometry.Fibration.StageChainEJA
import DifferentialGeometry.Geometry.Fibration.CircleSlimRatioSets
import DifferentialGeometry.Geometry.Fibration.CircleSlimDerivativeBounds
import DifferentialGeometry.Geometry.Fibration.CircleLevelSet
import DifferentialGeometry.Geometry.Fibration.SlimLevelSet
import DifferentialGeometry.Geometry.Fibration.StageChainLater
import DifferentialGeometry.Geometry.Fibration.StageChainPatches
import DifferentialGeometry.Geometry.Fibration.StageChainPlateau
import DifferentialGeometry.Geometry.Fibration.StageChainWitness
import DifferentialGeometry.Geometry.Fibration.StageCutoffs
import DifferentialGeometry.Geometry.Fibration.StageOneCutoff
import DifferentialGeometry.Geometry.Fibration.StageTargets
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.WholePreimageLocalization
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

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

theorem slim_row (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hK : 5 ≤ K)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3) :
    (∃ O : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen O ∧
      C.toChain.slimBase = C.toChain.finalBase 2 ∩ O) ∧
    (∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset) (p : X),
      p ∈ ball i.1 (1000000 * Δ * ρ i.1) →
      |(P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
        7 / 2 * (10 ^ 5 * Δ) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
        C.toChain.slimBase) ∧
    (∀ p : X, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) ∈
        C.toChain.slimBase →
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
        p ∈ ball i.1 (1000000 * Δ * ρ i.1) ∧
        |(P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
          401 / 100 * (10 ^ 5 * Δ) ∧
        P.toLocalChartFamily.slim.cutoff i.1 p = 1) ∧
    IsProperMap (C.toChain.slimBase.restrictPreimage
      (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))) ∧
    (∀ w ∈ C.toChain.slimBase,
      ∃ p, (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p) = w) ∧
    (∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset) (p : X),
      9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) →
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p))‖ <
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) →
      p ∈ slimChartDomain P.toLocalChartAtlas i ∧
        Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.toChain.slimChartCoord i) p)) ∧
    (∀ w ∈ C.toChain.finalBase 2, ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w →
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w →
      |EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
          blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
            w)| < 4 * (10 ^ 5 * Δ) ∧
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹'
            {w} =
          {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
            C.toChain.slimChartCoord i p = EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inl i)) w)} ∧
        Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (C.toChain.E p)) ⁻¹' {w} ≃ₜ
          {p | p ∈ slimChartDomain P.toLocalChartAtlas i ∧
            (P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p =
              EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
                blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                  (.inr (.inl i)) w)}) ∧
        IsConnected ((fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (C.toChain.E p)) ⁻¹' {w}) ∧
        ((∃ f : ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
            range f = (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
              (C.toChain.E p)) ⁻¹' {w}) ∨
          (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
            range f = (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
              (C.toChain.E p)) ⁻¹' {w})) ∧
        ∀ p ∈ slimChartDomain P.toLocalChartAtlas i, ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) * (P.toLocalChartFamily.slim.centre i.1
              ((Set.Finite.mem_toFinset _).mp i.2)).coord p +
              t * C.toChain.slimChartCoord i p =
            EuclideanSpace.proj (0 : Fin 2) ((ρ i.1)⁻¹ •
              blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
                (.inr (.inl i)) w) →
          |(P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
            401 / 100 * (10 ^ 5 * Δ)) ∧
    ∀ w ∈ C.toChain.finalBase 2, ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      9 / 10 * ρ i.1 < gafSlimMarker P.toLocalChartFamily P.zero i w →
      ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i)) w‖ <
        4 * (10 ^ 5 * Δ) * gafSlimMarker P.toLocalChartFamily P.zero i w →
      ∃ w₀ ∈ C.toChain.slimPatch i, C.toChain.laterTransport 2 w₀ = w ∧
        C.toChain.stageMap 2 ⁻¹' {w₀} =
          (fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)) ⁻¹'
            {w} := by
  have hc := C.c_two_lt
  refine ⟨C.toStageChainWithPlanes.slimBase_relOpen,
    fun i p hp hη => C.toStageChainWithPlanes.slim_first_inclusion_base hc i hp hη,
    fun p hp => C.toStageChainWithPlanes.slim_total_subset_base hc p hp,
    (C.toChain.proper 2 _).1,
    fun w hw => C.toStageChainWithPlanes.slim_onto w hw.1,
    fun i p hm hr => ?_,
    fun w hW i hm hr => ?_,
    fun w hW i hm hr => C.toStageChainWithPlanes.slim_stage_fibre hc w hW i hm hr⟩
  · have hY := C.toStageChainWithPlanes.slim_fibre_mem_Y_axis hc _ i hm hr p rfl
    exact ⟨hY, C.toChain.slim_submersion_of_mem hc i hY⟩
  · obtain ⟨-, hΔ1, -⟩ := C.toChain.std
    have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ1]
    obtain ⟨ha, heq, hhom, hconn⟩ :=
      C.toStageChainWithPlanes.slim_whole_fibre_axis hc w hW i hm hr
    refine ⟨ha, heq, hhom, hconn, ?_, fun p hp t ht hlev => ?_⟩
    · rw [heq]
      exact C.toChain.slim_level_standard hc hK oM i ha
    · have hv : |C.toChain.slimChartCoord i p -
          (P.toLocalChartFamily.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| <
          1 / 800 := C.toChain.slim_axis_value hc i hp.1 hp.2
      have h := norm_lt_of_level_of_straight_line (V := ℝ) ht hℓ
        (by rw [Real.norm_eq_abs]; exact ha) (by rw [Real.norm_eq_abs]; exact hv)
        (by simpa only [smul_eq_mul] using hlev)
      rwa [Real.norm_eq_abs] at h

theorem circle_and_slim_rows (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3) :
    type_of% (C.circle_row hβ hd) ∧ type_of% (C.slim_row hK oM) :=
  ⟨C.circle_row hβ hd, C.slim_row hK oM⟩

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse

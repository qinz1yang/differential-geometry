import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartPacketsC14ZeroTypes
import DifferentialGeometry.Geometry.Fibration.ActualStageChain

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

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace Gaf02Chain

variable {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem tube_open_smooth_G47 (C : Gaf02Chain P Kj Ξ Γ S eg c cw) (st : Fin 3) :
    IsOpen (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (S st * ρ (C.sel st x))) ∧
      ContDiffOn ℝ ∞ (C.slot st).map
        (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (S st * ρ (C.sel st x))) :=
  ⟨isOpen_biUnion fun _ _ => isOpen_ball, (C.slot st).smooth⟩

theorem fc30_row_chain_G47 (C : Gaf02Chain P Kj Ξ Γ S eg c cw) :
    (ContDiff ℝ ∞ (markerLocalitySourceCutoff lc87EdgeTransition (fun j => ρ j.1)
        (gafCircleVector P) (gafCircleMarker P)) ∧
      (∀ z, (markerLocalitySourceCutoff lc87EdgeTransition (fun j => ρ j.1) (gafCircleVector P)
        (gafCircleMarker P)) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
          p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) →
        (markerLocalitySourceCutoff lc87EdgeTransition (fun j => ρ j.1) (gafCircleVector P)
          (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p) = 1) ∧
      (∀ p, cgpGlobalMap P.toLocalChartFamily P.zero p ∈ tsupport (markerLocalitySourceCutoff
          lc87EdgeTransition (fun j => ρ j.1) (gafCircleVector P) (gafCircleMarker P)) →
        (∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
          p ∈ ball j.1 (200 * ρ j.1) ∧
            ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ ≤ 13 / 2) ∧
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈
          ⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ball x (S 0 * ρ (C.sel 0 x))) ∧
      (∀ p, ‖fderiv ℝ (markerLocalitySourceCutoff lc87EdgeTransition (fun j => ρ j.1)
          (gafCircleVector P) (gafCircleMarker P)) (cgpGlobalMap P.toLocalChartFamily P.zero p)‖ ≤
        gafCutoffConstant / ρ p)) ∧
    (IsOpen {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      ContDiffOn ℝ ∞ (gafStageTwoCutoff P.toLocalChartFamily P.zero)
        {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} ∧
      (∀ z, (gafStageTwoCutoff P.toLocalChartFamily P.zero) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
          |P.edge.coord j.1 p| < 6 * Δ ∧ cgpHeight P.toLocalChartFamily p < 6 * Δ) →
        (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p) = 1) ∧
      (∀ p, C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
        (∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
          |P.edge.coord j.1 p| < 7 * Δ ∧ cgpHeight P.toLocalChartFamily p < 7 * Δ) ∧
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈
          ⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ball x (S 1 * ρ (C.sel 1 x))) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        0 < gafScaleMarker P.toLocalChartFamily P.zero ((1 - t) • cgpGlobalMap P.toLocalChartFamily
            P.zero p + t • C.g₁ p) ∧
        ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
            P.toLocalChartFamily P.zero p + t • C.g₁ p)‖ ≤ gafCutoffConstant / ρ p) ∧
    (ContDiff ℝ ∞ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∧
      (∀ z, (gafStageThreeCutoff P.toLocalChartFamily P.zero) z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) →
        (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p) = 1) ∧
      (∀ p, C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
        (∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
            7 * (10 ^ 5 * Δ)) ∧
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈
          ⋃ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ball x (S 2 * ρ (C.sel 2 x))) ∧
      ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) ((1 - t) • cgpGlobalMap
            P.toLocalChartFamily P.zero p + t • C.g₂ p)‖ ≤ gafCutoffConstant / ρ p) ∧
    ∀ st, IsOpen (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (S st * ρ (C.sel st x))) ∧
      ContDiffOn ℝ ∞ (C.slot st).map
        (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (S st * ρ (C.sel st x))) := by
  have bindings := C.cutoff_bindings
  refine ⟨?_, ⟨isOpen_lt continuous_const
    (gafScaleMarker P.toLocalChartFamily P.zero).continuous, ?_⟩, ?_,
    C.tube_open_smooth_G47⟩
  · refine And.imp_right ?_ bindings.1
    intro tail
    refine And.imp_right ?_ tail
    intro tail
    refine And.imp_right ?_ tail
    intro tail
    refine ⟨fun p hp => ⟨tail.1 p hp, ?_⟩, tail.2⟩
    have ht := (C.stage_input_mem_tube p).1 hp
    exact mem_biUnion ht.1 ht.2
  · refine And.imp_right ?_ bindings.2.1
    intro tail
    refine And.imp_right ?_ tail
    intro tail
    refine And.imp_right ?_ tail
    intro tail
    refine ⟨fun p hp => ⟨tail.1 p hp, ?_⟩, tail.2⟩
    have ht := (C.stage_input_mem_tube p).2.1 hp
    exact mem_biUnion ht.1 ht.2
  · refine And.imp_right ?_ bindings.2.2
    intro tail
    refine And.imp_right ?_ tail
    intro tail
    refine And.imp_right ?_ tail
    intro tail
    refine ⟨fun p hp => ⟨tail.1 p hp, ?_⟩, tail.2⟩
    have ht := (C.stage_input_mem_tube p).2.2 hp
    exact mem_biUnion ht.1 ht.2

end Gaf02Chain

theorem fc30_final_family_chain_G47 {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw) (p : X) :
    ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) (C.g₁ p)‖ ≤ gafCutoffConstant / ρ p ∧
      ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) (C.g₂ p)‖ ≤
        gafCutoffConstant / ρ p ∧
      (C.g₁ p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
        ∃ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
          (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.g₁ p) ∈
            ball x (S 1 * ρ (C.sel 1 x))) ∧
      (C.g₂ p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
        ∃ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
          (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.g₂ p) ∈
            ball x (S 2 * ρ (C.sel 2 x))) := by
  have bindings := C.cutoff_bindings
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, fun hp => ?_, fun hp => ?_⟩
  · simpa only [sub_self, zero_smul, zero_add, one_smul] using
      (bindings.2.1.2.2.2.2 p 1 ht).2
  · simpa only [sub_self, zero_smul, zero_add, one_smul] using
      bindings.2.2.2.2.2.2 p 1 ht
  · have h := (C.stage_input_mem_tube p).2.1 hp
    exact ⟨(gafStageQ P.toLocalChartFamily P.zero 1).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero p), h.1, h.2⟩
  · have h := (C.stage_input_mem_tube p).2.2 hp
    exact ⟨(gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero p), h.1, h.2⟩

end DifferentialGeometry.Geometry.Collapse

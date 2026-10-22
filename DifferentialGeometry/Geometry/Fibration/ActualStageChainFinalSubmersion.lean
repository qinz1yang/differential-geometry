import DifferentialGeometry.Geometry.Fibration.ActualStageChainFinalBases
import DifferentialGeometry.Geometry.Fibration.ActualStageChainStageSubmersion
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSubmersionSlim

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

theorem surjective_mfderiv_congr_BAS {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : M → F}
    (h : f = f') {x : M} (hs : Surjective (mfderiv I 𝓘(ℝ, F) f' x)) :
    Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  subst h
  exact hs

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace Gaf02Chain

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_kappa_final_eq_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (fun q => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
        ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) =
      fun q => ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) (C.stageMap_BAS 0 q) := by
  funext q
  rw [C.final_factor_BAS 0 q, smul_apply, smul_apply, (C.theta_retains_circle_BAS j _).1]

theorem edge_kappa_final_eq_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (j : P.edge.finite_centres.toFinset) :
    (fun q => ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) =
      fun q => ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.stageMap_BAS 1 q) := by
  funext q
  rw [C.final_factor_BAS 1 q, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (C.theta_retains_edge_BAS j _).1]

theorem slim_kappa_final_eq_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    (fun q => ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) =
      fun q => ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.stageMap_BAS 2 q) := by
  funext q
  rw [C.final_factor_BAS 2 q]
  rfl

theorem final_submersion_circle_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p) ∈
        C.finalBase_BAS 0 ∩ markedCondition_BPRE (gafCircleVector P.toLocalChartPackets j)
          (gafCircleMarker P.toLocalChartPackets j) (ρ j.1) 1 ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun q =>
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
          ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q))) p) := by
  refine ⟨?_, ?_⟩
  · rw [C.finalBase_inter_circle_BAS j, C.final_factor_BAS 0 p]
    exact Set.mem_image_of_mem _ (C.circle_mem_patch_of_domain5_BAS j hp hη)
  · exact surjective_mfderiv_congr_BAS (C.circle_kappa_final_eq_BAS j)
      (C.stage_submersion_circle_BAS R j hp (hη.trans (by norm_num)))

theorem final_submersion_edge_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) (j : P.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hη : |P.edge.coord j.1 p| < 5 * Δ)
    (ht : cgpHeight P.toLocalChartFamily p < 5 * Δ) :
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E p) ∈
        C.finalBase_BAS 1 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q))) p) := by
  have h56 : 5 * Δ < 6 * Δ :=
    mul_lt_mul_of_pos_right (by norm_num : (5 : ℝ) < 6)
      (lt_of_lt_of_le zero_lt_one C.std.2.1)
  refine ⟨?_, surjective_mfderiv_congr_BAS (I := 𝓘(ℝ, E3)) (x := p)
    (C.edge_kappa_final_eq_BAS j)
    (C.stage_submersion_edge_BAS R j hp (hη.trans h56) (ht.trans h56))⟩
  exact (Set.ext_iff.mp (C.finalBase_inter_edge_BAS j) _).mpr
    ⟨C.stageMap_BAS 1 p, C.edge_mem_patch_of_domain5_BAS j hp hη ht,
      (C.final_factor_BAS 1 p).symm⟩

theorem final_submersion_slim_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (1000000 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 5 * (10 ^ 5 * Δ)) :
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E p) ∈
        C.finalBase_BAS 2 ∩ markedCondition_BPRE
          (axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∧
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun q =>
        ((ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q))) p) := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  refine ⟨?_, ?_⟩
  · rw [C.finalBase_inter_slim_BAS j, C.final_factor_BAS 2 p]
    exact Set.mem_image_of_mem _ (C.slim_mem_patch_of_domain5_BAS j hp hη)
  · exact surjective_mfderiv_congr_BAS (C.slim_kappa_final_eq_BAS j)
      (C.stage_submersion_slim_BAS R j hp
        (hη.trans (mul_lt_mul_of_pos_right (by norm_num)
          (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hΔ)))))

theorem final_mem_finalBase_BAS (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5_BAS P.toLocalChartPackets st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) ∈ C.finalBase_BAS st := by
  revert hp
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => Fin.cases ?_ (fun m => Fin.elim0 m) k) i) st
  · intro hp
    exact hp.elim fun j hj => (C.final_submersion_circle_BAS R j hj.1 hj.2).1.1
  · intro hp
    exact hp.elim fun j hj => (C.final_submersion_edge_BAS R j hj.1 hj.2.1 hj.2.2).1.1
  · intro hp
    exact hp.elim fun j hj => (C.final_submersion_slim_BAS R j hj.1 hj.2).1.1

end Gaf02Chain

end DifferentialGeometry.Geometry.Collapse

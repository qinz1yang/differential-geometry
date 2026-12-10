module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Solution

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

structure IsBackgroundLowRegularitySolutionAt (g₀ g_bg : SmoothRiemannianMetric I M)
    (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters) {T : ℝ} (hT : 0 < T)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (Rcap : ℝ) : Prop where
  bounds : LowRegularity.Uniform.Bounds.HasLowRegularityBoundsAt (I := I) (M := M) g₀ g_bg K
  solve : LowRegularity.Uniform.Bounds.IsBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K bounds hT u gforce
  time_le_horizon : T ≤ LowRegularity.Uniform.Bounds.lowRegularityTimeHorizon K.top K.base K.slope K.zeroBd K.outer K.realize
  stateRadius_le : LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize ≤ Rcap

namespace IsBackgroundLowRegularitySolutionAt

variable {g₀ g_bg : SmoothRiemannianMetric I M} {K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters}
  {T : ℝ} {hT : 0 < T} {hT1 : T ≤ 1}
  {u : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T}
  {gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
  {Rcap : ℝ}

theorem metric_realization
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤
          K.realize →
        gFibreOpBound (I := I) (M := M) g₀
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) K.threshold :=
  h.bounds.metric_realization

theorem threshold_nonneg
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    0 ≤ K.threshold :=
  h.bounds.threshold_nonneg

theorem threshold_le_third
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    K.threshold ≤ 1 / 3 :=
  h.bounds.threshold_le_third

theorem smoothCore_continuous
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g_bg K.threshold_lt
      (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀
        (Ctop := K.top) (B1 := K.slope) (ρ := K.outer)
        K.realize_pos.le h.metric_realization)) :=
  h.bounds.smoothCore_continuous

theorem remainder_continuous
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    Continuous (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt
      K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos h.metric_realization) :=
  h.bounds.remainder_continuous

theorem remainder_lipschitz
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    ∀ v w : lowerState (I := I) (M := M) g₀ 1
      (LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize),
    ‖LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg
          K.slope_nonneg K.outer_pos K.realize_pos h.metric_realization v -
        LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg
          K.slope_nonneg K.outer_pos K.realize_pos h.metric_realization w‖ ≤
      K.top * LowRegularity.Uniform.Bounds.lowRegularityOuterRadius K.top K.outer K.realize *
          ‖(v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
            (((1 : ℕ) : ℝ) + 2)) - w.1‖ +
        K.base *
          ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
            ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2)) - w.1)‖ +
        K.slope *
            (‖(v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2))‖ +
              ‖(w.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖) *
          ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
            ((v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2)) - w.1)‖ :=
  h.bounds.remainder_lipschitz

theorem remainder_zero_bound
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    ‖LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt K.top_nonneg
        K.slope_nonneg K.outer_pos K.realize_pos h.metric_realization
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1
          (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos
            K.realize_pos).le⟩‖ ≤ K.zeroBd :=
  h.bounds.remainder_zero_bound

theorem forcing_norm_le_quarter_radius
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    ‖gforce‖ ≤ LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize / 4 :=
  h.solve.force_bound

theorem forcing_ae_eq_remainder
    (h : IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g₀ g_bg K hT u gforce Rcap) :
    gforce =ᵐ[timeMeasure T]
      (fun t => LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg K.threshold_lt
        K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos h.metric_realization
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ 1
            (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos
              K.realize_pos).le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) ((1 : ℕ) : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2))
            gforce) t)) :=
  h.solve.force_eq

end IsBackgroundLowRegularitySolutionAt

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Solution

end

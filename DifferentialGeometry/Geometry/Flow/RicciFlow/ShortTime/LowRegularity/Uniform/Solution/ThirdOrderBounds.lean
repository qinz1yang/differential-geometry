module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Forcing.GalerkinSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.SmallPerturbationBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.GalerkinSobolevThreeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Solution.FatouLimitBounds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Solution

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Spectral
  (eigenIdxFinset finiteEigenComboHs galerkinEnergy smoothCcToTensorHs)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_uniform_background_lowRegularity_solution_with_galerkin_energy_three_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ K : Bounds.LowRegularityBoundParameters,
      LowRegularity.Solution.HasUniformLowRegularityBounds (I := I) (M := M) gBase Λ K ∧
        ∃ (T : ℝ) (hT : 0 < T) (_ : T ≤ 1),
          ∀ (g : SmoothRiemannianMetric I M),
            MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
            (∀ a : ℕ, a ≤ 3 →
              MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
            ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M)
                ((1 : ℕ) : ℝ) T)
              (gforce : timeL2
                (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
              (fseq : ℕ → timeL2
                (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T)
              (Φ : ℝ),
              Background.Solution.IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g gBase K
                  hT
                  u gforce (Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize) ∧
                (∀ (i : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
                  ∀ t ∈ Set.Icc (0 : ℝ) T,
                    Tendsto
                      (fun N => Galerkin.galerkinSolutionMode (I := I) (M := M) g fseq N t i)
                      atTop
                      (𝓝 (perModeConvolution
                        (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
                        (fun s => (timeModeCoeff (I := I) (M := M) gforce i) s) t))) ∧
                ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
                  galerkinEnergy (I := I) (M := M)
                    (eigenIdxFinset (I := I) (M := M) g N)
                    (Galerkin.galerkinSolutionMode (I := I) (M := M) g fseq N) 3 t ≤ Φ := by
  obtain ⟨delta, R0, hdelta, hdeltathird, hR0, _hR0one, hpair⟩ :=
    Pairing.galerkin_background_action_sobolev_three_pairing_bound_of_low_view_norm_le (I := I) (M := M) hDim gBase hΛ one_pos
  obtain ⟨K, hKuniform, hKdelta, hKstate⟩ :=
    Bounds.exists_lowBounds_at (I := I) (M := M) hDim gBase hΛ
      hdelta hdeltathird hR0
  subst delta
  let T : ℝ :=
    Bounds.lowRegularityTimeHorizon K.top K.base K.slope K.zeroBd K.outer K.realize
  have hT : 0 < T := by
    exact Bounds.lowRegularityTimeHorizon_pos K.top_nonneg K.base_nonneg K.slope_nonneg
      K.zero_nonneg K.outer_pos K.realize_pos
  have hT1 : T ≤ 1 := Bounds.lowRegularityTimeHorizon_le_one
  refine ⟨K, hKuniform, T, hT, hT1, ?_⟩
  intro g hEq hjet
  have hK := hKuniform.bounds g hEq hjet
  obtain ⟨u, gforce, hsolve⟩ :=
    Bounds.exists_background_lowRegularity_solution (I := I) (M := M) g gBase K hK hT le_rfl
  let hsolveAt : Background.Solution.IsBackgroundLowRegularitySolutionAt (I := I) (M := M) g gBase K hT
      u gforce (Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize) := {
    bounds := hK
    solve := hsolve
    time_le_horizon := le_rfl
    stateRadius_le := le_rfl
  }
  obtain ⟨fseq, _hconv, hmode, hpack⟩ :=
    Background.Forcing.exists_galerkin_projected_forcing_sequence_with_mode_convergence_background (I := I) (M := M) g gBase K hT hT1
      u gforce hsolveAt
  obtain ⟨G, hG, hpairG⟩ := hpair g hEq hjet
  let R : ℝ := Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize
  have hR : 0 ≤ R :=
    (Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg
      K.outer_pos K.realize_pos).le
  let hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) K.threshold :=
    Bounds.lowRegularityMetricRealization (I := I) (M := M) g K.realize_pos.le hK.metric_realization
  have hpair' := hpairG hR hKstate K.threshold_lt hreal
  have hpair'' : ∀
      (F : Finset (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
      (c : Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ),
      ‖Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g 1
          (finiteEigenComboHs (I := I) (M := M) g F c
            (((1 : ℕ) : ℝ) + 2))‖ ≤ R →
      2 * |∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
            (c i * (Background.Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase hR
              K.threshold_lt hreal F c).coeff i)| ≤
        (∑ i ∈ F,
          Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
          G * ((∑ i ∈ F,
            Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2) +
            (∑ i ∈ F,
              Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                (c i) ^ 2) ^ 2) := by
    intro F c hc
    simpa only [one_mul, R] using hpair' F c hc
  have hL2H3 : ∀ N : ℕ, ∫ t,
      galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g N)
        (Galerkin.galerkinSolutionMode (I := I) (M := M) g fseq N) 3 t ∂(timeMeasure T) ≤
      ((1 + T) * (R / 4)) ^ 2 := by
    intro N
    exact Galerkin.galerkin_energy_three_integral_bound (I := I) (M := M) g hT N fseq _
      ((hpack N).2.2.1) ((hpack N).2.2.2.2.2)
  obtain ⟨Φ, hΦ⟩ :=
    exists_uniform_galerkin_energy_three_bound_background_of_pairing_bounds (I := I) (M := M) g gBase hT
      K.threshold_lt hK.threshold_nonneg hK.threshold_le_third
      K.top_nonneg K.base_nonneg K.slope_nonneg K.outer_pos K.realize_pos
      hK.metric_realization hK.smoothCore_continuous hK.remainder_lipschitz hG
      (by
        intro F c hc
        have hc' : ‖Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g 1
            (finiteEigenComboHs (I := I) (M := M) g F c
              (((1 : ℕ) : ℝ) + 2))‖ ≤ R := by
          exact hc
        have haction :
            Background.Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase
                (Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg
                  K.outer_pos K.realize_pos).le K.threshold_lt
                (Bounds.lowRegularityMetricRealization (I := I) (M := M) g
                  K.realize_pos.le hK.metric_realization) F c =
              Background.Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase hR
                K.threshold_lt hreal F c := by
          rfl
        rw [haction]
        exact hpair'' F c hc') fseq
      (fun N => (hpack N).2.1) (fun N => (hpack N).2.2.1) hL2H3
  refine ⟨u, gforce, fseq, Φ, hsolveAt, ?_, hΦ⟩
  intro i t ht
  simpa only [Galerkin.galerkinSolutionMode] using hmode i t ht

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Solution

end

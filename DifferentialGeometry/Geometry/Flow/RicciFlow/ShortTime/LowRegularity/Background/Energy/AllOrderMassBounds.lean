module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Energy.HigherOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.HigherOrder

public section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Energy

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_galerkin_approximation_with_uniform_all_order_energy_bounds_background
    (g₀ g_bg : SmoothRiemannianMetric I M) (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    {Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : Background.Solution.IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2
        (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      Energy.HasUniformGalerkinEnergyBounds (I := I) (M := M) g₀ gforce fseq := by
  classical
  have hsol := And.left hlo
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_energy_five_bound_background (I := I) (M := M)
    g₀ g_bg K hT hT1 u gforce hlo
  obtain ⟨A, B, hgate, _hA3, _hB3, ε, hε, hbudget⟩ := hlo.exists_absorption_constants_and_margin
  obtain ⟨κ, hhm, hκA⟩ := hgate.2.2.2.2.2
  have hrate : 0 ≤ K.threshold / (1 - K.threshold) ^ 2 :=
    div_nonneg hsol.threshold_nonneg (sq_nonneg _)
  have hstate : 0 ≤ LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize :=
    (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos).le
  have hκrate : κ * (K.threshold / (1 - K.threshold) ^ 2) ≤
      A * (K.threshold / (1 - K.threshold) ^ 2) :=
    mul_le_mul_of_nonneg_right hκA hrate
  have hBstate : 0 ≤ B * LowRegularity.Uniform.Bounds.lowRegularityStateRadius K.top K.slope K.outer K.realize :=
    mul_nonneg hgate.2.1 hstate
  have habs : κ * (K.threshold / (1 - K.threshold) ^ 2) + ε < 1 := by
    linarith only [hκrate, hBstate, hbudget]
  have hhigh := exists_uniform_galerkin_energy_bound_all_orders_above_five_background (I := I) (M := M)
    g₀ g_bg K u gforce Rcap hsol hpath hhm hε habs
  refine ⟨fseq, hpath.1, ?_⟩
  intro k
  cases k with
  | zero =>
      obtain ⟨Φ5, hE5⟩ := hpath.2.2.2.2
      refine ⟨Φ5, ?_⟩
      simpa only [Nat.cast_zero, add_zero] using hE5
  | succ k =>
      obtain ⟨Φ, hΦ⟩ := hhigh k
      refine ⟨Φ, ?_⟩
      intro N t ht
      have hidx : (5 : ℝ) + ((Nat.succ k : ℕ) : ℝ) = 6 + (k : ℝ) := by
        push_cast
        ring
      rw [hidx]
      exact hΦ N t ht

theorem per_mode_limit_weighted_energy_bound_all_orders_background
    (g₀ g_bg : SmoothRiemannianMetric I M) (K : LowRegularity.Uniform.Bounds.LowRegularityBoundParameters)
    {Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : Background.Solution.IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun s => (timeModeCoeff (I := I) (M := M) gforce i) s) t) ^ 2) ∧
        ∑' i, Analysis.Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun s => (timeModeCoeff (I := I) (M := M) gforce i) s) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_with_uniform_all_order_energy_bounds_background (I := I) (M := M)
    g₀ g_bg K hT hT1 u gforce hlo
  intro σ
  obtain ⟨k, hk⟩ := exists_nat_ge (σ - 5)
  have hστ : σ ≤ 5 + (k : ℝ) := by linarith
  obtain ⟨Φ, hΦ⟩ := hpath.2 k
  refine ⟨Φ, ?_⟩
  exact Galerkin.weightedEnergyLimit_bound (I := I) (M := M)
    g₀ gforce fseq hpath.1 hστ hΦ

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Energy

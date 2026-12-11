module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletEigenBasis
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.QuasilinearMetricShortTimeExistence

@[expose] public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary





open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletMildData.DirichletHeatSemigroup.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def dirichletHeatSemigroup
    (g : SmoothRiemannianMetric (DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) M) :
    BoundedC0Semigroup
      (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g)) :=
  abstractSpectralBoundedC0Semigroup (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i)

@[simp] theorem dirichletHeatSemigroup_apply
    (g : SmoothRiemannianMetric (DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) M) (t : ℝ) :
    dirichletHeatSemigroup g t =
      abstractSpectralSemigroup (dirichletLaplacianHilbertBasis g)
        (fun i => dirichletLaplacianEigenvalue_nonneg i) t :=
  rfl

def dirichletHeatDuhamel
    (g : SmoothRiemannianMetric (DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    (F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    (t : ℝ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g) :=
  abstractSpectralDuhamel (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i) u₀ F t

theorem dirichletHeatDuhamel_repr_apply
    (g : SmoothRiemannianMetric (DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    {F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g)}
    (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t)
    (i : DirichletLaplacianEigenIndex g) :
    ((dirichletLaplacianHilbertBasis g).repr
      (dirichletHeatDuhamel g u₀ F t) : DirichletLaplacianEigenIndex g → ℝ) i =
      Real.exp (-(dirichletLaplacianEigenvalue i) * t) *
          ((dirichletLaplacianHilbertBasis g).repr u₀ :
            DirichletLaplacianEigenIndex g → ℝ) i +
        ∫ τ in (0 : ℝ)..t,
          Real.exp (-(dirichletLaplacianEigenvalue i) * (t - τ)) *
            ((dirichletLaplacianHilbertBasis g).repr (F τ) :
              DirichletLaplacianEigenIndex g → ℝ) i := by
  exact abstractSpectralDuhamel_repr_apply
    (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i) u₀ hF ht i

theorem dirichletHeat_mild_solution_exists
    (g : SmoothRiemannianMetric (DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    (F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    (hF : Continuous F) :
    ∃ T : ℝ, ∃ u : ℝ →
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g),
      DifferentialGeometry.Analysis.Parabolic.QuasiLinear.IsLinearTensorParabolicMildSolution
        (dirichletHeatSemigroup g) u₀ F T u := by
  exact DifferentialGeometry.Analysis.Parabolic.QuasiLinear.exists_linear_tensor_parabolic_mild_solution
    (dirichletHeatSemigroup g) u₀ F hF

theorem dirichletHeat_mild_solution_unique
    (g : SmoothRiemannianMetric (DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    (F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g))
    {T : ℝ} {u v : ℝ →
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.DirichletHeatSemigroup.halfSpaceModel n) (M := M) g)}
    (hu : DifferentialGeometry.Analysis.Parabolic.QuasiLinear.IsLinearTensorParabolicMildSolution
      (dirichletHeatSemigroup g) u₀ F T u)
    (hv : DifferentialGeometry.Analysis.Parabolic.QuasiLinear.IsLinearTensorParabolicMildSolution
      (dirichletHeatSemigroup g) u₀ F T v) :
    Set.EqOn u v (Set.Icc (0 : ℝ) T) := by
  intro t ht
  rw [hu.2.2.2 t ht, hv.2.2.2 t ht]





end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end
end

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary





open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev DirichletMildData.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def dirichletSmoothInitialData
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : SmoothScalarDirichlet g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g) :=
  smoothToLpDirichlet g u₀

omit [T2Space M] [CompactSpace M] in
theorem smoothScalarDirichlet_contMDiff
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : SmoothScalarDirichlet g) :
    ContMDiff (DirichletMildData.halfSpaceModel n) 𝓘(Real, Real) ∞ u₀.toFun :=
  u₀.smooth

omit [T2Space M] [CompactSpace M] in
theorem smoothScalarDirichlet_support_subset_interior
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : SmoothScalarDirichlet g) :
    tsupport u₀.toFun ⊆ (DirichletMildData.halfSpaceModel n).interior M :=
  u₀.interior_support

@[simp] theorem dirichletSmoothInitialData_apply
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : SmoothScalarDirichlet g) :
    dirichletSmoothInitialData g u₀ = smoothToLpDirichlet g u₀ :=
  rfl

theorem dirichletHeatSemigroup_initial_data
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g)) :
    dirichletHeatSemigroup g 0 u₀ = u₀ := by
  rw [dirichletHeatSemigroup_apply]
  have hzero := abstractSpectralSemigroup_apply_zero
    (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i)
  have hzero' := congrArg
    (fun L : (Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g)) => L u₀) hzero
  simpa using hzero'

theorem dirichletHeatSemigroup_initial_data_smooth
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : SmoothScalarDirichlet g) :
    dirichletHeatSemigroup g 0 (dirichletSmoothInitialData g u₀) =
      dirichletSmoothInitialData g u₀ := by
  exact dirichletHeatSemigroup_initial_data g
    (dirichletSmoothInitialData g u₀)

theorem dirichletHeatSemigroup_tendsto_initial_data
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g)) :
    Tendsto (fun t : ℝ => dirichletHeatSemigroup g t u₀)
      (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 u₀) := by
  change Tendsto
    (fun t : ℝ => abstractSpectralSemigroup
      (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) t u₀)
    (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 u₀)
  exact abstractSpectralSemigroup_continuous_at_zero
    (dirichletLaplacianHilbertBasis g)
    (fun i => dirichletLaplacianEigenvalue_nonneg i) u₀

theorem dirichletHeatDuhamel_initial_data
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g))
    (F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g)) :
    dirichletHeatDuhamel g u₀ F 0 = u₀ := by
  unfold dirichletHeatDuhamel
  exact QuasiLinear.duhamel_zero
    (dirichletHeatSemigroup g) u₀ F

theorem dirichletHeatDuhamel_zero_forcing
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g))
    (t : ℝ) :
    dirichletHeatDuhamel g u₀ (fun _ : ℝ => (0 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g))) t =
      dirichletHeatSemigroup g t u₀ := by
  unfold dirichletHeatDuhamel abstractSpectralDuhamel
  unfold DifferentialGeometry.Analysis.Parabolic.QuasiLinear.duhamel
  change abstractSpectralBoundedC0Semigroup
      (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) t u₀ +
      ∫ τ in (0 : ℝ)..t,
        abstractSpectralBoundedC0Semigroup
          (dirichletLaplacianHilbertBasis g)
          (fun i => dirichletLaplacianEigenvalue_nonneg i) (t - τ) 0 =
    abstractSpectralBoundedC0Semigroup
      (dirichletLaplacianHilbertBasis g)
      (fun i => dirichletLaplacianEigenvalue_nonneg i) t u₀
  simp only [map_zero, intervalIntegral.integral_zero, add_zero]

theorem dirichletHeat_mild_solution_exists_unique_on_Icc
    (g : SmoothRiemannianMetric (DirichletMildData.halfSpaceModel n) M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g))
    (F : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g))
    (hF : Continuous F) :
    ∃ T : ℝ, ∃ u : ℝ →
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g),
      DifferentialGeometry.Analysis.Parabolic.QuasiLinear.IsLinearTensorParabolicMildSolution
        (dirichletHeatSemigroup g) u₀ F T u ∧
      ∀ v : ℝ →
        Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletMildData.halfSpaceModel n) (M := M) g),
        DifferentialGeometry.Analysis.Parabolic.QuasiLinear.IsLinearTensorParabolicMildSolution
          (dirichletHeatSemigroup g) u₀ F T v →
        Set.EqOn u v (Set.Icc (0 : ℝ) T) := by
  obtain ⟨T, u, hu⟩ := dirichletHeat_mild_solution_exists g u₀ F hF
  refine ⟨T, u, hu, ?_⟩
  intro v hv
  exact dirichletHeat_mild_solution_unique g u₀ F hu hv





end DifferentialGeometry.Analysis.Elliptic.WithBoundary

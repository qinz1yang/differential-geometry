module

public import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Inclusion
public import DifferentialGeometry.Analysis.Spectral.HilbertScale.Diagonal

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Hs

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

abbrev Laplacian.I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

instance dirichletSobolevWeightPositive
    (g : SmoothRiemannianMetric (Laplacian.I_half n) M) (σ : ℝ) :
    DifferentialGeometry.Analysis.Spectral.PositiveWeights
      (fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i σ) :=
  ⟨fun i => dirichletSobolevWeight_pos i σ⟩

variable {g : SmoothRiemannianMetric (Laplacian.I_half n) M} {σ : ℝ}


noncomputable def dirichletHsWeightedEquiv
    (g : SmoothRiemannianMetric (Laplacian.I_half n) M) (σ : ℝ) :
    DirichletHs g σ ≃ₗᵢ[ℝ]
      DifferentialGeometry.Analysis.Spectral.WeightedL2
        (fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i σ) where
  toFun T :=
    { coeff := T.coeff
      weighted_summable := T.weighted_summable }
  invFun U :=
    { coeff := U.coeff
      weighted_summable := U.weighted_summable }
  map_add' S T := by
    apply DifferentialGeometry.Analysis.WeightedL2.ext
    funext i
    rfl
  map_smul' c T := by
    apply DifferentialGeometry.Analysis.WeightedL2.ext
    funext i
    rfl
  left_inv T := by
    apply DirichletHs.ext
    rfl
  right_inv U := by
    apply DifferentialGeometry.Analysis.WeightedL2.ext
    rfl
  norm_map' T := by
    rw [DirichletHs.norm_eq_sqrt_tsum,
      DifferentialGeometry.Analysis.WeightedL2.norm_eq_sqrt_tsum]
    rfl

theorem laplacianDiagonalBound
    (i : DirichletLaplacianEigenIndex g) :
    |(-dirichletLaplacianEigenvalue i)| *
        Real.sqrt (dirichletSobolevWeight i σ /
          dirichletSobolevWeight i (σ + 2)) ≤ 1 := by
  have hb : (0 : ℝ) < 1 + dirichletLaplacianEigenvalue i :=
    lt_of_lt_of_le one_pos (one_le_one_add_dirichletLaplacianEigenvalue i)
  have hratio : dirichletSobolevWeight i σ /
      dirichletSobolevWeight i (σ + 2) = (1 + dirichletLaplacianEigenvalue i) ^ (-2 : ℝ) := by
    unfold dirichletSobolevWeight
    rw [← Real.rpow_sub hb]
    congr 1
    ring
  rw [abs_neg, abs_of_nonneg (dirichletLaplacianEigenvalue_nonneg i), hratio]
  have hsqrt : Real.sqrt ((1 + dirichletLaplacianEigenvalue i) ^ (-2 : ℝ)) =
      (1 + dirichletLaplacianEigenvalue i)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_two, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hb]
  rw [hsqrt, ← div_eq_mul_inv]
  rw [div_le_one hb]
  linarith [dirichletLaplacianEigenvalue_nonneg i]

local instance laplacianWeightPositiveTwo :
    DifferentialGeometry.Analysis.Spectral.PositiveWeights
      (fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i (σ + 2)) :=
  dirichletSobolevWeightPositive g (σ + 2)

noncomputable def laplacianDiagonalCLM
    (g : SmoothRiemannianMetric (Laplacian.I_half n) M) (σ : ℝ) :
    DifferentialGeometry.Analysis.Spectral.WeightedL2
        (fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i (σ + 2)) →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.WeightedL2
        (fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i σ) :=
  DifferentialGeometry.Analysis.Spectral.WeightedL2.diagonal
    (w := fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i σ)
    (v := fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i (σ + 2))
    (fun i => -dirichletLaplacianEigenvalue i) 1 zero_le_one
    (fun i => laplacianDiagonalBound (g := g) (σ := σ) i)

private theorem laplacianDiagonalCLM_opNorm_le_one :
    ‖laplacianDiagonalCLM g σ‖ ≤ 1 :=
  DifferentialGeometry.Analysis.Spectral.WeightedL2.diagonal_opNorm_le
    (w := fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i σ)
    (v := fun i : DirichletLaplacianEigenIndex g => dirichletSobolevWeight i (σ + 2))
    (fun i => -dirichletLaplacianEigenvalue i) 1 zero_le_one
    (fun i => laplacianDiagonalBound (g := g) (σ := σ) i)

noncomputable def dirichletHsLaplacian
    (g : SmoothRiemannianMetric (Laplacian.I_half n) M) (σ : ℝ) :
    DirichletHs g (σ + 2) →L[ℝ] DirichletHs g σ :=
  ((dirichletHsWeightedEquiv g σ).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((laplacianDiagonalCLM g σ).comp
      (dirichletHsWeightedEquiv g (σ + 2)).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem dirichletHsLaplacian_coeff
    (v : DirichletHs g (σ + 2))
    (i : DirichletLaplacianEigenIndex g) :
    (dirichletHsLaplacian g σ v).coeff i =
      -dirichletLaplacianEigenvalue i * v.coeff i := by
  change (-dirichletLaplacianEigenvalue i) * v.coeff i =
    -dirichletLaplacianEigenvalue i * v.coeff i
  rfl

theorem dirichletHsLaplacian_norm_le
    (v : DirichletHs g (σ + 2)) :
    ‖dirichletHsLaplacian g σ v‖ ≤ ‖v‖ := by
  change ‖laplacianDiagonalCLM g σ
    (dirichletHsWeightedEquiv g (σ + 2) v)‖ ≤ ‖v‖
  calc
    ‖laplacianDiagonalCLM g σ
        (dirichletHsWeightedEquiv g (σ + 2) v)‖
        ≤ ‖laplacianDiagonalCLM g σ‖ * ‖dirichletHsWeightedEquiv g (σ + 2) v‖ :=
          (laplacianDiagonalCLM g σ).le_opNorm _
    _ ≤ 1 * ‖dirichletHsWeightedEquiv g (σ + 2) v‖ :=
      mul_le_mul_of_nonneg_right laplacianDiagonalCLM_opNorm_le_one (norm_nonneg _)
    _ = 1 * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖v‖ := one_mul _

theorem dirichletHsLaplacian_opNorm_le_one :
    ‖dirichletHsLaplacian g σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact dirichletHsLaplacian_norm_le v

def dirichletHsOneSubLaplacian
    (g : SmoothRiemannianMetric (Laplacian.I_half n) M) (σ : ℝ) :
    DirichletHs g (σ + 2) →L[ℝ] DirichletHs g σ :=
  dirichletHsInclusion (by linarith) - dirichletHsLaplacian g σ

@[simp] theorem dirichletHsOneSubLaplacian_coeff
    (v : DirichletHs g (σ + 2))
    (i : DirichletLaplacianEigenIndex g) :
    (dirichletHsOneSubLaplacian g σ v).coeff i =
      (1 + dirichletLaplacianEigenvalue i) * v.coeff i := by
  change v.coeff i - (-dirichletLaplacianEigenvalue i * v.coeff i) = _
  ring

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

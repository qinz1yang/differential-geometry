module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1EigenBasis
public import DifferentialGeometry.Analysis.Sobolev.DirichletHs.Laplacian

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

abbrev EnergyDuality.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure

def dirichletHsOneEquivH1Compl
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M) :
    DirichletHs g 1 ≃ₗᵢ[ℝ] H1ComplDirichlet g :=
  (DirichletHs.rescaleEquivL2 (g := g) (σ := 1)).trans
    (dirichletH1HilbertBasis g).repr.symm

@[simp] theorem dirichletHsOneEquivH1Compl_repr
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g 1) :
    (dirichletH1HilbertBasis g).repr
        (dirichletHsOneEquivH1Compl g u) =
      DirichletHs.rescaleEquivL2 u := by
  rw [dirichletHsOneEquivH1Compl, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

def dirichletHsNegOneRieszEquivH1Compl
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M) :
    DirichletHs g (-1) ≃ₗᵢ[ℝ] H1ComplDirichlet g :=
  (DirichletHs.rescaleEquivL2 (g := g) (σ := -1)).trans
    (dirichletH1HilbertBasis g).repr.symm

@[simp] theorem dirichletHsNegOneRieszEquivH1Compl_repr
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g (-1)) :
    (dirichletH1HilbertBasis g).repr
        (dirichletHsNegOneRieszEquivH1Compl g u) =
      DirichletHs.rescaleEquivL2 u := by
  rw [dirichletHsNegOneRieszEquivH1Compl,
    LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

def dirichletHsNegOneEquivH1Dual
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M) :
    DirichletHs g (-1) ≃L[ℝ] (H1ComplDirichlet g →L[ℝ] ℝ) :=
  (dirichletHsNegOneRieszEquivH1Compl g).toContinuousLinearEquiv.trans
    (InnerProductSpace.toDual ℝ
      (H1ComplDirichlet g)).toContinuousLinearEquiv

def dirichletEnergyForm
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M) :
    H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ :=
  let L := H1ComplDirichletToLp g
  (innerSL ℝ :
      H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ) -
    (innerSL ℝ).bilinearComp L L

@[simp] theorem dirichletEnergyForm_apply
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u v : H1ComplDirichlet g) :
    dirichletEnergyForm g u v =
      inner ℝ u v - inner ℝ
        (H1ComplDirichletToLp g u) (H1ComplDirichletToLp g v) :=
  rfl

@[simp] theorem dirichletHsNegOneEquivH1Dual_apply
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g (-1)) (v : H1ComplDirichlet g) :
    dirichletHsNegOneEquivH1Dual g u v =
      inner ℝ (dirichletHsNegOneRieszEquivH1Compl g u) v :=
  rfl

theorem dirichletHsNegOneEquivH1Dual_norm
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g (-1)) :
    ‖dirichletHsNegOneEquivH1Dual g u‖ = ‖u‖ := by
  calc
    ‖dirichletHsNegOneEquivH1Dual g u‖ =
        ‖dirichletHsNegOneRieszEquivH1Compl g u‖ :=
      (InnerProductSpace.toDual ℝ
        (H1ComplDirichlet g)).norm_map _
    _ = ‖u‖ :=
      (dirichletHsNegOneRieszEquivH1Compl g).norm_map u

def dirichletBilinearFormToHs
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ) :
    DirichletHs g 1 →L[ℝ] DirichletHs g (-1) :=
  (dirichletHsNegOneEquivH1Dual g).symm.toContinuousLinearMap.comp
    (B.comp
      (dirichletHsOneEquivH1Compl g).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem dirichletBilinearFormToHs_apply
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ)
    (u : DirichletHs g 1) :
    dirichletBilinearFormToHs g B u =
      (dirichletHsNegOneEquivH1Dual g).symm
        (B (dirichletHsOneEquivH1Compl g u)) :=
  rfl

theorem dirichletHsNegOneEquivH1Dual_bilinearFormToHs
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ)
    (u : DirichletHs g 1) :
    dirichletHsNegOneEquivH1Dual g
        (dirichletBilinearFormToHs g B u) =
      B (dirichletHsOneEquivH1Compl g u) := by
  rw [dirichletBilinearFormToHs_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem dirichletBilinearFormToHs_norm_le
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : H1ComplDirichlet g →L[ℝ] H1ComplDirichlet g →L[ℝ] ℝ) :
    ‖dirichletBilinearFormToHs g B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro u
  rw [dirichletBilinearFormToHs_apply]
  have hdual :
      ‖(dirichletHsNegOneEquivH1Dual g).symm
          (B (dirichletHsOneEquivH1Compl g u))‖ =
        ‖B (dirichletHsOneEquivH1Compl g u)‖ := by
    have h := dirichletHsNegOneEquivH1Dual_norm g
      ((dirichletHsNegOneEquivH1Dual g).symm
        (B (dirichletHsOneEquivH1Compl g u)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [hdual]
  calc
    ‖B (dirichletHsOneEquivH1Compl g u)‖ ≤
        ‖B‖ * ‖dirichletHsOneEquivH1Compl g u‖ :=
      B.le_opNorm _
    _ = ‖B‖ * ‖u‖ := by
      rw [(dirichletHsOneEquivH1Compl g).norm_map]

def dirichletL2BilinearFormToHs
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : Lp ℝ 2
        (riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g →L[ℝ] ℝ) :
    DirichletHs g 0 →L[ℝ] DirichletHs g (-1) :=
  (dirichletHsNegOneEquivH1Dual g).symm.toContinuousLinearMap.comp
    (B.comp
      (dirichletHsZeroEquivL2 g).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem dirichletL2BilinearFormToHs_apply
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : Lp ℝ 2
        (riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g →L[ℝ] ℝ)
    (u : DirichletHs g 0) :
    dirichletL2BilinearFormToHs g B u =
      (dirichletHsNegOneEquivH1Dual g).symm
        (B (dirichletHsZeroEquivL2 g u)) :=
  rfl

theorem dirichletHsNegOneEquivH1Dual_l2BilinearFormToHs
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : Lp ℝ 2
        (riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g →L[ℝ] ℝ)
    (u : DirichletHs g 0) :
    dirichletHsNegOneEquivH1Dual g
        (dirichletL2BilinearFormToHs g B u) =
      B (dirichletHsZeroEquivL2 g u) := by
  rw [dirichletL2BilinearFormToHs_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem dirichletL2BilinearFormToHs_norm_le
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (B : Lp ℝ 2
        (riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g) →L[ℝ]
      H1ComplDirichlet g →L[ℝ] ℝ) :
    ‖dirichletL2BilinearFormToHs g B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro u
  rw [dirichletL2BilinearFormToHs_apply]
  have hdual :
      ‖(dirichletHsNegOneEquivH1Dual g).symm
          (B (dirichletHsZeroEquivL2 g u))‖ =
        ‖B (dirichletHsZeroEquivL2 g u)‖ := by
    have h := dirichletHsNegOneEquivH1Dual_norm g
      ((dirichletHsNegOneEquivH1Dual g).symm
        (B (dirichletHsZeroEquivL2 g u)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [hdual]
  calc
    ‖B (dirichletHsZeroEquivL2 g u)‖ ≤
        ‖B‖ * ‖dirichletHsZeroEquivL2 g u‖ :=
      B.le_opNorm _
    _ = ‖B‖ * ‖u‖ := by
      rw [(dirichletHsZeroEquivL2 g).norm_map]

private theorem dirichletEnergyForm_apply_basis
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : H1ComplDirichlet g) (i : DirichletLaplacianEigenIndex g) :
    dirichletEnergyForm g u (dirichletH1HilbertBasis g i) =
      (1 - i.1.1) * inner ℝ u (dirichletH1HilbertBasis g i) := by
  have hres := resolventDirichlet_inner_eq_lpFunctional g
    (H1ComplDirichletToLp g (dirichletH1HilbertBasis g i)) u
  rw [resolventDirichlet_H1ComplDirichletToLp_dirichletH1HilbertBasis,
    real_inner_smul_left] at hres
  rw [dirichletEnergyForm_apply, ← hres, real_inner_comm]
  ring

private theorem dirichletSobolevWeight_one_eq_resolvent_eigenvalue_inv
    {g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M}
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (1 : ℝ) = i.1.1⁻¹ := by
  unfold dirichletSobolevWeight dirichletLaplacianEigenvalue
  rw [Real.rpow_one]
  field_simp [(ne_of_gt (resolvent_eigenvalue_pos g i.1.property))]
  ring

private theorem dirichletSobolevWeight_neg_one_eq_resolvent_eigenvalue
    {g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M}
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (-1 : ℝ) = i.1.1 := by
  unfold dirichletSobolevWeight dirichletLaplacianEigenvalue
  rw [Real.rpow_neg_one]
  have h : (1 + (1 - i.1.1) / i.1.1) = i.1.1⁻¹ := by
    field_simp [(ne_of_gt (resolvent_eigenvalue_pos g i.1.property))]
    ring
  rw [h, inv_inv]

theorem H1ComplDirichletToLp_dirichletHsOneEquivH1Compl
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g 1) :
    H1ComplDirichletToLp g (dirichletHsOneEquivH1Compl g u) =
      dirichletHsZeroEquivL2 g
        (dirichletHsInclusion (show (0 : ℝ) ≤ 1 by norm_num) u) := by
  apply (dirichletLaplacianHilbertBasis g).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply]
  change _ = dirichletL2Coeff
    (dirichletHsZeroEquivL2 g
      (dirichletHsInclusion (show (0 : ℝ) ≤ 1 by norm_num) u)) i
  rw [DirichletHs.dirichletHsZeroEquivL2_dirichletL2Coeff,
    DirichletHs.dirichletHsInclusion_coeff]
  rw [real_inner_comm]
  have hcoord := congrArg
    (fun q : lp (fun _ : DirichletLaplacianEigenIndex g ↦ ℝ) 2 =>
      (q : DirichletLaplacianEigenIndex g → ℝ) i)
    (dirichletHsOneEquivH1Compl_repr g u)
  rw [HilbertBasis.repr_apply_apply,
    DirichletHs.rescaleEquivL2_apply,
    dirichletH1HilbertBasis_apply,
    real_inner_smul_left,
    inner_dirichletLaplacianEigenvector] at hcoord
  have hmu : 0 < i.1.1 :=
    resolvent_eigenvalue_pos g i.1.property
  have hsqrt : Real.sqrt i.1.1 ≠ 0 :=
    (Real.sqrt_pos.mpr hmu).ne'
  change Real.sqrt i.1.1 *
      (i.1.1⁻¹ * inner ℝ
        (H1ComplDirichletToLp g (dirichletHsOneEquivH1Compl g u))
        (dirichletLaplacianHilbertBasis g i)) =
    Real.sqrt (dirichletSobolevWeight i 1) * u.coeff i at hcoord
  rw [dirichletSobolevWeight_one_eq_resolvent_eigenvalue_inv,
    Real.sqrt_inv] at hcoord
  field_simp [hsqrt, (ne_of_gt (resolvent_eigenvalue_pos g i.1.property)), Real.sq_sqrt hmu.le] at hcoord
  rw [Real.sq_sqrt hmu.le] at hcoord
  exact mul_left_cancel₀ (ne_of_gt (resolvent_eigenvalue_pos g i.1.property)) hcoord

private theorem dirichletBilinearFormToHs_neg_energyForm_coeff
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g 1) (i : DirichletLaplacianEigenIndex g) :
    (dirichletBilinearFormToHs g (-dirichletEnergyForm g) u).coeff i =
      -dirichletLaplacianEigenvalue i * u.coeff i := by
  let y := dirichletBilinearFormToHs g (-dirichletEnergyForm g) u
  have hdual := DFunLike.congr_fun
    (dirichletHsNegOneEquivH1Dual_bilinearFormToHs
      g (-dirichletEnergyForm g) u)
    (dirichletH1HilbertBasis g i)
  change inner ℝ (dirichletHsNegOneRieszEquivH1Compl g y)
      (dirichletH1HilbertBasis g i) =
    -dirichletEnergyForm g (dirichletHsOneEquivH1Compl g u)
      (dirichletH1HilbertBasis g i) at hdual
  rw [real_inner_comm,
    ← (dirichletH1HilbertBasis g).repr_apply_apply,
    dirichletHsNegOneRieszEquivH1Compl_repr,
    DirichletHs.rescaleEquivL2_apply,
    dirichletEnergyForm_apply_basis,
    real_inner_comm,
    ← (dirichletH1HilbertBasis g).repr_apply_apply,
    dirichletHsOneEquivH1Compl_repr,
    DirichletHs.rescaleEquivL2_apply] at hdual
  simp only at hdual
  change Real.sqrt (dirichletSobolevWeight i (-1)) * y.coeff i =
    -((1 - i.1.1) *
      (Real.sqrt (dirichletSobolevWeight i 1) * u.coeff i)) at hdual
  change y.coeff i = -dirichletLaplacianEigenvalue i * u.coeff i
  have hμ : 0 < i.1.1 := resolvent_eigenvalue_pos g i.1.property
  have hsqrt : Real.sqrt i.1.1 ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  apply mul_left_cancel₀ hsqrt
  rw [dirichletSobolevWeight_neg_one_eq_resolvent_eigenvalue,
    dirichletSobolevWeight_one_eq_resolvent_eigenvalue_inv,
    Real.sqrt_inv] at hdual
  rw [hdual]
  unfold dirichletLaplacianEigenvalue
  field_simp [hsqrt, (ne_of_gt (resolvent_eigenvalue_pos g i.1.property))]
  rw [Real.sq_sqrt hμ.le]
  ring

theorem dirichletBilinearFormToHs_neg_energyForm_eq_laplacian
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M) :
    (dirichletBilinearFormToHs g (-dirichletEnergyForm g)).comp
        (dirichletHsInclusion (show (1 : ℝ) ≤ -1 + 2 by norm_num)) =
      dirichletHsLaplacian g (-1) := by
  apply ContinuousLinearMap.ext
  intro u
  apply DirichletHs.ext
  funext i
  rw [ContinuousLinearMap.comp_apply,
    dirichletBilinearFormToHs_neg_energyForm_coeff,
    DirichletHs.dirichletHsInclusion_coeff, dirichletHsLaplacian_coeff]

theorem dirichletHsNegOneRieszEquivH1Compl_inclusion_zero
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M) (u : DirichletHs g 0) :
    dirichletHsNegOneRieszEquivH1Compl g
        (dirichletHsInclusion (show (-1 : ℝ) ≤ 0 by norm_num) u) =
      resolventDirichlet g (dirichletHsZeroEquivL2 g u) := by
  apply (dirichletH1HilbertBasis g).repr.injective
  ext i
  rw [dirichletHsNegOneRieszEquivH1Compl_repr]
  simp only [DirichletHs.rescaleEquivL2_apply, DirichletHs.dirichletHsInclusion_coeff]
  rw [dirichletSobolevWeight_neg_one_eq_resolvent_eigenvalue,
    HilbertBasis.repr_apply_apply, real_inner_comm,
    resolventDirichlet_inner_eq_lpFunctional,
    dirichletH1HilbertBasis_apply, map_smul,
    H1ComplDirichletToLp_dirichletLaplacianEigenvector, real_inner_smul_left]
  congr 1
  rw [← HilbertBasis.repr_apply_apply]
  change u.coeff i = dirichletL2Coeff (dirichletHsZeroEquivL2 g u) i
  rw [DirichletHs.dirichletHsZeroEquivL2_dirichletL2Coeff]

theorem dirichletHsNegOneEquivH1Dual_inclusion_zero_apply
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g 0) (v : H1ComplDirichlet g) :
    dirichletHsNegOneEquivH1Dual g
        (dirichletHsInclusion (show (-1 : ℝ) ≤ 0 by norm_num) u) v =
      inner ℝ (dirichletHsZeroEquivL2 g u) (H1ComplDirichletToLp g v) := by
  rw [dirichletHsNegOneEquivH1Dual_apply, dirichletHsNegOneRieszEquivH1Compl_inclusion_zero,
    resolventDirichlet_inner_eq_lpFunctional, real_inner_comm]

theorem dirichletEnergyForm_apply_smooth_right
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : H1ComplDirichlet g) (φ : SmoothScalarDirichlet g) :
    dirichletEnergyForm g u (smoothToH1ComplDirichlet g φ) =
      -∫ x, H1ComplDirichletToLp g u x *
        DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := EnergyDuality.halfSpaceModel n) g φ.smooth φ.interior_support x
        ∂riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g := by
  have hres := resolventDirichlet_inner_eq_lpFunctional g φ.oneSubLapClassicalLp u
  rw [← smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap φ, real_inner_comm] at hres
  rw [dirichletEnergyForm_apply, hres, H1ComplDirichletToLp_smoothToH1ComplDirichlet,
    ← inner_sub_right, L2.inner_def]
  calc
    _ = ∫ x, -(H1ComplDirichletToLp g u x *
        DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := EnergyDuality.halfSpaceModel n) g φ.smooth φ.interior_support x)
        ∂riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub φ.oneSubLapClassicalLp (smoothToLpDirichlet g φ),
        φ.oneSubLap_memLp.coeFn_toLp, φ.memLp_two.coeFn_toLp] with x hs hΔ hφ
      change φ.oneSubLapClassicalLp x = _ at hΔ
      change smoothToLpDirichlet g φ x = φ.toFun x at hφ
      rw [Real.inner_apply, hs, Pi.sub_apply, hΔ, hφ]
      ring
    _ = _ := integral_neg _

theorem dirichletHsNegOneEquivH1Dual_laplacian_apply_smooth
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g (-1 + 2)) (φ : SmoothScalarDirichlet g) :
    dirichletHsNegOneEquivH1Dual g (dirichletHsLaplacian g (-1) u)
        (smoothToH1ComplDirichlet g φ) =
      ∫ x, dirichletHsZeroEquivL2 g
          (dirichletHsInclusion (show (0 : ℝ) ≤ -1 + 2 by norm_num) u) x *
        DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := EnergyDuality.halfSpaceModel n) g φ.smooth φ.interior_support x
        ∂riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g := by
  rw [← dirichletBilinearFormToHs_neg_energyForm_eq_laplacian,
    ContinuousLinearMap.comp_apply, dirichletHsNegOneEquivH1Dual_bilinearFormToHs]
  change -(dirichletEnergyForm g
    (dirichletHsOneEquivH1Compl g (dirichletHsInclusion _ u))
    (smoothToH1ComplDirichlet g φ)) = _
  rw [dirichletEnergyForm_apply_smooth_right, neg_neg,
    H1ComplDirichletToLp_dirichletHsOneEquivH1Compl, ← DirichletHs.dirichletHsInclusion_trans_apply]

theorem dirichletHsNegOneEquivH1Dual_inclusion_zero_apply_smooth
    (g : SmoothRiemannianMetric (EnergyDuality.halfSpaceModel n) M)
    (u : DirichletHs g 0) (φ : SmoothScalarDirichlet g) :
    dirichletHsNegOneEquivH1Dual g
        (dirichletHsInclusion (show (-1 : ℝ) ≤ 0 by norm_num) u)
        (smoothToH1ComplDirichlet g φ) =
      ∫ x, dirichletHsZeroEquivL2 g u x * φ.toFun x
        ∂riemannianVolumeMeasure (I := EnergyDuality.halfSpaceModel n) (M := M) g := by
  rw [dirichletHsNegOneEquivH1Dual_inclusion_zero_apply,
    H1ComplDirichletToLp_smoothToH1ComplDirichlet, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.memLp_two.coeFn_toLp] with x hx
  change smoothToLpDirichlet g φ x = φ.toFun x at hx
  rw [Real.inner_apply, hx, mul_comm]

end Hs
end Sobolev
end Analysis
end DifferentialGeometry

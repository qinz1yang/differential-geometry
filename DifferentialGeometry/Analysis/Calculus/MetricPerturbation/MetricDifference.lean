module

public import DifferentialGeometry.Analysis.InnerProductSpace.SymmetricBilinearBound
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
public import DifferentialGeometry.Geometry.Operator.Tensor.TensorRSNorm
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.HolderNorm
public import DifferentialGeometry.Analysis.Sobolev.Tensor.MetricDifference
public import DifferentialGeometry.Analysis.Calculus.HolderInterpolation

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (covariantTensorInnerPointwise lowerAllUpperIndices lowerAllUpperIndices_apply tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

namespace DifferentialGeometry
namespace Analysis.Calculus.MetricPerturbation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

local instance tensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_ccBilin (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w =
      g₀.inner x v w - gBase.inner x v w := by
  have h : metricDifferenceCcTensor (I := I) (M := M) gBase g₀ =
      metricCcTensor (I := I) (M := M) gBase g₀ -
        metricCcTensor (I := I) (M := M) gBase gBase := rfl
  rw [h, Intrinsic.MetricRealization.Perturbation.ccTensorBilin_sub, metricCcTensor_apply, metricCcTensor_apply]

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_ccBilinSymm (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w =
      g₀.inner x v w - gBase.inner x v w := by
  rw [ccTensorBilinSymm_apply, DifferentialGeometry.Analysis.Calculus.MetricPerturbation.metricDifference_ccBilin gBase g₀ x v w,
    DifferentialGeometry.Analysis.Calculus.MetricPerturbation.metricDifference_ccBilin gBase g₀ x w v, gBase.symm x w v, g₀.symm x w v]
  ring

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_tie (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    g₀.inner x v w =
      gBase.inner x v w +
        ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w := by
  rw [metricDifference_ccBilinSymm]; ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
theorem metric_abs_apply_le_of_quadratic_bound {x : M} (gBase : SmoothRiemannianMetric I M)
    (D : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hDsymm : ∀ v w : TangentSpace I x, D v w = D w v)
    {c : ℝ} (hc : 0 ≤ c)
    (hdiag : ∀ u : TangentSpace I x, |D u u| ≤ c * gBase.inner x u u) :
    ∀ v w : TangentSpace I x,
      |D v w| ≤ c * Real.sqrt (gBase.inner x v v) * Real.sqrt (gBase.inner x w w) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨gBase.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun y : M => TangentSpace I y) x
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x
  have hinner : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = gBase.inner x u v :=
    fun _ _ => rfl
  have hnorm : ∀ u : TangentSpace I x, ‖u‖ ^ 2 = gBase.inner x u u := by
    intro u
    rw [← real_inner_self_eq_norm_sq]
    exact hinner u u
  have hdiag' : ∀ u : TangentSpace I x, |D u u| ≤ c * ‖u‖ ^ 2 := by
    intro u
    rw [hnorm u]
    exact hdiag u
  intro v w
  have hbound := DifferentialGeometry.Analysis.InnerProductSpace.abs_bilin_apply_le_of_abs_apply_self_le
    (D := D) hDsymm hc hdiag' v w
  have hv : Real.sqrt (gBase.inner x v v) = ‖v‖ := by
    rw [← hnorm v, Real.sqrt_sq (norm_nonneg v)]
  have hw : Real.sqrt (gBase.inner x w w) = ‖w‖ := by
    rw [← hnorm w, Real.sqrt_sq (norm_nonneg w)]
  simpa [hv, hw] using hbound

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
theorem metricDifference_diag_le (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) (u : TangentSpace I x) :
    |g₀.inner x u u - gBase.inner x u u| ≤ (Λ - 1) * gBase.inner x u u := by
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  have hb0 : 0 ≤ gBase.inner x u u := metric_inner_self_nonneg (I := I) (M := M) gBase x u
  obtain ⟨hlo, hhi⟩ := hcomp x u
  have hLam : (0 : ℝ) ≤ Λ⁻¹ + Λ - 2 := by
    have hrw : Λ⁻¹ + Λ - 2 = (Λ - 1) ^ 2 / Λ := by field_simp; ring
    rw [hrw]; positivity
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  have hprod : 0 ≤ (Λ⁻¹ + Λ - 2) * gBase.inner x u u := mul_nonneg hLam hb0
  nlinarith [hlo, hprod]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  in
theorem metricDifference_gFibreOpBound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v) :
    DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) gBase
      (ccTensorBilinSymm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)) (Λ - 1) := by
  intro x v w
  have hsymm : ∀ p q : TangentSpace I x,
      ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x p q =
        ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x q p :=
    fun p q => ccTensorBilinSymm_symm (I := I) gBase _ x p q
  have hdiag : ∀ u : TangentSpace I x,
      |ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x u u| ≤
        (Λ - 1) * gBase.inner x u u := by
    intro u
    rw [metricDifference_ccBilinSymm]
    exact metricDifference_diag_le (I := I) (M := M) gBase g₀ hΛ hcomp x u
  exact metric_abs_apply_le_of_quadratic_bound (I := I) (M := M) gBase
    (ccTensorBilinSymm (I := I) gBase
      (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x)
    hsymm (by linarith : (0 : ℝ) ≤ Λ - 1) hdiag v w

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem metricDifference_iterCovGrad_sub (gBase g₀ : SmoothRiemannianMetric I M) (j : ℕ) :
    CovariantGradient.iteratedCovGrad gBase 0 2 j
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) =
      CovariantGradient.iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase g₀) -
        CovariantGradient.iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase gBase) := by
  have h : metricDifferenceCcTensor (I := I) (M := M) gBase g₀ =
      metricCcTensor (I := I) (M := M) gBase g₀ -
        metricCcTensor (I := I) (M := M) gBase gBase := rfl
  rw [h, iteratedCovGrad_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] in
private lemma lowerAllUpper_zero_eq_unit'
    (gBase : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (W : SmoothCcTensor gBase 0 s) (w : Fin (0 + s) → E) :
    lowerAllUpperIndices (I := I) (M := M) gBase 0 s x
        (TensorRSSpace.toModel
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)) w =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun j : Fin s => w (Fin.natAdd 0 j)) := by
  rw [lowerAllUpperIndices_apply, separableFormAt_zero]
  rw [show (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x (W.toSection x)
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] in
private lemma component0S_unit_eq_ccBilin
    (gBase : SmoothRiemannianMetric I M) (S : SmoothCcTensor gBase 0 2) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) :
    Coordinates.component0S (I := I) basis
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) slots =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) gBase S x
        (basis (slots 0)) (basis (slots 1)) := by
  have hbil : ∀ u v : TangentSpace I x,
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) gBase S x u v =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) ![u, v] := by
    intro u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply]
    rfl
  rw [Coordinates.component0S_apply, hbil (basis (slots 0)) (basis (slots 1))]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
theorem metricDifference_order0_bound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 2 I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 2
    ‖((metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x :
        TensorRSSpace 0 2 I x)‖ ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 2 I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 2
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gBase x
  have hΛ1 : (0 : ℝ) ≤ Λ - 1 := by linarith
  rw [Integration.L2.Tensor.norm_toSection_eq_sqrt_riemannianFiberNormSq (I := I) (M := M) gBase 0 2 x
    (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.riemannianFiberNormSq_eq_normSq0S_unit (I := I) gBase 2 x
    (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)]
  have hcompbound : ∀ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
      |Coordinates.component0S (I := I) basis
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              (metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) slots| ≤ Λ - 1 := by
    intro slots
    rw [component0S_unit_eq_ccBilin (I := I) gBase
      (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x basis slots]
    have heq : Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x
          (basis (slots 0)) (basis (slots 1)) =
        ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x
          (basis (slots 0)) (basis (slots 1)) := by
      rw [DifferentialGeometry.Analysis.Calculus.MetricPerturbation.metricDifference_ccBilin, metricDifference_ccBilinSymm]
    rw [heq]
    have hbound := metricDifference_gFibreOpBound (I := I) (M := M) gBase g₀ hΛ hcomp
      x (basis (slots 0)) (basis (slots 1))
    have h00 : gBase.inner x (basis (slots 0)) (basis (slots 0)) = 1 := by
      rw [hON (slots 0) (slots 0)]; simp
    have h11 : gBase.inner x (basis (slots 1)) (basis (slots 1)) = 1 := by
      rw [hON (slots 1) (slots 1)]; simp
    rw [h00, h11, Real.sqrt_one, mul_one, mul_one] at hbound
    exact hbound
  have hnormsq := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_le_card_of_component_bound (I := I) gBase x 2 basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gBase basis hON)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (Λ - 1) hΛ1 hcompbound
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 := by
    have hc : Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) =
        Module.finrank ℝ E ^ 2 := by
      change Fintype.card (Fin 2 → Fin (Module.finrank ℝ E)) = Module.finrank ℝ E ^ 2
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hc]; push_cast; ring
  rw [hcard] at hnormsq
  calc Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gBase x 2
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              (metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)))
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * (Λ - 1) ^ 2) := Real.sqrt_le_sqrt hnormsq
    _ = (Module.finrank ℝ E : ℝ) * (Λ - 1) := by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hΛ1)]

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem metricDifference_orderPos_bound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (a : ℕ) (hjet : MetricCovDerivOrderBoundOn Set.univ (a + 1) g₀ gBase Λ) (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + (a + 1)) I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + (a + 1))
    ‖((CovariantGradient.iteratedCovGrad gBase 0 2 (a + 1)
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x :
        TensorRSSpace 0 (2 + (a + 1)) I x)‖ ≤ Λ := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + (a + 1)) I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + (a + 1))
  have hBzero : ‖((CovariantGradient.iteratedCovGrad gBase 0 2 (a + 1)
        (metricCcTensor (I := I) (M := M) gBase gBase)).toSection x :
        TensorRSSpace 0 (2 + (a + 1)) I x)‖ = 0 := by
    rw [DifferentialGeometry.Geometry.Operator.Tensor.normBridge (I := I) (M := M) gBase gBase (a + 1) x]
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_self_succ gBase a x
  have hBsec : (CovariantGradient.iteratedCovGrad gBase 0 2 (a + 1)
      (metricCcTensor (I := I) (M := M) gBase gBase)).toSection x = 0 :=
    norm_eq_zero.mp hBzero
  have hsplit : (CovariantGradient.iteratedCovGrad gBase 0 2 (a + 1)
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x =
      (CovariantGradient.iteratedCovGrad gBase 0 2 (a + 1)
        (metricCcTensor (I := I) (M := M) gBase g₀)).toSection x := by
    rw [metricDifference_iterCovGrad_sub]
    simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply, hBsec,
      sub_zero]
  rw [hsplit, DifferentialGeometry.Geometry.Operator.Tensor.normBridge g₀ gBase (a + 1) x]
  exact hjet x (Set.mem_univ x)

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem metricDifference_jetEnvelope_le (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn Set.univ 2 g₀ gBase Λ)
    (x : M) :
    (∑ j ∈ Finset.range 3,
        (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
          DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + j)
        ‖((CovariantGradient.iteratedCovGrad gBase 0 2 j
            (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x :
            TensorRSSpace 0 (2 + j) I x)‖)) ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) + 2 * Λ := by
  refine le_trans (Finset.sum_le_sum
    (g := fun j => if j = 0 then (Module.finrank ℝ E : ℝ) * (Λ - 1) else Λ) ?_)
    (le_of_eq ?_)
  · intro j hj
    fin_cases hj
    · simp only []
      with_unfolding_all exact
        (metricDifference_order0_bound (I := I) (M := M) gBase g₀ hΛ hcomp x)
    · simp only [ite_eq_right (by norm_num : ¬(1 : ℕ) = 0)]
      with_unfolding_all exact
        (metricDifference_orderPos_bound (I := I) (M := M) gBase g₀ 0 hjet1 x)
    · simp only [ite_eq_right (by norm_num : ¬(2 : ℕ) = 0)]
      with_unfolding_all exact
        (metricDifference_orderPos_bound (I := I) (M := M) gBase g₀ 1 hjet2 x)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, ite_eq_left (rfl : (0 : ℕ) = 0),
      ite_eq_right (by norm_num : ¬(1 : ℕ) = 0), ite_eq_right (by norm_num : ¬(2 : ℕ) = 0)]
    ring


end Analysis.Calculus.MetricPerturbation
end DifferentialGeometry
end

section MetricDifference

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff NNReal ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Calculus

open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

local instance iterFDerivTargetNormedAddCommGroup (m : ℕ) :
    NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclN) ℝ) :=
  ContinuousMultilinearMap.normedAddCommGroup

private local instance iterFDerivTargetNormedSpace (m : ℕ) :
    NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclN) ℝ) :=
  ContinuousMultilinearMap.normedSpace

omit [BoundarylessManifold I M] in
theorem metricDifference_c2_holder_half_uniform_bound
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ Cα : ℝ≥0,
      ∀ (α : M) (k : ι) (Jdx : Fin 2 → Fin (Module.finrank ℝ E)),
          (∀ j : ℕ, j ≤ 2 → ∀ y : EuclN,
            ‖iteratedFDeriv ℝ j
              (tensorChartComp (I := I) (M := M) gBase 0 2
                (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
                α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx) y‖ ≤ C₀) ∧
          HolderWith Cα (1 / 2 : ℝ≥0)
            (iteratedFDeriv ℝ 2
              (tensorChartComp (I := I) (M := M) gBase 0 2
                (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
                α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx)) := by
  classical
  obtain ⟨Cjet, hCjet, hjet⟩ :=
    DifferentialGeometry.Analysis.Sobolev.metricDifference_chart_derivative_uniform_bound
      (I := I) (M := M) gBase gSeq B hbdd
  let Cα : ℝ≥0 := max (2 * ⟨Cjet, hCjet⟩) ⟨Cjet, hCjet⟩
  refine ⟨Cjet, hCjet, Cα, ?_⟩
  intro α k Jdx
  let u : EuclN → ℝ :=
    tensorChartComp (I := I) (M := M) gBase 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
      α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    dsimp only [u]
    exact tensorChartComp_contDiff (I := I) (M := M) gBase 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
      α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx
  have hu3 : ContDiff ℝ (2 + 1) u := hu.of_le (by simp)
  have hholder :=
    DifferentialGeometry.Analysis.Calculus.holderWith_iteratedFDeriv_of_norm_le
      (m := 2) hu3 (C := ⟨Cjet, hCjet⟩) (M := ⟨Cjet, hCjet⟩)
      (α := (1 / 2 : ℝ≥0))
      (fun y => by
        change ‖iteratedFDeriv ℝ 3 u y‖ ≤ Cjet
        simpa only [u] using hjet α k Jdx 3 (by omega) y)
      (fun y => by
        change ‖iteratedFDeriv ℝ 2 u y‖ ≤ Cjet
        simpa only [u] using hjet α k Jdx 2 (by omega) y)
      (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro j hj y
    simpa only [u] using hjet α k Jdx j (hj.trans (by omega)) y
  · simpa only [Cα, u] using hholder

end DifferentialGeometry.Analysis.Calculus

end

end MetricDifference

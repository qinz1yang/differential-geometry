import DifferentialGeometry.Analysis.InnerProductSpace.SymmetricBilinearBound
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.RiemannOperatorDifferenceBounds
import DifferentialGeometry.Geometry.Metric.Construction.ConvexCombination
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Bridge
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric
  (covariantTensorInnerPointwise
   lowerAllUpperIndices
   lowerAllUpperIndices_apply
   riemannianFiberNormSq
   riemannianFiberNormSq_eq_tensorInnerPointwise
   tensorInnerPointwise
   tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace Geometry
namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance tensorRSNormedAddCommGroupOfRiemannianBundle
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
    smoothCcTensorBilinForm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w =
      g₀.inner x v w - gBase.inner x v w := by
  have h : metricDifferenceCcTensor (I := I) (M := M) gBase g₀ =
      metricCcTensor (I := I) (M := M) gBase g₀ -
        metricCcTensor (I := I) (M := M) gBase gBase := rfl
  rw [h, ccTensorBilin_sub, metricCcTensor_apply, metricCcTensor_apply]

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  in
theorem metricDifference_ccBilinSymm (gBase g₀ : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) gBase
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x v w =
      g₀.inner x v w - gBase.inner x v w := by
  rw [ccTensorBilinSymm_apply, metricDifference_ccBilin gBase g₀ x v w,
    metricDifference_ccBilin gBase g₀ x w v, gBase.symm x w v, g₀.symm x w v]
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
    metricCauchySchwarzBound (I := I) gBase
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
theorem metricDifference_iterCovGrad_sub (gBase g₀ : SmoothRiemannianMetric I M) (j : ℕ) :
    iteratedCovGrad gBase 0 2 j
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) =
      iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase g₀) -
        iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase gBase) := by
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
          (unitZeroSec (I := I) (M := M) x))
        (fun j : Fin s => w (Fin.natAdd 0 j)) := by
  rw [lowerAllUpperIndices_apply, separableFormAt_zero]
  rw [show (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) =
      Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) from rfl]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x (W.toSection x)
    (unitZeroSec (I := I) (M := M) x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] in
private lemma riemannianFiberNormSq_eq_normSq0S_unit'
    (gBase : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (W : SmoothCcTensor gBase 0 s) :
    riemannianFiberNormSq (I := I) (M := M) gBase 0 s x (W.toSection x) =
      Tensor0SBundle.normSq0S (I := I) gBase x s
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
          (unitZeroSec (I := I) (M := M) x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) gBase x
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) gBase 0 s x
    (W.toSection x)]
  rw [show tensorInnerPointwise (I := I) (M := M) gBase 0 s x
        (TensorRSSpace.toModel (W.toSection x)) (TensorRSSpace.toModel (W.toSection x)) =
      covariantTensorInnerPointwise (I := I) (M := M) (0 + s) gBase x
        (lowerAllUpperIndices (I := I) (M := M) gBase 0 s x
          (TensorRSSpace.toModel (W.toSection x)))
        (lowerAllUpperIndices (I := I) (M := M) gBase 0 s x
          (TensorRSSpace.toModel (W.toSection x))) from rfl]
  rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) gBase x (0 + s)
    basis hON _ _]
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) gBase x s basis
    (DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) gBase basis hON) _]
  symm
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (Nat.zero_add s).symm) (Equiv.refl _)) _ _ ?_
  intro slots
  rw [Tensor0SBundle.component0S_apply]
  with_unfolding_all
    rw [lowerAllUpper_zero_eq_unit' (I := I) gBase s x W]
  rw [sq]
  congr 1 <;>
    (congr 1; funext a;
     simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq];
     rw [tangentSpaceModelContinuousLinearEquiv_apply];
     congr 1;
     apply Fin.ext;
     simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] in
private lemma component0S_unit_eq_ccBilin
    (gBase : SmoothRiemannianMetric I M) (S : SmoothCcTensor gBase 0 2) (x : M)
    (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    (slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) :
    Tensor0SBundle.component0S (I := I) basis
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
          (unitZeroSec (I := I) (M := M) x)) slots =
      smoothCcTensorBilinForm (I := I) gBase S x
        (basis (slots 0)) (basis (slots 1)) := by
  have hbil : ∀ u v : TangentSpace I x,
      smoothCcTensorBilinForm (I := I) gBase S x u v =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
          (unitZeroSec (I := I) (M := M) x) ![u, v] := by
    intro u v
    rw [ccTensorBilin_apply]
    rfl
  rw [Tensor0SBundle.component0S_apply, hbil (basis (slots 0)) (basis (slots 1))]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem metricDifference_order0_bound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 2 I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 2
    ‖((metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x :
        TensorRSSpace 0 2 I x)‖ ≤ (Module.finrank ℝ E : ℝ) * (Λ - 1) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 2 I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 2
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) gBase x
  have hΛ1 : (0 : ℝ) ≤ Λ - 1 := by linarith
  rw [norm_toSection_eq_sqrt_riemannianFiberNormSq (I := I) (M := M) gBase 0 2 x
    (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)]
  rw [riemannianFiberNormSq_eq_normSq0S_unit' (I := I) gBase 2 x
    (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)]
  have hcompbound : ∀ slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
      |Tensor0SBundle.component0S (I := I) basis
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              (metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x)
            (unitZeroSec (I := I) (M := M) x)) slots| ≤ Λ - 1 := by
    intro slots
    rw [component0S_unit_eq_ccBilin (I := I) gBase
      (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x basis slots]
    have heq : smoothCcTensorBilinForm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x
          (basis (slots 0)) (basis (slots 1)) =
        ccTensorBilinSymm (I := I) gBase
          (metricDifferenceCcTensor (I := I) (M := M) gBase g₀) x
          (basis (slots 0)) (basis (slots 1)) := by
      rw [metricDifference_ccBilin, metricDifference_ccBilinSymm]
    rw [heq]
    have hbound := metricDifference_gFibreOpBound (I := I) (M := M) gBase g₀ hΛ hcomp
      x (basis (slots 0)) (basis (slots 1))
    have h00 : gBase.inner x (basis (slots 0)) (basis (slots 0)) = 1 := by
      rw [hON (slots 0) (slots 0)]; simp
    have h11 : gBase.inner x (basis (slots 1)) (basis (slots 1)) = 1 := by
      rw [hON (slots 1) (slots 1)]; simp
    rw [h00, h11, Real.sqrt_one, mul_one, mul_one] at hbound
    exact hbound
  have hnormsq := Tensor0SBundle.normSq0S_le_card_of_component_bound (I := I) gBase x 2 basis
    (DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) gBase basis hON)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x)
      (unitZeroSec (I := I) (M := M) x)) (Λ - 1) hΛ1 hcompbound
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 := by
    have hc : Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) =
        Module.finrank ℝ E ^ 2 := by
      change Fintype.card (Fin 2 → Fin (Module.finrank ℝ E)) = Module.finrank ℝ E ^ 2
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hc]; push_cast; ring
  rw [hcard] at hnormsq
  calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) gBase x 2
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              (metricDifferenceCcTensor (I := I) (M := M) gBase g₀).toSection x)
            (unitZeroSec (I := I) (M := M) x)))
      ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * (Λ - 1) ^ 2) := Real.sqrt_le_sqrt hnormsq
    _ = (Module.finrank ℝ E : ℝ) * (Λ - 1) := by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hΛ1)]

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem metricDifference_orderPos_bound (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (a : ℕ) (hjet : MetricCovDerivOrderBoundOn Set.univ (a + 1) g₀ gBase Λ) (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + (a + 1)) I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + (a + 1))
    ‖((iteratedCovGrad gBase 0 2 (a + 1)
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x :
        TensorRSSpace 0 (2 + (a + 1)) I x)‖ ≤ Λ := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + (a + 1)) I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + (a + 1))
  have hBzero : ‖((iteratedCovGrad gBase 0 2 (a + 1)
        (metricCcTensor (I := I) (M := M) gBase gBase)).toSection x :
        TensorRSSpace 0 (2 + (a + 1)) I x)‖ = 0 := by
    rw [normBridge (I := I) (M := M) gBase gBase (a + 1) x]
    exact covNorm_self_succ gBase a x
  have hBsec : (iteratedCovGrad gBase 0 2 (a + 1)
      (metricCcTensor (I := I) (M := M) gBase gBase)).toSection x = 0 :=
    norm_eq_zero.mp hBzero
  have hsplit : (iteratedCovGrad gBase 0 2 (a + 1)
        (metricDifferenceCcTensor (I := I) (M := M) gBase g₀)).toSection x =
      (iteratedCovGrad gBase 0 2 (a + 1)
        (metricCcTensor (I := I) (M := M) gBase g₀)).toSection x := by
    rw [metricDifference_iterCovGrad_sub]
    simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply, hBsec,
      sub_zero]
  rw [hsplit, normBridge g₀ gBase (a + 1) x]
  exact hjet x (Set.mem_univ x)

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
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
          Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + j)
        ‖((iteratedCovGrad gBase 0 2 j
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


end Metric
end Geometry
end DifferentialGeometry

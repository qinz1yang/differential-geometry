module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PositiveDefinitePerturbation
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SpectralSeriesSecondOrderSobolev
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
public import DifferentialGeometry.Geometry.TensorField.Mixed.Field
public import DifferentialGeometry.Analysis.Multilinear.Curry.FiniteNorm
public import DifferentialGeometry.Analysis.Multilinear.BilinearForm
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Geometry.TensorField.Mixed.CovariantTwoTensor
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.CcTensorBilinForm

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] theorem ccTensorBilin_zero (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g (0 : SmoothCcTensor g 0 2) x v w = 0 := by
  rw [ccTensorBilin_apply, ccTensorModel]
  rw [show (Mixed.ccTensorMultilinear (I := I) g (0 : SmoothCcTensor g 0 2) x :
      Tensor0SSpace 2 I x) =
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (0 : SmoothCcTensor g 0 2).toSection x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl]
  rw [show (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (0 : SmoothCcTensor g 0 2).toSection x) = 0 from rfl]
  with_unfolding_all
    rfl

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilin_abs_le_fibreNorm_mul_sqrt
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M)
    (v w : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
    |smoothCcTensorBilinForm (I := I) g₀ T x v w| ≤
      ‖(T.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)‖ *
        Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 2
  obtain ⟨n, e, hn, horth, hpars, hexpand, hriemannianFiberNormSq⟩ :=
    CurvatureOperator.Bounds.CovariantTwoTensor.tangent_frame_expansion (I := I) (M := M) g₀ x
  set B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    smoothCcTensorBilinForm (I := I) g₀ T x with hB_def
  let C := g₀.toRiemannianMetric.toCore x
  exact
    letI : NormedAddCommGroup (TangentSpace I x) :=
      C.toNormedAddCommGroupOfTopology
        (g₀.toRiemannianMetric.continuousAt x)
        (g₀.toRiemannianMetric.isVonNBounded x)
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      InnerProductSpace.ofCoreOfTopology C
        (g₀.toRiemannianMetric.continuousAt x)
        (g₀.toRiemannianMetric.isVonNBounded x)
    show |B v w| ≤ ‖(T.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)‖ *
      Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) by
      have hnorm : ∀ u : TangentSpace I x,
          ‖u‖ = Real.sqrt (g₀.inner x u u) := by
        intro u
        rw [norm_eq_sqrt_real_inner]
        rfl
      have horth' : Orthonormal ℝ e := by
        rw [orthonormal_iff_ite]
        intro i j
        rw [show inner ℝ (e i) (e j) = g₀.inner x (e i) (e j) by rfl]
        exact horth i j
      let hbasis : Module.Basis (Fin n) ℝ (TangentSpace I x) :=
        basisOfLinearIndependentOfCardEqFinrank' e horth'.linearIndependent (by simpa using hn)
      let eb : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
        hbasis.toOrthonormalBasis (by simpa [hbasis] using horth')
      have hgen :=
        DifferentialGeometry.Analysis.Multilinear.abs_bilinForm_le_sum_sq_mul_norm eb B v w
      have hgen' : |B v w| ≤
          Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (B (e i) (e j)) ^ 2) * ‖v‖ * ‖w‖ := by
        simpa [eb, hbasis] using hgen
      set comp : Fin n × Fin n → ℝ := fun p => B (e p.1) (e p.2) with hcomp_def
      have hcomp_fiber : ∀ (K : Fin 0 → Fin n) (i j : Fin n),
          comp (i, j) = fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
            (T.toSection x) n e K (![i, j] : Fin 2 → Fin n) := by
        intro K i j
        have hconst : ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
              (fun k : Fin 0 => g₀.inner x (e (K k))) :
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x) =
            ContinuousMultilinearMap.constOfIsEmpty ℝ
              (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ) := by
          apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext
          intro u
          change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
              (fun k : Fin 0 => g₀.inner x (e (K k)))) u =
            (ContinuousMultilinearMap.constOfIsEmpty ℝ
              (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) u
          rw [show ((ContinuousMultilinearMap.constOfIsEmpty ℝ
                (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) u : ℝ) = 1 from rfl]
          change (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ)
              (fun k => g₀.inner x (e (K k)) (u k)) = 1
          rw [ContinuousMultilinearMap.mkPiAlgebra_apply]
          exact Finset.prod_of_isEmpty _
        have hcompij : comp (i, j) = ccTensorModel (I := I) g₀ T x ![e i, e j] := by
          rw [hcomp_def, hB_def]
          exact ccTensorBilin_apply (I := I) g₀ T x (e i) (e j)
        rw [hcompij]
        unfold fiberNormSqComponent
        rw [hconst]
        have htuple : (fun k => e ((![i, j] : Fin 2 → Fin n) k)) =
            (![e i, e j] : Fin 2 → TangentSpace I x) := by
          funext k; fin_cases k <;> rfl
        rw [htuple]
        change ccTensorModel (I := I) g₀ T x ![e i, e j] =
          ((T.toSection x
              (ContinuousMultilinearMap.constOfIsEmpty ℝ
                (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)))
            ![e i, e j] : ℝ)
        unfold ccTensorModel
        rw [Mixed.ccTensorMultilinear_apply]
        rfl
      have hcompsq : (∑ p : Fin n × Fin n, comp p ^ 2) =
          ‖(T.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)‖ ^ 2 := by
        rw [← riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 2 x
          (T.toSection x)]
        rw [hriemannianFiberNormSq (T.toSection x)]
        rw [Fintype.sum_unique (fun K : Fin 0 → Fin n =>
          ∑ J : Fin 2 → Fin n,
            fiberNormSqSummand (I := I) (M := M) g₀ x 0 2 (T.toSection x) n e K J)]
        refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
          (fun J : Fin 2 → Fin n =>
            fiberNormSqSummand (I := I) (M := M) g₀ x 0 2 (T.toSection x) n e
              (default : Fin 0 → Fin n) J)
          (fun p : Fin n × Fin n => comp p ^ 2) ?_).symm
        intro J
        have hJ : (![J 0, J 1] : Fin 2 → Fin n) = J := by
          funext k; fin_cases k <;> rfl
        simp only [finTwoArrowEquiv_apply, Equiv.toFun_as_coe, piFinTwoEquiv_apply]
        rw [fiberNormSqSummand_eq_component_sq,
          hcomp_fiber (default : Fin 0 → Fin n) (J 0) (J 1), hJ]
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, (B (e i) (e j)) ^ 2) =
          ‖(T.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)‖ ^ 2 := by
        rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n =>
          (B (e p.1) (e p.2)) ^ 2)]
        exact hcompsq
      have hsqrt_eq : Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (B (e i) (e j)) ^ 2) =
          ‖(T.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)‖ := by
        rw [hsum_eq, Real.sqrt_sq (norm_nonneg _)]
      rw [hsqrt_eq, hnorm v, hnorm w] at hgen'
      simpa only [mul_assoc] using hgen'

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ccTensorBilin_contMDiff (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        b (smoothCcTensorBilinForm (I := I) g T b)) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x : M => smoothCcTensorBilinForm (I := I) g T x)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x : M => smoothCcTensorBilinForm (I := I) g T x (Y x))
  intro W
  have h_scalar := TensorHilbertSobolev.ccTensorBilin_scalar_contMDiff (I := I) g T Y W
  intro x
  rw [contMDiffAt_section_iff]
  refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change smoothCcTensorBilinForm (I := I) g T y (Y y) (W y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x
      ⟨y, smoothCcTensorBilinForm (I := I) g T y (Y y) (W y)⟩).2
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem exists_smooth_metric_of_smooth_tensor_small
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ') :
    ∃ g' : SmoothRiemannianMetric I M,
      ∀ (x : M) (v w : TangentSpace I x),
        g'.inner x v w =
          g.inner x v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T x v w :=
  ⟨TensorHilbertSobolev.tensorSectionRealizeMetric (I := I) g T hδ'_lt hδ',
    fun x v w => TensorHilbertSobolev.tensorSectionRealizeMetric_inner (I := I) g T hδ'_lt hδ' x v w⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorMultilinear_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) :
    (Mixed.ccTensorMultilinear (I := I) g (c • T) x : Tensor0SSpace 2 I x)
      = c • (Mixed.ccTensorMultilinear (I := I) g T x : Tensor0SSpace 2 I x) := by
  unfold Mixed.ccTensorMultilinear
  rw [SmoothCcTensor.toSection_smul]
  change ((c • T.toSection) x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
    = c • ((T.toSection x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)))
  rw [ContMDiffSection.coe_smul, Pi.smul_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorModel_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) :
    ccTensorModel (I := I) g (c • T) x = c • ccTensorModel (I := I) g T x := by
  unfold ccTensorModel
  rw [ccTensorMultilinear_smul, Tensor0SSpace.toModel_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (c • T) x v w =
      c * TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T x v w := by
  simp only [TensorHilbertSobolev.ccTensorBilinSymm_apply, ccTensorBilin_apply, ccTensorModel_smul,
    smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_zero_apply (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2) x v w = 0 := by
  have h := ccTensorBilinSymm_smul
    (I := I) g (0 : ℝ) (0 : SmoothCcTensor g 0 2) x v w
  simpa only [zero_smul, zero_mul] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem gFibreOpBound_ccTensorBilinSymm_zero (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) 0 := by
  intro x v w
  rw [ccTensorBilinSymm_zero_apply]
  simp only [abs_zero, zero_mul, le_refl]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem gFibreOpBound_ccTensorBilinSymm_zero_of_nonneg
    (g : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : 0 ≤ δ) :
    DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ := by
  intro x u v
  refine
    (gFibreOpBound_ccTensorBilinSymm_zero
      (I := I) (M := M) g x u v).trans ?_
  simp only [zero_mul]
  exact mul_nonneg
    (mul_nonneg hδ (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem gFibreOpBound_ccTensorBilinSymm_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ) :
    DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (c • T)) (|c| * δ) := by
  intro x v w
  rw [ccTensorBilinSymm_smul, abs_mul]
  have hb := hδ x v w
  have hsqv : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hsqw : 0 ≤ Real.sqrt (g.inner x w w) := Real.sqrt_nonneg _
  calc |c| * |TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T x v w|
      ≤ |c| * (δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg c)
    _ = |c| * δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by ring

@[expose] def tensorHsBilinFormSymm (g : SmoothRiemannianMetric I M) {σ : ℝ}
    (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (hu_fs : (Function.support u.coeff).Finite) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  TensorHilbertSobolev.ccTensorBilinSymm (I := I) g
    (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
      (I := I) (M := M) u hu_fs) x

theorem exists_smooth_metric_of_tensorHs_small
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ)
    (hu_fs : (Function.support u.coeff).Finite)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg
      (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ') :
    ∃ g' : SmoothRiemannianMetric I M,
      ∀ (x : M) (v w : TangentSpace I x),
        g'.inner x v w =
          g_bg.inner x v w + tensorHsBilinFormSymm (I := I) g_bg u hu_fs x v w :=
  exists_smooth_metric_of_smooth_tensor_small (I := I) g_bg
    (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
      (I := I) (M := M) u hu_fs) hδ'_lt hδ'

open scoped Classical in
noncomputable def realizeMetricMap (g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 2)) :
    SmoothRiemannianMetric I M :=
  if h : ∃ (hu_fs : (Function.support u.coeff).Finite) (δ' : ℝ), δ' < 1 ∧
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg
        (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ' then
    TensorHilbertSobolev.tensorSectionRealizeMetric (I := I) g_bg
      (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
        (I := I) (M := M) u h.choose)
      h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
  else
    g_bg

theorem realizeMetricMap_eq_of_small (g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 ((a : ℝ) + 2))
    (hu_fs : (Function.support u.coeff).Finite)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg
      (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ')
    (x : M) (v w : TangentSpace I x) :
    (realizeMetricMap (I := I) g_bg a u).inner x v w =
      g_bg.inner x v w + tensorHsBilinFormSymm (I := I) g_bg u hu_fs x v w := by
  classical
  have hex : ∃ (hu_fs : (Function.support u.coeff).Finite) (δ' : ℝ), δ' < 1 ∧
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg
        (tensorHsBilinFormSymm (I := I) g_bg u hu_fs) δ' :=
    ⟨hu_fs, δ', hδ'_lt, hδ'⟩
  rw [realizeMetricMap, dite_eq_left hex]
  unfold TensorHilbertSobolev.tensorSectionRealizeMetric
  change g_bg.inner x v w +
      TensorHilbertSobolev.ccTensorBilinSymm (I := I) g_bg
        (Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
          (I := I) (M := M) u hu_fs) x v w = _
  rfl




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

open Bundle Set Filter DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem realizeMetric_zero (g₀ : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : δ < 1)
    (hb : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    TensorHilbertSobolev.tensorSectionRealizeMetric (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) hδ hb = g₀ := by
  refine SmoothRiemannianMetric.ext_inner (fun x v w => ?_)
  rw [TensorHilbertSobolev.tensorSectionRealizeMetric_inner, TensorHilbertSobolev.ccTensorBilinSymm_apply,
    ccTensorBilin_zero, ccTensorBilin_zero]
  ring

end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

end

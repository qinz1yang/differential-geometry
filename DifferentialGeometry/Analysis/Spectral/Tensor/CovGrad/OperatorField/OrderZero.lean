import Mathlib
import DifferentialGeometry.Analysis.Calculus.AnalyticTransfer
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.BanachManifold
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartIdentity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.Basic
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.FiberNorm.FiberNormRiemannianBridge
import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Components
import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.TensorRSContRiemannianBundle
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.ContractionLeibnizGrid
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2Bound
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Rellich.Resolvent
import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.Realization.TensorNabla
import DifferentialGeometry.Geometry.Connection.RicciIdentity.MixedComponents
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Formula
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.TensorRS
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
import DifferentialGeometry.Geometry.Coordinates.NablaComponents.TensorRS.RankOneTwo
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Metric.Comparison.BallMonotonicity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.SlotPermutation
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Analysis.Multilinear.Curry.Basic
import DifferentialGeometry.Analysis.Multilinear.Smoothness.LinearIsometry
import DifferentialGeometry.Geometry.TensorField.Product.Basis
import DifferentialGeometry.Geometry.TensorField.PositiveSemidefinite
import DifferentialGeometry.Geometry.Bundle.Section
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections
import DifferentialGeometry.Geometry.TensorField.RankZero
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.ContinuousLinearMap

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology Bundle ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Integral
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun b : M => TensorRSSpace r s I b) b

structure IsOrderZeroCurvFactor (g : SmoothRiemannianMetric I M)
    (op : ∀ (p r : ℕ), SmoothCcTensor g 0 r → SmoothCcTensor g 0 (r + p)) : Prop where

  linear : ∀ (r : ℕ) (c₁ c₂ : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
    (op 0 r (c₁ • W₁ + c₂ • W₂)).toSection x =
      c₁ • (op 0 r W₁).toSection x + c₂ • (op 0 r W₂).toSection x

  locality : ∀ (r : ℕ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
    W₁.toSection x = W₂.toSection x → (op 0 r W₁).toSection x = (op 0 r W₂).toSection x

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem op_zero_value_homogeneous
    (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p r : ℕ), SmoothCcTensor g 0 r → SmoothCcTensor g 0 (r + p))
    (hbase : IsOrderZeroCurvFactor (I := I) (M := M) g op)
    (c : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M)
    (hval : W₂.toSection x = c • W₁.toSection x) :
    (op 0 r W₂).toSection x = c • (op 0 r W₁).toSection x := by
  have hcW : (c • W₁).toSection x = c • W₁.toSection x := by
    rw [SmoothCcTensor.toSection_smul]; rfl
  rw [hbase.locality r W₂ (c • W₁) x (by rw [hval, hcW])]
  have hlin := hbase.linear r c 0 W₁ W₁ x
  rw [show (c • W₁) = c • W₁ + (0 : ℝ) • W₁ from by rw [zero_smul, add_zero]]
  rw [hlin]
  simp only [zero_smul, add_zero]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_eq_bundle_norm_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (z : TensorRSSpace r s I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    riemannianFiberNormSq (I := I) (M := M) g r s x z = ‖z‖ ^ 2 := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have h_inner :
      (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s x z z : ℝ) =
        riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
    exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x z).symm
  have hself : (inner ℝ z z : ℝ) =
      riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [← h_inner]; rfl
  rw [← hself, real_inner_self_eq_norm_sq]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_clm_apply_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (φ : TensorRSSpace 0 r I x →L[ℝ] TensorRSSpace 0 s I x) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ v : TensorRSSpace 0 r I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (φ v) ≤
        Cφ * riemannianFiberNormSq (I := I) (M := M) g 0 r x v := by
  let instSource : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 r I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 r
  let instTarget : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g 0 s
  obtain ⟨Cφ, hCφ, hbound⟩ := TensorMetric.exists_norm_sq_clm_apply_le φ
  refine ⟨Cφ, hCφ, fun v => ?_⟩
  rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g 0 s x (φ v),
    riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g 0 r x v]
  exact hbound v

abbrev IsPointwiseLinearLocalOperator
    (g : SmoothRiemannianMetric I M)
    (op : ∀ (p r : ℕ), SmoothCcTensor g 0 r → SmoothCcTensor g 0 (r + p)) : Prop :=
  IsOrderZeroCurvFactor g op

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem order_zero_apply_smul_of_pointwise_smul
    (g : SmoothRiemannianMetric I M) (r : ℕ)
    (op : ∀ (p r : ℕ), SmoothCcTensor g 0 r → SmoothCcTensor g 0 (r + p))
    (hbase : IsPointwiseLinearLocalOperator (I := I) (M := M) g op)
    (c : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M)
    (hval : W₂.toSection x = c • W₁.toSection x) :
    (op 0 r W₂).toSection x = c • (op 0 r W₁).toSection x :=
  op_zero_value_homogeneous (I := I) (M := M) g r op hbase c W₁ W₂ x hval

end Connection
end Integral
end DifferentialGeometry


namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private noncomputable def tensorAtSection
    (g : SmoothRiemannianMetric I M) (r : ℕ) (x : M)
    (v : TensorRSSpace 0 r I x) : SmoothCcTensor g 0 r :=
  let σ := Classical.choose (ContMDiffSection.exists_eq_at (I := I) (M := M)
    (n := (⊤ : ℕ∞)) (F := TensorRSModel 0 r ℝ E)
    (V := fun y : M => TensorRSSpace 0 r I y) x v)
  { toSection := σ
    hasCompactSupport := HasCompactSupport.of_compactSpace _ }

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma tensorAtSection_toSection
    (g : SmoothRiemannianMetric I M) (r : ℕ) (x : M)
    (v : TensorRSSpace 0 r I x) :
    (tensorAtSection (I := I) (M := M) g r x v).toSection x = v :=
  Classical.choose_spec (ContMDiffSection.exists_eq_at (I := I) (M := M)
    (n := (⊤ : ℕ∞)) (F := TensorRSModel 0 r ℝ E)
    (V := fun y : M => TensorRSSpace 0 r I y) x v)


omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
private lemma rankZero_eq_smul_one
    (x : M) (c : Tensor0SSpace 0 I x) :
    c = tensor0SSpaceEvalScalar (I := I) (M := M) x c •
      Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x := by
  apply (tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 0 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.toModel c v =
    Tensor0SSpace.toModel
      (tensor0SSpaceEvalScalar (I := I) (M := M) x c •
        Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x) v
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul,
    Tensor0SSpace.evalScalar_apply]
  have hone : Tensor0SSpace.toModel
      (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x) v = (1 : ℝ) :=
    Tensor0SField.one0_apply (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) x v
  rw [hone, mul_one]
  exact congrArg (Tensor0SSpace.toModel c) (Subsingleton.elim v Fin.elim0)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
private lemma toRS0_rs0_pointwise
    (r : ℕ) (x : M) (T : TensorRSSpace 0 r I x) :
    Tensor0SSpace.toTensorRSSpace (I := I) (s := r)
      (T (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)) = T := by
  ext c
  rw [Tensor0SSpace.toRS0_apply, rankZero_eq_smul_one (I := I) (M := M) x c]
  have hone : tensor0SSpaceEvalScalar (I := I) (M := M) x
      (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply]
    exact Tensor0SField.one0_apply (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) x Fin.elim0
  rw [map_smul, map_smul, hone]
  simp only [smul_eq_mul, mul_one]

private noncomputable def pointwiseEndoRS
    (g : SmoothRiemannianMetric I M)
    (op : ∀ r : ℕ, SmoothCcTensor g 0 r → SmoothCcTensor g 0 r)
    (hlinear : ∀ (r : ℕ) (c₁ c₂ : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      (op r (c₁ • W₁ + c₂ • W₂)).toSection x =
        c₁ • (op r W₁).toSection x + c₂ • (op r W₂).toSection x)
    (hlocal : ∀ (r : ℕ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      W₁.toSection x = W₂.toSection x → (op r W₁).toSection x = (op r W₂).toSection x)
    (r : ℕ) (x : M) :
    TensorRSSpace 0 r I x →L[ℝ] TensorRSSpace 0 r I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (op r (tensorAtSection (I := I) (M := M) g r x v)).toSection x
      map_add' := by
        intro v w
        have h : (tensorAtSection (I := I) (M := M) g r x (v + w)).toSection x =
            (tensorAtSection (I := I) (M := M) g r x v +
              tensorAtSection (I := I) (M := M) g r x w).toSection x := by
          rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
            tensorAtSection_toSection, tensorAtSection_toSection, tensorAtSection_toSection]
        rw [hlocal r _ _ x h]
        have hlin := hlinear r 1 1
          (tensorAtSection (I := I) (M := M) g r x v)
          (tensorAtSection (I := I) (M := M) g r x w) x
        simpa using hlin
      map_smul' := by
        intro c v
        have h : (tensorAtSection (I := I) (M := M) g r x (c • v)).toSection x =
            (c • tensorAtSection (I := I) (M := M) g r x v).toSection x := by
          rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
            tensorAtSection_toSection, tensorAtSection_toSection]
        rw [hlocal r _ _ x h]
        have hlin := hlinear r c 0
          (tensorAtSection (I := I) (M := M) g r x v)
          (tensorAtSection (I := I) (M := M) g r x v) x
        simpa using hlin }

private noncomputable def toRS0CLM
    (r : ℕ) (x : M) :
    Tensor0SSpace r I x →L[ℝ] TensorRSSpace 0 r I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Tensor0SSpace.toTensorRSSpace (I := I) (s := r) v
      map_add' := by
        intro v w
        ext c
        simp only [Tensor0SSpace.toRS0_apply, add_apply, smul_add]
      map_smul' := by
        intro a v
        ext c
        simp only [Tensor0SSpace.toRS0_apply, smul_apply, smul_smul, mul_comm]
        rfl }

private noncomputable def pointwiseEndoCLM
    (g : SmoothRiemannianMetric I M)
    (op : ∀ r : ℕ, SmoothCcTensor g 0 r → SmoothCcTensor g 0 r)
    (hlinear : ∀ (r : ℕ) (c₁ c₂ : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      (op r (c₁ • W₁ + c₂ • W₂)).toSection x =
        c₁ • (op r W₁).toSection x + c₂ • (op r W₂).toSection x)
    (hlocal : ∀ (r : ℕ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      W₁.toSection x = W₂.toSection x → (op r W₁).toSection x = (op r W₂).toSection x)
    (r : ℕ) (x : M) :
    Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x :=
  (ContinuousLinearMap.apply ℝ (Tensor0SSpace r I x)
    (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)).comp
    ((pointwiseEndoRS (I := I) (M := M) g op hlinear hlocal r x).comp
      (toRS0CLM (I := I) (M := M) r x))

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem pointwiseEndoCLM_contMDiff
    (g : SmoothRiemannianMetric I M)
    (op : ∀ r : ℕ, SmoothCcTensor g 0 r → SmoothCcTensor g 0 r)
    (hlinear : ∀ (r : ℕ) (c₁ c₂ : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      (op r (c₁ • W₁ + c₂ • W₂)).toSection x =
        c₁ • (op r W₁).toSection x + c₂ • (op r W₂).toSection x)
    (hlocal : ∀ (r : ℕ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      W₁.toSection x = W₂.toSection x → (op r W₁).toSection x = (op r W₂).toSection x)
    (r : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel r ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel r ℝ E)
        (E := fun y : M => Tensor0SSpace r I y →L[ℝ] Tensor0SSpace r I y) x
        (pointwiseEndoCLM (I := I) (M := M) g op hlinear hlocal r x)) := by
  apply DifferentialGeometry.Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
    (I := I) (M := M)
    (F₁ := Tensor0SModel r ℝ E) (V₁ := fun y : M => Tensor0SSpace r I y)
    (F₂ := Tensor0SModel r ℝ E) (V₂ := fun y : M => Tensor0SSpace r I y)
  intro Y
  let W : SmoothCcTensor g 0 r :=
    { toSection := Tensor0SField.toTensorRSField (n := (∞ : WithTop ℕ∞)) Y
      hasCompactSupport := HasCompactSupport.of_compactSpace _ }
  have hEq : (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E) (E := fun y : M =>
        Tensor0SSpace r I y) x (pointwiseEndoCLM (I := I) (M := M) g op hlinear hlocal r x
        (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E) (E := fun y : M =>
        Tensor0SSpace r I y) x ((op r W).toSection x
          (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x))) := by
    funext x
    apply congrArg (fun z => TotalSpace.mk' (Tensor0SModel r ℝ E)
      (E := fun y : M => Tensor0SSpace r I y) x z)
    change (op r (tensorAtSection (I := I) (M := M) g r x
        (Tensor0SSpace.toTensorRSSpace (I := I) (s := r) (Y x)))).toSection x
        (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x) =
      (op r W).toSection x (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)
    have hval : (tensorAtSection (I := I) (M := M) g r x
        (Tensor0SSpace.toTensorRSSpace (I := I) (s := r) (Y x))).toSection x = W.toSection x := by
      rw [tensorAtSection_toSection]
      change Tensor0SSpace.toTensorRSSpace (I := I) (s := r) (Y x) =
        Tensor0SField.toTensorRSField (n := (∞ : WithTop ℕ∞)) Y x
      rw [Tensor0SField.toRS0_eq]
    have hop := hlocal r (tensorAtSection (I := I) (M := M) g r x
      (Tensor0SSpace.toTensorRSSpace (I := I) (s := r) (Y x))) W x hval
    rw [hop]
  rw [hEq]
  let T : TensorRSField (∞ : WithTop ℕ∞) 0 r := (op r W).toSection
  exact (TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) T).contMDiff

private noncomputable def operatorFieldEndo
    (g : SmoothRiemannianMetric I M)
    (op : ∀ r : ℕ, SmoothCcTensor g 0 r → SmoothCcTensor g 0 r)
    (hlinear : ∀ (r : ℕ) (c₁ c₂ : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      (op r (c₁ • W₁ + c₂ • W₂)).toSection x =
        c₁ • (op r W₁).toSection x + c₂ • (op r W₂).toSection x)
    (hlocal : ∀ (r : ℕ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      W₁.toSection x = W₂.toSection x → (op r W₁).toSection x = (op r W₂).toSection x)
    (r : ℕ) : SmoothCcTensor g r r where
  toSection :=
    { toFun := fun x : M => TensorRSSpace.ofCLM
        (pointwiseEndoCLM (I := I) (M := M) g op hlinear hlocal r x)
      contMDiff_toFun := by
        simpa only [TensorRSSpace.ofCLM] using
          pointwiseEndoCLM_contMDiff (I := I) (M := M) g op hlinear hlocal r }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem exists_operatorField_apply_eq_of_pointwise_linear_local
    (g : SmoothRiemannianMetric I M)
    (op : ∀ r : ℕ, SmoothCcTensor g 0 r → SmoothCcTensor g 0 r)
    (hlinear : ∀ (r : ℕ) (c₁ c₂ : ℝ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      (op r (c₁ • W₁ + c₂ • W₂)).toSection x =
        c₁ • (op r W₁).toSection x + c₂ • (op r W₂).toSection x)
    (hlocal : ∀ (r : ℕ) (W₁ W₂ : SmoothCcTensor g 0 r) (x : M),
      W₁.toSection x = W₂.toSection x → (op r W₁).toSection x = (op r W₂).toSection x) :
    ∃ Φ : ∀ r : ℕ, SmoothCcTensor g r r,
      ∀ (r : ℕ) (W : SmoothCcTensor g 0 r) (x : M),
        (op r W).toSection x =
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from (Φ r).toSection x).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x)) := by
  let Φ : ∀ r : ℕ, SmoothCcTensor g r r :=
    fun r => operatorFieldEndo (I := I) (M := M) g op hlinear hlocal r
  refine ⟨Φ, fun r W x => ?_⟩
  have hpoint : (op r W).toSection x
      (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace r I x from (Φ r).toSection x)
        (W.toSection x (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)) := by
    change (op r W).toSection x
        (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x) =
      (op r (tensorAtSection (I := I) (M := M) g r x
        (Tensor0SSpace.toTensorRSSpace (I := I) (s := r)
          (W.toSection x (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x))))).toSection x
        (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)
    have hW : (tensorAtSection (I := I) (M := M) g r x
        (Tensor0SSpace.toTensorRSSpace (I := I) (s := r)
          (W.toSection x (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)))).toSection x =
        W.toSection x := by
      rw [tensorAtSection_toSection]
      exact toRS0_rs0_pointwise (I := I) (M := M) r x (W.toSection x)
    exact congrArg (fun A : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x =>
      A (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x))
      (hlocal r (tensorAtSection (I := I) (M := M) g r x
        (Tensor0SSpace.toTensorRSSpace (I := I) (s := r)
          (W.toSection x (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞)) (I := I) (M := M) x)))) W x hW).symm
  apply ContinuousLinearMap.ext
  intro c
  have hc := rankZero_eq_smul_one (I := I) (M := M) x c
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply, map_smul]
  rw [hpoint]

end Spectral
end Analysis
end DifferentialGeometry

end

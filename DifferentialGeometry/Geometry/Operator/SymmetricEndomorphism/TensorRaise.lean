module

public import DifferentialGeometry.Geometry.Operator.Tensor.CometricRaise
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.Defs

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis.Spectral
open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

noncomputable def symmRaiseEndoFib (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => DifferentialGeometry.Geometry.Metric.metricSharp
        (I := I) g x
        (ccTensorBilinSymm (I := I) g T x v).toLinearMap
      map_add' := fun v v' => by
        have h : ((ccTensorBilinSymm (I := I) g T x (v + v')).toLinearMap) =
            (ccTensorBilinSymm (I := I) g T x v).toLinearMap +
              (ccTensorBilinSymm (I := I) g T x v').toLinearMap := by
          ext w
          simp [map_add]
        rw [show DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
            (ccTensorBilinSymm (I := I) g T x (v + v')).toLinearMap =
            (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g x).symm
              (ccTensorBilinSymm (I := I) g T x (v + v')).toLinearMap from rfl,
          h, map_add]
        rfl
      map_smul' := fun c v => by
        have h : ((ccTensorBilinSymm (I := I) g T x (c • v)).toLinearMap) =
            c • (ccTensorBilinSymm (I := I) g T x v).toLinearMap := by
          ext w
          simp [map_smul]
        rw [show DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
            (ccTensorBilinSymm (I := I) g T x (c • v)).toLinearMap =
            (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g x).symm
              (ccTensorBilinSymm (I := I) g T x (c • v)).toLinearMap from rfl,
          h, map_smul]
        rfl }

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma symmRaiseEndoFib_apply (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) (v : TangentSpace I x) :
    symmRaiseEndoFib (I := I) (M := M) g T x v =
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
        (ccTensorBilinSymm (I := I) g T x v).toLinearMap := by
  rw [symmRaiseEndoFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [BoundarylessManifold I M] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma innerBilin_nondegenerate (g : SmoothRiemannianMetric I M) (x : M) :
    (DifferentialGeometry.Geometry.Operator.continuousBilinFormToBilin
      (TangentSpace I x) (g.inner x)).Nondegenerate := by
  constructor
  · intro v hv
    by_contra hne
    have hpos : 0 < g.inner x v v := g.pos x v hne
    have h0 : g.inner x v v = 0 := by
      simpa only [DifferentialGeometry.Geometry.Operator.continuousBilinFormToBilin,
        LinearMap.mk₂_apply] using hv v
    linarith
  · intro w hw
    by_contra hne
    have hpos : 0 < g.inner x w w := g.pos x w hne
    have h0 : g.inner x w w = 0 := by
      simpa only [DifferentialGeometry.Geometry.Operator.continuousBilinFormToBilin,
        LinearMap.mk₂_apply] using hw w
    linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma symmRaiseEndoFib_eq_symmRaiseEndoOfForm
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (x : M) :
    symmRaiseEndoFib (I := I) (M := M) g T x =
      DifferentialGeometry.Geometry.Operator.symmRaiseEndoOfForm
        (g.inner x) (innerBilin_nondegenerate (I := I) g x)
        ⟨ccTensorBilinSymm (I := I) g T x, fun v w =>
          ccTensorBilinSymm_symm (I := I) g T x v w⟩ := by
  apply ContinuousLinearMap.ext
  intro v
  apply (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g x).injective
  ext w
  rw [DifferentialGeometry.Geometry.Metric.metricFlatMap_apply, DifferentialGeometry.Geometry.Metric.metricFlatMap_apply, symmRaiseEndoFib_apply,
    DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  exact (DifferentialGeometry.Geometry.Operator.symmRaiseEndoOfForm_inner
    (g.inner x) (innerBilin_nondegenerate (I := I) g x)
    ⟨ccTensorBilinSymm (I := I) g T x, fun v w =>
      ccTensorBilinSymm_symm (I := I) g T x v w⟩ v w).symm

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma inner_symmRaiseEndo (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    g.inner x (symmRaiseEndoFib (I := I) (M := M) g T x v) w =
      ccTensorBilinSymm (I := I) g T x v w := by
  rw [symmRaiseEndoFib_eq_symmRaiseEndoOfForm]
  exact DifferentialGeometry.Geometry.Operator.symmRaiseEndoOfForm_inner
    (g.inner x) (innerBilin_nondegenerate (I := I) g x)
    ⟨ccTensorBilinSymm (I := I) g T x, fun v w =>
      ccTensorBilinSymm_symm (I := I) g T x v w⟩ v w

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem symmRaiseEndo_smooth (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) x
        (symmRaiseEndoFib (I := I) (M := M) g T x)) := by
  apply contMDiff_continuousLinearMap_section_of_apply (I := I) (M := M)
    (F₂ := E) (V₂ := fun y : M => TangentSpace I y)
    (φ := fun x : M => symmRaiseEndoFib (I := I) (M := M) g T x)
  intro Y
  have hcv : ∀ (α : M) (j : Fin (Module.finrank ℝ E)),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (ccTensorBilinSymm (I := I) g T b (Y b)).toLinearMap
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))
        (chartAt H α).source := by
    intro α j
    have hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) b
          (ccTensorBilinSymm (I := I) g T b)) :=
      ccTensorBilinSymm_contMDiff (I := I) g T
    have hBasis : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec (I := I) α j)
        (trivializationAt E (TangentSpace I) α).baseSet :=
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVec_contMDiffOn (I := I) α j
    have happ : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun b : M => (⟨b,
            ccTensorBilinSymm (I := I) g T b (Y b)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)⟩ :
            TotalSpace ℝ (Bundle.Trivial M ℝ)))
        (trivializationAt E (TangentSpace I) α).baseSet :=
      ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (b := id) hB.contMDiffOn Y.contMDiff.contMDiffOn hBasis
    have hbase :
        (trivializationAt E (TangentSpace I) α).baseSet =
          (chartAt H α).source :=
      trivializationAt_baseSet_eq_chartAt_source (I := I) α
    rw [hbase] at happ
    intro b hb
    have hpb := happ b hb
    rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpb
    exact hpb.2
  have hsmooth := DifferentialGeometry.Geometry.Operator.metricSharp_contMDiff_total
    (I := I) g
    (cv := fun b : M =>
      (ccTensorBilinSymm (I := I) g T b (Y b)).toLinearMap) hcv
  refine hsmooth.congr ?_
  intro x
  change TotalSpace.mk' E x
      (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x
        (ccTensorBilinSymm (I := I) g T x (Y x)).toLinearMap) =
    TotalSpace.mk' E x
      (symmRaiseEndoFib (I := I) (M := M) g T x (Y x))
  rw [symmRaiseEndoFib_apply]

noncomputable def symmRaiseEndo (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => symmRaiseEndoFib (I := I) (M := M) g T x
  contMDiff_toFun := symmRaiseEndo_smooth (I := I) (M := M) g T

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
@[simp] lemma symmRaiseEndo_apply (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) (x : M) :
    symmRaiseEndo (I := I) (M := M) g T x =
    symmRaiseEndoFib (I := I) (M := M) g T x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ccMultilinear_add (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) (x : M) :
    (Mixed.ccTensorMultilinear (I := I) g (T + U) x : Tensor0SSpace 2 I x) =
      (Mixed.ccTensorMultilinear (I := I) g T x : Tensor0SSpace 2 I x) +
        (Mixed.ccTensorMultilinear (I := I) g U x : Tensor0SSpace 2 I x) := by
  unfold Mixed.ccTensorMultilinear
  rw [SmoothCcTensor.toSection_add]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ccModel_add (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) (x : M) :
    Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g (T + U) x =
      Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g T x +
        Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g U x := by
  unfold Intrinsic.MetricRealization.Reconstruction.ccTensorModel
  rw [ccMultilinear_add, Tensor0SSpace.toModel_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ccBilinSymm_add (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) (x : M)
    (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g (T + U) x v w =
      ccTensorBilinSymm (I := I) g T x v w +
        ccTensorBilinSymm (I := I) g U x v w := by
  simp only [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, ccModel_add,
    add_apply]
  ring

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
lemma symmRaiseEndo_add (g : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2) :
    symmRaiseEndo (I := I) (M := M) g (T + U) =
      symmRaiseEndo (I := I) (M := M) g T +
        symmRaiseEndo (I := I) (M := M) g U := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.coe_add]
  change symmRaiseEndoFib (I := I) (M := M) g (T + U) x =
    symmRaiseEndoFib (I := I) (M := M) g T x +
      symmRaiseEndoFib (I := I) (M := M) g U x
  rw [symmRaiseEndoFib_eq_symmRaiseEndoOfForm,
    symmRaiseEndoFib_eq_symmRaiseEndoOfForm,
    symmRaiseEndoFib_eq_symmRaiseEndoOfForm]
  rw [show (⟨ccTensorBilinSymm (I := I) g (T + U) x, fun v w =>
        ccTensorBilinSymm_symm (I := I) g (T + U) x v w⟩ : SymmetricBilinForm (TangentSpace I x)) =
      ⟨ccTensorBilinSymm (I := I) g T x, fun v w =>
        ccTensorBilinSymm_symm (I := I) g T x v w⟩ +
      ⟨ccTensorBilinSymm (I := I) g U x, fun v w =>
        ccTensorBilinSymm_symm (I := I) g U x v w⟩ by
    apply Subtype.ext
    ext v w
    exact ccBilinSymm_add (I := I) g T U x v w]
  exact DifferentialGeometry.Geometry.Operator.symmRaiseEndoOfForm_add
    (g.inner x) (innerBilin_nondegenerate (I := I) g x) _ _

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
lemma symmRaiseEndo_smul (g : SmoothRiemannianMetric I M) (a : ℝ)
    (T : SmoothCcTensor g 0 2) :
    symmRaiseEndo (I := I) (M := M) g (a • T) =
      a • symmRaiseEndo (I := I) (M := M) g T := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.coe_smul]
  change symmRaiseEndoFib (I := I) (M := M) g (a • T) x =
    a • symmRaiseEndoFib (I := I) (M := M) g T x
  rw [symmRaiseEndoFib_eq_symmRaiseEndoOfForm,
    symmRaiseEndoFib_eq_symmRaiseEndoOfForm]
  rw [show (⟨ccTensorBilinSymm (I := I) g (a • T) x, fun v w =>
        ccTensorBilinSymm_symm (I := I) g (a • T) x v w⟩ : SymmetricBilinForm (TangentSpace I x)) =
      a • (⟨ccTensorBilinSymm (I := I) g T x, fun v w =>
        ccTensorBilinSymm_symm (I := I) g T x v w⟩ : SymmetricBilinForm (TangentSpace I x)) by
    apply Subtype.ext
    ext v w
    exact Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul (I := I) g a T x v w]
  exact DifferentialGeometry.Geometry.Operator.symmRaiseEndoOfForm_smul
    (g.inner x) (innerBilin_nondegenerate (I := I) g x) a _

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_bilin (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (x : M) (u w : E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 S x ![u, w] =
      ccTensorBilin (I := I) g S x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w) := by
  rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorModel]
  rw [show Mixed.ccTensorMultilinear (I := I) g S x =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        S.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [Tensor.CovGrad.UnitModel.unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma interior_product_toModel_eval (s : ℕ) (x : M)
    (v : TangentSpace I x) (D : Tensor0SSpace (s + 1) I x)
    (w : Fin s → E) :
    Tensor0SSpace.toModel
        (TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) s x v D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) w) := by
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_om_single (x : M) (om : Tensor0SSpace 1 I x)
    (m : Fin 1 → E) :
    Tensor0SSpace.toModel om m =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [Tensor0SSpace.toModel_apply_model_vector]
  rw [show (fun k : Fin 1 =>
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m k)) =
      (fun _ : Fin 1 =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) from by
    funext k
    fin_cases k
    rfl]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
lemma insert_symmRaise_eq (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
        (symmRaiseEndo (I := I) (M := M) g T) =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  have hleft : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
          (symmRaiseEndo (I := I) (M := M) g T)).toSection x) om) w =
      ccTensorBilinSymm (I := I) g T x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
        (inverseMetricSharpFib (I := I) g x om) := by
    rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
            (symmRaiseEndo (I := I) (M := M) g T)).toSection x) om) =
        SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
          (symmRaiseEndo (I := I) (M := M) g T x) om from rfl]
    rw [slotInsertEndoFib_apply_eval]
    rw [toModel_om_single (I := I) (M := M) x om
      (Function.update w 0
        (tangentLinearMapToModel
          (symmRaiseEndo (I := I) (M := M) g T x) (w 0)))]
    rw [Function.update_self, tangentLinearMapToModel_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [symmRaiseEndo_apply]
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
        (symmRaiseEndoFib (I := I) (M := M) g T x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om
        (symmRaiseEndoFib (I := I) (M := M) g T x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) from rfl]
    rw [← inverseMetricSharpFib_inner (I := I) g x om
      (symmRaiseEndoFib (I := I) (M := M) g T x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)))]
    rw [g.symm]
    rw [inner_symmRaiseEndo]
  rw [hleft]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))).toSection x) om) =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        cometricRaiseSlot0Fib g 0 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) om) from rfl]
  rw [Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g 0 x _ om]
  rw [interior_product_toModel_eval (I := I) (M := M) 1 x
    (inverseMetricSharpFib (I := I) g x om) _ w]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) x from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel (I := I) g
    (Equiv.swap (0 : Fin 2) 1)
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i : Fin 2 =>
      (Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g x om)) w : Fin 2 → E)
          ((Equiv.swap (0 : Fin 2) 1) i)) =
      (![w 0, tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) g x om)] : Fin 2 → E) from by
    funext i
    fin_cases i <;> rfl]
  rw [unitModel_eq_bilin (I := I) (M := M) g
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) x
    (w 0) (tangentSpaceModelContinuousLinearEquiv (I := I) x
      (inverseMetricSharpFib (I := I) g x om))]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g T x]
  rw [ContinuousLinearEquiv.symm_apply_apply]




end DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism

end

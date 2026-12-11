module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.Divergence
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.HomFieldActionL2JetBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.SlotExtension.Parallelism
public import Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Module
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real

public section


open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_operatorFieldApplication_cometricDoubleTrace_eq (g₀ : SmoothRiemannianMetric I M) (p : ℕ)
    (W : SmoothCcTensor g₀ 0 (p + 2)) :
    covGrad (I := I) (M := M) g₀ 0 p
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p)
          W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2 + 1) (p + 1)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p))
        (covGrad (I := I) (M := M) g₀ 0 (p + 2) W) := by
  rw [OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g₀ (p + 2) p
    (cometricDoubleTraceField (I := I) g₀ p) W]
  rw [cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ p]
  exact add_eq_right.mpr (DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_zero_left (I := I) (M := M) g₀ (p + 2) (p + 1) W)

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_covGrad_operatorFieldApplication_cometricDoubleTrace_eq (g₀ : SmoothRiemannianMetric I M) (p : ℕ)
    (W : SmoothCcTensor g₀ 0 (p + 2)) :
    covGrad (I := I) (M := M) g₀ 0 (p + 1)
        (covGrad (I := I) (M := M) g₀ 0 p
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2) p
            (cometricDoubleTraceField (I := I) g₀ p) W)) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2 + 1 + 1) (p + 1 + 1)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (p + 2 + 1) (p + 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p)))
        (covGrad (I := I) (M := M) g₀ 0 (p + 2 + 1)
          (covGrad (I := I) (M := M) g₀ 0 (p + 2) W)) := by
  rw [covGrad_operatorFieldApplication_cometricDoubleTrace_eq (I := I) (M := M) g₀ p W]
  rw [OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g₀ (p + 2 + 1) (p + 1)
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p))
    (covGrad (I := I) (M := M) g₀ 0 (p + 2) W)]
  rw [DifferentialGeometry.Analysis.Spectral.covGrad_slotExtend_eq_zero_of_covGrad_eq_zero (I := I) (M := M) g₀ (p + 2) p
    (cometricDoubleTraceField (I := I) g₀ p)
    (cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ p)]
  exact add_eq_right.mpr (DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_zero_left (I := I) (M := M) g₀ (p + 2 + 1) (p + 1 + 1)
    (covGrad (I := I) (M := M) g₀ 0 (p + 2) W))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_toModel_unitEval_gen
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g₀ 0 s) (x : M)
    (v : Fin s → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ s W x v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma unitModel_operatorFieldApplication_cometricDoubleTrace_eq_dualTrace
    (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (W : SmoothCcTensor g₀ 0 (p + 2))
    (x : M) (v : Fin p → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ p
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p)
          W) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (p + 2) W x
          (Fin.cons (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
        (cometricDoubleTraceField (I := I) g₀ p).toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (p + 2) I x from
          W.toSection x)) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (show Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x from
        (cometricDoubleTraceField (I := I) g₀ p).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (p + 2) I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  rw [cometricDoubleTraceField_toSection, cometricDoubleTraceFib_toModel,
    modelDoubleTrace_apply (E := E) p (CometricDoubleTrace.cometricLmodel (I := I) g₀ x)]
  rfl

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma secondCovDeriv_frame_unitEval_eq_iteratedCovGrad_gen
    (g₀ : SmoothRiemannianMetric I M) (t : ℕ) (W : SmoothCcTensor g₀ 0 t) (x : M)
    (v : Fin t → E) (i : Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
          tensorSecondCovDeriv (I := I) g₀ 0 t
            (smoothOrthoFrame (I := I) g₀ x i) (smoothOrthoFrame (I := I) g₀ x i)
            (fun z : M => W.toSection z) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 2) (iteratedCovGrad (I := I) g₀ 0 t 2 W) x
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x i x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x i x)) v)) := by
  have hbridge := tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval
    (I := I) (M := M) g₀ t W
    (X := smoothOrthoFrame (I := I) g₀ x i)
    (Y := smoothOrthoFrame (I := I) g₀ x i)
    (smoothOrthoFrame_smooth (I := I) g₀ x i) (smoothOrthoFrame_smooth (I := I) g₀ x i) x v
  exact hbridge.symm

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
lemma unitModel_rawConnLap_eq_frame_sum_covariantTensor
    (g₀ : SmoothRiemannianMetric I M) (t : ℕ) (W : SmoothCcTensor g₀ 0 t) (x : M)
    (v : Fin t → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ t (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 t W) x v =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 2) (iteratedCovGrad (I := I) g₀ 0 t 2 W) x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x i x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x i x)) v)) := by
  classical
  rw [unitModel_eq_toModel_unitEval_gen]
  have hsec : (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 t W).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
          tensorSecondCovDeriv (I := I) g₀ 0 t
            (smoothOrthoFrame (I := I) g₀ x i) (smoothOrthoFrame (I := I) g₀ x i)
            (fun z : M => W.toSection z) x) := by
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply (I := I) g₀ 0 t W x,
      rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g₀ 0 t
        (fun z : M => W.toSection z) x]
  rw [show
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 t W).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace t I x from
          tensorSecondCovDeriv (I := I) g₀ 0 t
            (smoothOrthoFrame (I := I) g₀ x i) (smoothOrthoFrame (I := I) g₀ x i)
            (fun z : M => W.toSection z) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from by
    rw [hsec, sum_apply]]
  rw [← Tensor0SSpace.toModelL_apply (s := t) (x := x),
    map_sum (Tensor0SSpace.toModelL t x)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Tensor0SSpace.toModelL_apply]
  exact secondCovDeriv_frame_unitEval_eq_iteratedCovGrad_gen (I := I) g₀ t W x v i

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank
    (g₀ : SmoothRiemannianMetric I M) (t : ℕ) (W : SmoothCcTensor g₀ 0 t) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 t W =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)
        (iteratedCovGrad (I := I) g₀ 0 t 2 W) := by
  classical
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [unitModel_rawConnLap_eq_frame_sum_covariantTensor (I := I) g₀ t W x v,
    unitModel_operatorFieldApplication_cometricDoubleTrace_eq_dualTrace (I := I) g₀ t
      (iteratedCovGrad (I := I) g₀ 0 t 2 W) x v]
  exact
    (cometric_dualTrace_eq_orthoFrame_diag
    (I := I) g₀ (s := t) x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 2) (iteratedCovGrad (I := I) g₀ 0 t 2 W) x) v).symm

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covDivergence_eq_cometricDoubleTrace_apply_covGrad
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)) :
    covDivergence (I := I) (M := M) g₀ s V =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
        (covGrad (I := I) (M := M) g₀ 0 (s + 1) V) := by
  classical
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [unitModel_operatorFieldApplication_cometricDoubleTrace_eq_dualTrace (I := I) g₀ s
    (covGrad (I := I) (M := M) g₀ 0 (s + 1) V) x v]
  refine Eq.trans ?_
    (cometric_dualTrace_eq_orthoFrame_diag
      (I := I) g₀ (s := s) x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (s + 2)
        (covGrad (I := I) (M := M) g₀ 0 (s + 1) V) x) v).symm
  rw [unitModel_eq_toModel_unitEval_gen]
  have hsec : (covDivergence (I := I) (M := M) g₀ s V).toSection x =
      ∑ i : Fin (Module.finrank ℝ E),
        covDivergenceBilinear (I := I) (M := M) g₀ s V x
          (smoothOrthoFrame (I := I) g₀ x i x) (smoothOrthoFrame (I := I) g₀ x i x) := by
    rw [covDivergence_toSection_apply]
    rfl
  rw [show
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s) I x from
        (covDivergence (I := I) (M := M) g₀ s V).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          covDivergenceBilinear (I := I) (M := M) g₀ s V x
            (smoothOrthoFrame (I := I) g₀ x i x) (smoothOrthoFrame (I := I) g₀ x i x))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from by
    rw [hsec, sum_apply]]
  rw [← Tensor0SSpace.toModelL_apply (s := s) (x := x),
    map_sum (Tensor0SSpace.toModelL s x)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Tensor0SSpace.toModelL_apply]
  have hSmooth_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z : M => TotalSpace.mk' E (E := fun w : M => TangentSpace I w) z
        (smoothOrthoFrame (I := I) g₀ x i z)) x :=
    (smoothOrthoFrame_smooth (I := I) g₀ x i).contMDiffAt.mdifferentiableAt (by simp)
  rw [codiffPsi_apply (I := I) (M := M) g₀ s V x hSmooth_at hSmooth_at]
  rw [contractCovariant_toModel_apply (I := I) (M := M) s x
    (smoothOrthoFrame (I := I) g₀ x i x)
    ((TensorNabla.TensorRS.tensorRSCovariantDerivative I M 0 (s + 1)
        (leviCivitaConnection (I := I) g₀)).toFun (fun z : M => V.toSection z) x
      (smoothOrthoFrame (I := I) g₀ x i x))
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) v]
  have hcov := covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 (s + 1) V x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    (Fin.cons
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₀ x i x))
      (Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₀ x i x)) v))
  rw [tensorCovDerivAt_def] at hcov
  rw [unitModel_eq_toModel_unitEval_gen]
  simpa only [ContinuousLinearEquiv.symm_apply_apply,
    Matrix.vecTail, Fin.cons_comp_succ, Fin.cons_zero] using hcov.symm

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem rawTensorConnLapSmooth_l2Inner_selfAdjoint (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T v : SmoothCcTensor g r s) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T).toFun v.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s T.toFun
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s v).toFun := by
  have hTv := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
    (I := I) (M := M) g r s T v
  have hvT := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
    (I := I) (M := M) g r s v T
  have hsymm1 := Integration.L2.Pairing.tensorL2Inner_symm (I := I) (M := M) g r (s + 1)
    (covGrad (I := I) (M := M) g r s T).toFun (covGrad (I := I) (M := M) g r s v).toFun
  have hsymm2 := Integration.L2.Pairing.tensorL2Inner_symm (I := I) (M := M) g r s
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s v).toFun T.toFun
  rw [hsymm1, hvT] at hTv
  rw [← hsymm2]
  linarith [hTv]

omit [CompactSpace M] [BoundarylessManifold I M] in
theorem pointwiseTensorCurv_l2Inner_eq_covDivergence_commutator
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (X : SmoothCcTensor g 0 s) (Z : SmoothCcTensor g 0 (s + 1)) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (pointwiseTensorCurv (I := I) (M := M) g s X).toFun Z.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s X.toFun
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s (covDivergence (I := I) (M := M) g s Z) -
          covDivergence (I := I) (M := M) g s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Z)).toFun := by
  classical
  have hptc : (pointwiseTensorCurv (I := I) (M := M) g s X).toFun =
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s X)).toFun -
        (covGrad (I := I) (M := M) g 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s X)).toFun := by
    unfold pointwiseTensorCurv
    rw [SmoothCcTensor.toFun_sub]
  have hK : (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s (covDivergence (I := I) (M := M) g s Z) -
      covDivergence (I := I) (M := M) g s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Z)).toFun =
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s
          (covDivergence (I := I) (M := M) g s Z)).toFun -
        (covDivergence (I := I) (M := M) g s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Z)).toFun :=
    SmoothCcTensor.toFun_sub _ _
  rw [hptc, hK]
  rw [tensorL2Inner_sub_left_smoothCc (I := I) (M := M) g 0 (s + 1)
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s X))
    (covGrad (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s X)) Z]
  rw [tensorL2Inner_sub_right_smoothCc (I := I) (M := M) g 0 s X
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s (covDivergence (I := I) (M := M) g s Z))
    (covDivergence (I := I) (M := M) g s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Z))]
  have h1 : Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s X)).toFun Z.toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s X.toFun
        (covDivergence (I := I) (M := M) g s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Z)).toFun := by
    rw [rawTensorConnLapSmooth_l2Inner_selfAdjoint (I := I) (M := M) g 0 (s + 1)
      (covGrad (I := I) (M := M) g 0 s X) Z]
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) g s X (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 1) Z)
  have h2 : Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
      (covGrad (I := I) (M := M) g 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s X)).toFun Z.toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s X.toFun
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s
          (covDivergence (I := I) (M := M) g s Z)).toFun := by
    rw [tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) g s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s X) Z]
    rw [rawTensorConnLapSmooth_l2Inner_selfAdjoint (I := I) (M := M) g 0 s
      X (covDivergence (I := I) (M := M) g s Z)]
  linarith [h1, h2]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma unitModel_operatorFieldApplication_slotExtend_slotExtend_cometric
    (g₀ : SmoothRiemannianMetric I M) (t : ℕ) (U : SmoothCcTensor g₀ 0 (t + 4))
    (x : M) (a b : E) (v : Fin t → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 2)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 4) (t + 2)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (t + 2 + 1) (t + 1)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)))
          U) x
        (Fin.cons a (Fin.cons b v)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 4) U x
          (Fin.cons a (Fin.cons b
            (Fin.cons (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              (Fin.cons ((Module.finBasis ℝ E) k) v)))) := by
  rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [show ((show Tensor0SSpace (t + 4) I x →L[ℝ] Tensor0SSpace (t + 2) I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (t + 2 + 1) (t + 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (t + 2) t
            (cometricDoubleTraceField (I := I) g₀ t))).toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 4) I x from
          U.toSection x)) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (show Tensor0SSpace (t + 4) I x →L[ℝ] Tensor0SSpace (t + 2) I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (t + 2 + 1) (t + 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (t + 2) t
            (cometricDoubleTraceField (I := I) g₀ t))).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (t + 4) I x from
          U.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  rw [OperatorField.Defs.Spectral.slotExtend_toSection, OperatorField.Basic.Spectral.slotExtendFib_apply_eval]
  rw [OperatorField.Defs.Spectral.slotExtend_toSection, OperatorField.Basic.Spectral.slotExtendFib_apply_eval]
  rw [cometricDoubleTraceField_toSection, cometricDoubleTraceFib_toModel,
    modelDoubleTrace_apply (E := E) t (CometricDoubleTrace.cometricLmodel (I := I) g₀ x)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)]
  rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)]
  rfl

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iteratedCovGrad_two_operatorFieldApplication_cometricDoubleTrace_eq
    (g₀ : SmoothRiemannianMetric I M) (p : ℕ) (W : SmoothCcTensor g₀ 0 (p + 2)) :
    iteratedCovGrad (I := I) g₀ 0 p 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p)
          W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (p + 2 + 1 + 1) (p + 1 + 1)
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (p + 2 + 1) (p + 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (p + 2) p (cometricDoubleTraceField (I := I) g₀ p)))
        (iteratedCovGrad (I := I) g₀ 0 (p + 2) 2 W) :=
  covGrad_covGrad_operatorFieldApplication_cometricDoubleTrace_eq (I := I) (M := M) g₀ p W

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawTensorConnLapSmooth_cometricDoubleTrace_apply_comm
    (g₀ : SmoothRiemannianMetric I M) (t : ℕ) (W : SmoothCcTensor g₀ 0 (t + 2)) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 t
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)
          W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (t + 2) W) := by
  classical
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [unitModel_rawConnLap_eq_frame_sum_covariantTensor (I := I) g₀ t
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t) W) x
      v]
  rw [unitModel_operatorFieldApplication_cometricDoubleTrace_eq_dualTrace (I := I) g₀ t
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (t + 2) W) x v]
  have hlhs : ∀ i : Fin (Module.finrank ℝ E),
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 2)
          (iteratedCovGrad (I := I) g₀ 0 t 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t
              (cometricDoubleTraceField (I := I) g₀ t) W)) x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x i x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x i x)) v)) =
        ∑ k : Fin (Module.finrank ℝ E),
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 4)
            (iteratedCovGrad (I := I) g₀ 0 (t + 2) 2 W) x
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x i x))
              (Fin.cons
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₀ x i x))
                (Fin.cons (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  (Fin.cons ((Module.finBasis ℝ E) k) v)))) := by
    intro i
    rw [iteratedCovGrad_two_operatorFieldApplication_cometricDoubleTrace_eq (I := I) (M := M) g₀ t W]
    exact unitModel_operatorFieldApplication_slotExtend_slotExtend_cometric (I := I) (M := M) g₀ t
      (iteratedCovGrad (I := I) g₀ 0 (t + 2) 2 W) x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₀ x i x))
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₀ x i x)) v
  have hrhs : ∀ k : Fin (Module.finrank ℝ E),
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 2)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (t + 2) W) x
          (Fin.cons (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) =
        ∑ i : Fin (Module.finrank ℝ E),
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ (t + 4)
            (iteratedCovGrad (I := I) g₀ 0 (t + 2) 2 W) x
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x i x))
              (Fin.cons
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₀ x i x))
                (Fin.cons (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  (Fin.cons ((Module.finBasis ℝ E) k) v)))) := by
    intro k
    exact unitModel_rawConnLap_eq_frame_sum_covariantTensor (I := I) g₀ (t + 2) W x
      (Fin.cons (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (Fin.cons ((Module.finBasis ℝ E) k) v))
  rw [Finset.sum_congr rfl (fun i _ => hlhs i), Finset.sum_congr rfl (fun k _ => hrhs k)]
  rw [Finset.sum_comm]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLap_covDivergence_commutator_eq_operatorFieldApplication_pointwiseTensorCurv
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (Z : SmoothCcTensor g₀ 0 (s + 1)) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s (covDivergence (I := I) (M := M) g₀ s Z) -
        covDivergence (I := I) (M := M) g₀ s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Z) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
        (pointwiseTensorCurv (I := I) (M := M) g₀ (s + 1) Z) := by
  have h1 : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s (covDivergence (I := I) (M := M) g₀ s Z) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 2)
          (covGrad (I := I) (M := M) g₀ 0 (s + 1) Z)) := by
    rw [covDivergence_eq_cometricDoubleTrace_apply_covGrad (I := I) (M := M) g₀ s Z]
    exact rawTensorConnLapSmooth_cometricDoubleTrace_apply_comm (I := I) (M := M) g₀ s
      (covGrad (I := I) (M := M) g₀ 0 (s + 1) Z)
  have h2 : covDivergence (I := I) (M := M) g₀ s
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Z) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
        (covGrad (I := I) (M := M) g₀ 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Z)) :=
    covDivergence_eq_cometricDoubleTrace_apply_covGrad (I := I) (M := M) g₀ s
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Z)
  rw [h1, h2]
  rw [← OperatorField.Basic.Spectral.operatorFieldApplication_sub_right (I := I) (M := M) g₀ (s + 2) s
    (cometricDoubleTraceField (I := I) g₀ s)]
  rfl

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem exists_iteratedCovGrad_covDivergence_l2_le
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (V : SmoothCcTensor g₀ 0 (s + 1)),
        ‖iteratedCovGrad (I := I) g₀ 0 s p (covDivergence (I := I) (M := M) g₀ s V)‖ ≤
          K p * ∑ k ∈ Finset.range (p + 2), ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) k V‖ := by
  classical
  obtain ⟨cc, hcc_nn, hcc⟩ :=
    exists_operatorFieldApplication_iteratedCovGrad_l2_window_bound (I := I) (M := M) g₀ (s + 2) s
      (cometricDoubleTraceField (I := I) g₀ s)
  refine ⟨cc, hcc_nn, fun p V => ?_⟩
  rw [covDivergence_eq_cometricDoubleTrace_apply_covGrad (I := I) (M := M) g₀ s V]
  refine le_trans (hcc (covGrad (I := I) (M := M) g₀ 0 (s + 1) V) p) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hcc_nn p)
  have hterm : ∀ i ∈ Finset.range (p + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 2) i (covGrad (I := I) (M := M) g₀ 0 (s + 1) V)‖ =
        ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (1 + i) V‖ := by
    intro i _
    have h0 : covGrad (I := I) (M := M) g₀ 0 (s + 1) V =
        iteratedCovGrad (I := I) g₀ 0 (s + 1) 1 V := rfl
    rw [h0]
    exact iteratedCovGrad_comp_norm (I := I) (M := M) g₀ (s + 1) 1 i V
  rw [Finset.sum_congr rfl hterm]
  have hreindex : ∑ i ∈ Finset.range (p + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (1 + i) V‖ =
      ∑ i ∈ Finset.range (p + 1), ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) (i + 1) V‖ := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.add_comm 1 i]
  rw [hreindex]
  have hshift := Finset.sum_range_succ'
    (fun k => ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) k V‖) (p + 1)
  have h0nn : (0 : ℝ) ≤ ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) 0 V‖ := norm_nonneg _
  linarith [hshift]

section CurvatureCommutatorL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_iteratedCovGrad_rawConnLap_covDivergence_commutator_l2_le
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (Z : SmoothCcTensor g₀ 0 (s + 1)),
        ‖iteratedCovGrad (I := I) g₀ 0 s p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s (covDivergence (I := I) (M := M) g₀ s Z) -
              covDivergence (I := I) (M := M) g₀ s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 1) Z))‖ ≤
          K p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a Z‖ := by
  classical
  obtain ⟨cc, hcc_nn, hcc⟩ :=
    exists_operatorFieldApplication_iteratedCovGrad_l2_window_bound (I := I) (M := M) g₀ (s + 2) s
      (cometricDoubleTraceField (I := I) g₀ s)
  obtain ⟨Kp, hKp_nn, hKp⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g₀ (s + 1)
  refine ⟨fun p => cc p * ∑ i ∈ Finset.range (p + 1), Kp i,
    fun p => mul_nonneg (hcc_nn p) (Finset.sum_nonneg (fun i _ => hKp_nn i)),
    fun p Z => ?_⟩
  rw [rawConnLap_covDivergence_commutator_eq_operatorFieldApplication_pointwiseTensorCurv (I := I) (M := M) g₀ s Z]
  refine le_trans (hcc (pointwiseTensorCurv (I := I) (M := M) g₀ (s + 1) Z) p) ?_
  have hJ_nn : (0 : ℝ) ≤ ∑ a ∈ Finset.range (p + 2),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a Z‖ :=
    Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hterm : ∀ i ∈ Finset.range (p + 1),
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 2) i
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + 1) Z)‖ ≤
        Kp i * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad (I := I) g₀ 0 (s + 1) a Z‖ := by
    intro i hi
    rw [Finset.mem_range] at hi
    refine le_trans (hKp i Z) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKp_nn i)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => norm_nonneg _)
    exact Finset.range_subset_range.mpr (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (hcc_nn p)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

end CurvatureCommutatorL2

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covDiv_operatorFieldApply (g₀ : SmoothRiemannianMetric I M)
    (Φ : SmoothCcTensor g₀ 1 1) (W : SmoothCcTensor g₀ 0 1) :
    covDivergence (I := I) (M := M) g₀ 0
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 1 Φ W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 0
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 0
            (cometricDoubleTraceField (I := I) g₀ 0)
            (covGrad (I := I) (M := M) g₀ 1 1 Φ)) W +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 0
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 0
            (cometricDoubleTraceField (I := I) g₀ 0)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 1 Φ))
          (covGrad (I := I) (M := M) g₀ 0 1 W) := by
  rw [covDivergence_eq_cometricDoubleTrace_apply_covGrad, OperatorField.Calculus.covGrad_operatorFieldApply_eq,
    OperatorField.Basic.Spectral.operatorFieldApplication_add_right]
  rw [OperatorField.operatorFieldApply_assoc, OperatorField.operatorFieldApply_assoc]

end Elliptic
end Analysis
end DifferentialGeometry

end

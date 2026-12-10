module

public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.BracketDivergenceForm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Grid
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.LoweredRepresentation
public import DifferentialGeometry.Geometry.Curvature.OrthonormalFrameTrace
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all DifferentialGeometry.Geometry.TensorField.Defs
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (coframeS_zero_eq_unitZeroSec)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

open DifferentialGeometry.Analysis.Multilinear.Curry
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Perturbation (gFibreOpBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm ccTensorBilin ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (ccTensorBilin_apply ccTensorModel)
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear)
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

namespace Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
end Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

section RiemannLoweredDifference

namespace Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

def quadraticConnectionDifferenceCc (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 1 3 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 3
    (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀ (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma quadraticConnectionDifferenceCc_toModel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (w : Fin 3 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁).toSection x) om) w =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))) := by
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁).toSection x) om) =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 3
          (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) om) from rfl]
  rw [Tensor.toModel_operatorFieldComposition_termSlotEndoPassZeroCc_eval (I := I) (M := M) g₀
    (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁) (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x om w]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) =
      ConnectionDifference.connectionDifferencePairing (I := I) g₁ g₀ x om from rfl]
  rw [Tensor0SSpace.toModel_apply_model_vector]
  rw [show (fun j : Fin 2 =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (if j = 0 then
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2)))
          else w 0)) =
      (Fin.cons (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 2)))
        (fun _ : Fin 1 =>
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0)) :
        Fin 2 → TangentSpace I x) from by
    funext j
    refine Fin.cases ?_ ?_ j
    · rw [ite_eq_left rfl, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    · intro i
      rw [ite_eq_right (Fin.succ_ne_zero i)]
      rfl]
  rw [ConnectionDifference.connectionDifferencePairing_apply]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rfl

def covectorExtensionSection (g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) :
    Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun y : M => Tensor0SSpace 1 I y)⟯ :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 1
  ⟨fun b : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b
      (smoothExtensionTangent (I := I) x (inverseMetricSharpFib (I := I) g₀ x om) b),
   by
     have hU : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
         (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
           (smoothExtensionTangent (I := I) x (inverseMetricSharpFib (I := I) g₀ x om) b)) :=
       smoothExtensionTangent_contMDiff (I := I) x (inverseMetricSharpFib (I := I) g₀ x om)
     exact ContMDiff.clm_bundle_apply (b := id) (ConnectionDifference.g0FlatField_contMDiff (I := I) g₀) hU⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma covectorExtensionSection_self (g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) :
    covectorExtensionSection (I := I) (M := M) g₀ x om x = om := by
  change DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x
      (smoothExtensionTangent (I := I) x (inverseMetricSharpFib (I := I) g₀ x om) x) = om
  rw [smoothExtensionTangent_eq (I := I) x (inverseMetricSharpFib (I := I) g₀ x om)]
  exact DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₀ x om

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatini_covGradQuadratic_toModel
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (om : Tensor0SSpace 1 I x)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
  Tensor0SSpace.toModel
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
      ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
        quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) om)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])) =
  DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
      (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) +
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)) (X x)) := by
  let omSec := covectorExtensionSection (I := I) (M := M) g₀ x om
  have homx : omSec x = om := covectorExtensionSection_self (I := I) (M := M) g₀ x om
  have hsplit : ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
      ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
        quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) om) =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) om) +
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁).toSection x) om) := by
    rw [SmoothCcTensor.toSection_add]
    rfl
  rw [hsplit, Tensor0SSpace.toModel_add, add_apply]
  have hbridge : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) om)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
        (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) := by
    rw [← homx]
    rw [ConnectionDifference.connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) (M := M) g₁ g₀ omSec X Y Z x]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rw [hbridge]
  rw [quadraticConnectionDifferenceCc_toModel (I := I) (M := M) g₀ g₁ x om
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]))]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma palatini_raisedLowered_toModel
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (om : Tensor0SSpace 1 I x)
    (v : Fin 3 → E) :
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 2
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) om) v =
      g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)))
        (inverseMetricSharpFib (I := I) g₀ x om) -
      g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2)))
        (inverseMetricSharpFib (I := I) g₀ x om) := by
  let u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 2
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))).toSection x) om) =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        CometricDoubleTrace.cometricRaiseSlot0Fib g₀ 2 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
            (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)
            (unitTensor (I := I) (M := M) x))) om) from rfl]
  rw [Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 2 x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
      (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)
      (unitTensor (I := I) (M := M) x)) om]
  rw [DifferentialGeometry.Analysis.Sobolev.interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) 3 x
    (inverseMetricSharpFib (I := I) g₀ x om) _ v]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)
        (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ 4
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) x from rfl]
  rw [RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i : Fin 4 =>
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) g₀ x om)) v : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 1) i)) =
    (![v 0, tangentSpaceModelContinuousLinearEquiv (I := I) x u, v 1, v 2] : Fin 4 → E) from by
    funext i
    fin_cases i <;> rfl]
  rw [riemannLoweredBackgroundDifference_unitModel_apply (I := I) (M := M) g₀ g₁ x
    (![v 0, tangentSpaceModelContinuousLinearEquiv (I := I) x u, v 1, v 2] : Fin 4 → E)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_sub_toModel
    (g₀ : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g₀ 1 3)
    (x : M) (om : Tensor0SSpace 1 I x) (v : Fin 3 → E) :
    Tensor0SSpace.toModel (((A - B).toSection x) om) v =
      Tensor0SSpace.toModel ((A.toSection x) om) v -
        Tensor0SSpace.toModel ((B.toSection x) om) v := by
  rw [show (((A - B).toSection x) om) = (A.toSection x) om - (B.toSection x) om from by
    rw [SmoothCcTensor.toSection_sub]
    rfl]
  rw [Tensor0SSpace.toModel_sub, sub_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatini_permuted_toModel
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (om : Tensor0SSpace 1 I x)
    (v : Fin 3 → E) (σ : Equiv.Perm (Fin 3))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (htup : ((fun i => v (σ i)) : Fin 3 → E) =
    Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])) :
  Tensor0SSpace.toModel
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
          quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) om) v =
  DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
      (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) +
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)) (X x)) := by
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
          quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) om) =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        rsDomDomCongr σ
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
            quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁).toSection x)) om) from by
    rw [Tensor.rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply (I := I) (M := M) σ
    ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
      quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁).toSection x) om]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [htup]
  exact palatini_covGradQuadratic_toModel g₀ g₁ x om X Y Z

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannLoweredBackgroundDifference_palatini_repr
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 2
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) =
      Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
            quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁) -
        Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
            quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  let vt : Fin 3 → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)
  set X0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothExtensionTangentSection (I := I) (M := M) x (vt 0) with hX0_def
  set X1 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothExtensionTangentSection (I := I) (M := M) x (vt 1) with hX1_def
  set X2 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothExtensionTangentSection (I := I) (M := M) x (vt 2) with hX2_def
  have hX0x : X0 x = vt 0 := smoothExtensionTangent_eq (I := I) x (vt 0)
  have hX1x : X1 x = vt 1 := smoothExtensionTangent_eq (I := I) x (vt 1)
  have hX2x : X2 x = vt 2 := smoothExtensionTangent_eq (I := I) x (vt 2)
  have hpair (ww : TangentSpace I x) :
      g₀.inner x ww (inverseMetricSharpFib (I := I) g₀ x om) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om ww :=
    (DifferentialGeometry.Analysis.Sobolev.cotangentToDual_eq_inner_sharp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ x om ww).symm
  have htor : (leviCivitaConnection (I := I) g₀).torsion = 0 := leviCivitaConnection_torsion_eq_zero (I := I) g₀
  have hpal := riemannSec_difference (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
    (X := fun b => X0 b) (Y := fun b => X1 b) (Z := fun b => X2 b)
    X0.contMDiff X1.contMDiff X2.contMDiff htor x
  have hop1 : riemannOp (leviCivitaConnection (I := I) g₁) x (vt 0) (vt 1) (vt 2) =
      riemannSec (leviCivitaConnection (I := I) g₁) (fun b => X0 b) (fun b => X1 b) (fun b => X2 b) x := by
    rw [← hX0x, ← hX1x, ← hX2x]
    exact riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₁)
      X0.contMDiff X1.contMDiff X2.contMDiff
  have hop0 : riemannOp (leviCivitaConnection (I := I) g₀) x (vt 0) (vt 1) (vt 2) =
      riemannSec (leviCivitaConnection (I := I) g₀) (fun b => X0 b) (fun b => X1 b) (fun b => X2 b) x := by
    rw [← hX0x, ← hX1x, ← hX2x]
    exact riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₀)
      X0.contMDiff X1.contMDiff X2.contMDiff
  have hLHS := palatini_raisedLowered_toModel (I := I) (M := M) g₀ g₁ x om v
  rw [hLHS]
  rw [palatini_sub_toModel]
  have htup1 : ((fun i => v ((Equiv.swap (1 : Fin 3) 2) i)) : Fin 3 → E) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X0 x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X2 x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (X1 x)]) := by
    rw [hX0x, hX2x, hX1x]
    simp only [vt, ContinuousLinearEquiv.apply_symm_apply]
    funext k
    fin_cases k <;> rfl
  have htup2 : ((fun i => v ((finRotate 3) i)) : Fin 3 → E) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X1 x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X2 x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (X0 x)]) := by
    rw [hX1x, hX2x, hX0x]
    simp only [vt, ContinuousLinearEquiv.apply_symm_apply]
    funext k
    fin_cases k <;> rfl
  rw [palatini_permuted_toModel g₀ g₁ x om v (Equiv.swap (1 : Fin 3) 2) X0 X2 X1 htup1]
  rw [palatini_permuted_toModel g₀ g₁ x om v (finRotate 3) X1 X2 X0 htup2]
  rw [hop1, hop0]
  rw [hpal]
  rw [map_add (g₀.inner x), add_apply]
  rw [map_add (g₀.inner x), add_apply]
  rw [map_sub (g₀.inner x), sub_apply]
  rw [map_sub (g₀.inner x), sub_apply]
  simp only [hpair]
  have hc1 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun b => X0 b) (fun b => X1 b) (fun b => X2 b) x =
      covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b => X0 b) (fun b => X1 b) (fun b => X2 b) x := rfl
  have hc2 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun b => X1 b) (fun b => X0 b) (fun b => X2 b) x =
      covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b => X1 b) (fun b => X0 b) (fun b => X2 b) x := rfl
  have hq1 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (X2 x) (X1 x)) (X0 x) =
      CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
        (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
          (fun b => X1 b) (fun b => X2 b) x) ((fun b => X0 b) x) := rfl
  have hq2 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (X2 x) (X0 x)) (X1 x) =
      CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
        (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
          (fun b => X0 b) (fun b => X2 b) x) ((fun b => X1 b) x) := rfl
  rw [← hc1, ← hc2, ← hq1, ← hq2]
  ring

def gridSumPairCount (m1 m2 : ℕ) : ℝ :=
  ∑ k1 ∈ Finset.range m1, ∑ k2 ∈ Finset.range m2, tGridCount k1 * tGridCount k2

lemma gridSumPairCount_nonneg (m1 m2 : ℕ) : 0 ≤ gridSumPairCount m1 m2 :=
  Finset.sum_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ =>
    mul_nonneg (tGridCount_nonneg k1) (tGridCount_nonneg k2)

lemma gridSum_mul_gridSum_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (m1 m2 m3 : ℕ)
    (h3 : m1 + m2 ≤ m3 + 1) :
    (∑ k ∈ Finset.range m1, Combinatorics.compositionGrid b k) *
      (∑ k ∈ Finset.range m2, Combinatorics.compositionGrid b k) ≤
    gridSumPairCount m1 m2 * ∑ k ∈ Finset.range m3, Combinatorics.compositionGrid b k := by
  classical
  have hG_nn : ∀ k, 0 ≤ Combinatorics.compositionGrid b k :=
    fun k => Combinatorics.compositionGrid_nonneg b hb k
  have hS3_nn : 0 ≤ ∑ k ∈ Finset.range m3, Combinatorics.compositionGrid b k :=
    Finset.sum_nonneg fun k _ => hG_nn k
  rw [Finset.sum_mul]
  rw [gridSumPairCount, Finset.sum_mul]
  refine Finset.sum_le_sum fun k1 hk1 => ?_
  calc Combinatorics.compositionGrid b k1 *
        ∑ k ∈ Finset.range m2, Combinatorics.compositionGrid b k
      = ∑ k2 ∈ Finset.range m2, Combinatorics.compositionGrid b k1 *
          Combinatorics.compositionGrid b k2 := by rw [Finset.mul_sum]
    _ ≤ ∑ k2 ∈ Finset.range m2, (tGridCount k1 * tGridCount k2) *
          (∑ k ∈ Finset.range m3, Combinatorics.compositionGrid b k) := by
        refine Finset.sum_le_sum fun k2 hk2 => ?_
        refine le_trans (antidiagonalTupleGrid_mul_le b hb k1 k2) ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (tGridCount_nonneg k1) (tGridCount_nonneg k2))
        refine Finset.single_le_sum (f := fun k => Combinatorics.compositionGrid b k)
          (fun k _ => hG_nn k) ?_
        rw [Finset.mem_range] at hk1 hk2 ⊢
        omega
    _ = (∑ k2 ∈ Finset.range m2, tGridCount k1 * tGridCount k2) *
          (∑ k ∈ Finset.range m3, Combinatorics.compositionGrid b k) := by
        rw [Finset.sum_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma perturbationSharpEndoFib_apply (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (v : TangentSpace I x) :
    deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x v =
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x (ccTensorBilinSymm (I := I) g₀ T x v).toLinearMap := by
  rw [deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib, LinearMap.coe_toContinuousLinearMap']
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma inner_perturbationSharpEndoFib (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (v w : TangentSpace I x) :
    g₀.inner x (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x v) w =
      ccTensorBilinSymm (I := I) g₀ T x v w := by
  rw [perturbationSharpEndoFib_apply]
  exact DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g₀ x
    (ccTensorBilinSymm (I := I) g₀ T x v).toLinearMap w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma unitModel_eq_ccTensorBilin_pt (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    unitModel (I := I) (M := M) g₀ 2 S b ![u, w] = ccTensorBilin (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply (I := I) g₀ S b u w, ccTensorModel]
  rw [show ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) from rfl]
  rw [unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannLoweringDifference_slotInsert_repr (g₀ g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ - riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁ =
      RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
          (OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))) := by
  classical
  apply RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  let mt : Fin 4 → TangentSpace I x :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)
  have hLHS : unitModel (I := I) (M := M) g₀ 4
      (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
        riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) x m =
      ccTensorBilinSymm (I := I) g₀ T x
        (riemannOp (leviCivitaConnection (I := I) g₁) x (mt 0) (mt 2) (mt 3)) (mt 1) := by
    have hsub : unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
          riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) x m =
        unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁) x m -
          unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) x m := by
      rw [unitModel, unitModel, unitModel]
      rw [show ((riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
            riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁).toSection x) =
          (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁).toSection x -
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁).toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [sub_apply, Tensor0SSpace.toModel_sub,
        sub_apply]
    rw [hsub]
    rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₁ g₁ x m]
    rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₁ x m]
    rw [htie x (riemannOp (leviCivitaConnection (I := I) g₁) x (mt 0) (mt 2) (mt 3)) (mt 1)]
    ring
  rw [hLHS]
  rw [RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
      (OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
        (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))
      (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  have happ : unitModel (I := I) (M := M) g₀ 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
        (OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
          (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))) x
      (fun i => m ((Equiv.swap (0 : Fin 4) 1) i)) =
      unitModel (I := I) (M := M) g₀ 4
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)) x
        (Function.update (fun i => m ((Equiv.swap (0 : Fin 4) 1) i)) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
            ((fun i => m ((Equiv.swap (0 : Fin 4) 1) i)) 0))) := by
    rw [unitModel, unitModel]
    rw [show ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
        (OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
          (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))
        (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁))).toSection x)
        (unitTensor (I := I) (M := M) x) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 4 0 x
        (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
          (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x)
          (unitTensor (I := I) (M := M) x)) from by
      rw [OperatorField.operatorFieldComposition_toSection]
      rfl]
    rw [slotInsertEndoFib_apply_eval]
  rw [happ]
  rw [RicciDeTurck.domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) x]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i : Fin 4 =>
      (Function.update (fun i' => m ((Equiv.swap (0 : Fin 4) 1) i')) 0
        (tangentLinearMapToModel
          (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
          ((fun i' => m ((Equiv.swap (0 : Fin 4) 1) i')) 0)))
        ((Equiv.swap (0 : Fin 4) 1) i)) =
      (![m 0, tangentLinearMapToModel
          (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1),
        m 2, m 3] : Fin 4 → E) from by
    funext i
    fin_cases i
    · change (Function.update (fun i' => m ((Equiv.swap (0 : Fin 4) 1) i')) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
            (m ((Equiv.swap (0 : Fin 4) 1) 0)))) ((Equiv.swap (0 : Fin 4) 1) 0) = m 0
      rw [show ((Equiv.swap (0 : Fin 4) 1) 0) = (1 : Fin 4) from by decide]
      rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
      rw [show ((Equiv.swap (0 : Fin 4) 1) 1) = (0 : Fin 4) from by decide]
    · change (Function.update (fun i' => m ((Equiv.swap (0 : Fin 4) 1) i')) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
            (m ((Equiv.swap (0 : Fin 4) 1) 0)))) ((Equiv.swap (0 : Fin 4) 1) 1) =
        tangentLinearMapToModel
          (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1)
      rw [show ((Equiv.swap (0 : Fin 4) 1) 1) = (0 : Fin 4) from by decide]
      rw [Function.update_self]
      rw [show ((Equiv.swap (0 : Fin 4) 1) 0) = (1 : Fin 4) from by decide]
      rfl
    · change (Function.update (fun i' => m ((Equiv.swap (0 : Fin 4) 1) i')) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
            (m ((Equiv.swap (0 : Fin 4) 1) 0)))) ((Equiv.swap (0 : Fin 4) 1) 2) = m 2
      rw [show ((Equiv.swap (0 : Fin 4) 1) 2) = (2 : Fin 4) from by decide]
      rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
      rw [show ((Equiv.swap (0 : Fin 4) 1) 2) = (2 : Fin 4) from by decide]
    · change (Function.update (fun i' => m ((Equiv.swap (0 : Fin 4) 1) i')) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T x)
            (m ((Equiv.swap (0 : Fin 4) 1) 0)))) ((Equiv.swap (0 : Fin 4) 1) 3) = m 3
      rw [show ((Equiv.swap (0 : Fin 4) 1) 3) = (3 : Fin 4) from by decide]
      rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
      rw [show ((Equiv.swap (0 : Fin 4) 1) 3) = (3 : Fin 4) from by decide]]
  rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₁ x]
  rw [show (![m 0, tangentLinearMapToModel
      (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1),
    m 2, m 3] : Fin 4 → E) 0 = m 0 from rfl]
  rw [show (![m 0, tangentLinearMapToModel
      (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1),
    m 2, m 3] : Fin 4 → E) 1 = tangentLinearMapToModel
      (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1) from rfl]
  rw [show (![m 0, tangentLinearMapToModel
      (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1),
    m 2, m 3] : Fin 4 → E) 2 = m 2 from rfl]
  rw [show (![m 0, tangentLinearMapToModel
      (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x) (m 1),
    m 2, m 3] : Fin 4 → E) 3 = m 3 from rfl]
  simp only [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [g₀.symm x (riemannOp (leviCivitaConnection (I := I) g₁) x (mt 0) (mt 2) (mt 3))
    (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoFib (I := I) (M := M) g₀ T x (mt 1))]
  rw [inner_perturbationSharpEndoFib (I := I) (M := M) g₀ T x (mt 1)
    (riemannOp (leviCivitaConnection (I := I) g₁) x (mt 0) (mt 2) (mt 3))]
  rw [ccTensorBilinSymm_symm (I := I) g₀ T x (mt 1)
    (riemannOp (leviCivitaConnection (I := I) g₁) x (mt 0) (mt 2) (mt 3))]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma fiberNormSqComponent_zero_toModel_pt
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 s)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 0 → Fin n) (L : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 0 s (S.toSection x) n e K L =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
          (unitTensor (I := I) (M := M) x))
        (fun k => (show E from e (L k))) := by
  rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 0 s (S.toSection x) n e K L =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from S.toSection x)
        (coframeS (I := I) (M := M) g₀ x 0 e K) (fun k => e (L k)) from rfl]
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g₀ x e K]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_ccTensor02Symm_zero_le_of_ball (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2 := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [GagliardoNirenberg.FiberNorm.riemannianFiberNormSq_eq_sum_fiberNormSqComponent_sq_of_orthonormalFrame (I := I) (M := M) g₀ 0 2 x
    ((RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) e hnE horth]
  have hcomp : ∀ (K : Fin 0 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
        ((RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J) ^ 2 ≤ δ ^ 2 := by
    intro K J
    have hval : fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
        ((RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J =
        ccTensorBilinSymm (I := I) g₀ T x (e (J 0)) (e (J 1)) := by
      rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.fiberNormSqComponent_zero_toModel_pt (I := I) (M := M) g₀ 2 x
        (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) e K J]
      rw [show Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (unitTensor (I := I) (M := M) x))
          (fun k => (show E from e (J k))) =
          unitModel (I := I) (M := M) g₀ 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) x
            ![e (J 0), e (J 1)] from by
        rw [unitModel]
        refine congrArg _ ?_
        funext k
        fin_cases k <;> rfl]
      rw [unitModel_eq_ccTensorBilin_pt (I := I) (M := M) g₀
        (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) x (e (J 0)) (e (J 1))]
      rw [RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ T x (e (J 0)) (e (J 1))]
    rw [hval]
    have habs := hbound x (e (J 0)) (e (J 1))
    have h00 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by
      rw [horth (J 0) (J 0), ite_eq_left rfl]
    have h11 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by
      rw [horth (J 1) (J 1), ite_eq_left rfl]
    rw [h00, h11, Real.sqrt_one, mul_one, mul_one] at habs
    have := abs_nonneg (ccTensorBilinSymm (I := I) g₀ T x (e (J 0)) (e (J 1)))
    nlinarith [habs, sq_abs (ccTensorBilinSymm (I := I) g₀ T x (e (J 0)) (e (J 1)))]
  calc (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 2
          ((RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) n e K J) ^ 2)
      ≤ ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n, δ ^ 2 :=
        Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun J _ => hcomp K J
    _ = (Fintype.card (Fin 0 → Fin n) : ℝ) * ((Fintype.card (Fin 2 → Fin n) : ℝ) * δ ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2 := by
        have hc0 : (Fintype.card (Fin 0 → Fin n) : ℝ) = 1 := by
          simp
        have hc2 : (Fintype.card (Fin 2 → Fin n) : ℝ) = (n : ℝ) ^ 2 := by
          simp only [Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring
        rw [hc0, hc2, one_mul, hnE]

omit [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_iteratedCovGrad_slotInsert3_perturbationSharp_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 j
          (OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
            (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) := by
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 3
    (deTurckLieConnectionDifferenceDerivativePerturbSharpEndoField (I := I) (M := M) g₀ T) j x) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [deTurckLieConnectionDifferenceDerivativeSlotInsert_perturbSharp_eq_raise_ccTensor02Symm
    (I := I) (M := M) g₀ T]
  rw [ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
    (RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
      (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) j x]
  rw [RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1) (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) j x]

end Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
    (I := I) (M := M) g₀ hδ₀
  set AA : ℕ → ℕ → ℝ := fun i i' => ∑ l ∈ Finset.range (i + 1 - i'),
    CA i' * CA l * gridSumPairCount (i' + 2) (l + 2) with hAA_def
  have hAA_nn : ∀ i i', 0 ≤ AA i i' := by
    intro i i'
    rw [hAA_def]
    exact Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hCA_nn i') (hCA_nn l)) (gridSumPairCount_nonneg _ _)
  clear_value AA
  refine ⟨fun i => 8 * CA (i + 1) + 8 * (operatorFieldApplicationGdiag (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i'),
    fun i => by
      have h1 : 0 ≤ ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i' :=
        Finset.sum_nonneg fun i' _ => mul_nonneg (Nat.cast_nonneg _) (hAA_nn i i')
      have h2 := operatorFieldApplicationGdiag_nonneg (E := E) i
      have h4 := hCA_nn (i + 1)
      positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hgoal_eq : (∑ k ∈ Finset.range (i + 3),
      ∑ n ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          ∏ m : Fin n, b (e m)) =
      ∑ k ∈ Finset.range (i + 3), Combinatorics.compositionGrid b k := rfl
  rw [hgoal_eq]
  set WW : ℝ := ∑ k ∈ Finset.range (i + 3), Combinatorics.compositionGrid b k
    with hWW_def
  have hWW_nn : 0 ≤ WW := by
    rw [hWW_def]
    exact Finset.sum_nonneg fun k _ => Combinatorics.compositionGrid_nonneg b hb k
  have hgsum_le_WW : ∀ m : ℕ, m ≤ i + 3 →
      (∑ k ∈ Finset.range m, Combinatorics.compositionGrid b k) ≤ WW := by
    intro m hm
    rw [hWW_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hm) ?_
    intro k _ _
    exact Combinatorics.compositionGrid_nonneg b hb k
  clear_value WW
  have hstep1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 i
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 2
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)))).toSection x) := by
    rw [Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 2
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) i x]
    rw [Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 1)
      (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) i x]
  rw [hstep1]
  rw [riemannLoweredBackgroundDifference_palatini_repr (I := I) (M := M) g₀ g₁]
  set DQ : SmoothCcTensor g₀ 1 3 :=
    CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) +
      quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁ with hDQ_def
  have hrs_eq : ∀ σ : Equiv.Perm (Fin 3),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ DQ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i DQ).toSection x) := by
    intro σ
    exact riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 1 3 σ DQ
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 σ DQ)
      (fun y d => by
        rw [Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x
  have hsubsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) DQ -
        Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) DQ)).toSection x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) DQ)).toSection x +
      (- (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) DQ)).toSection x) := by
    rw [sub_eq_add_neg, iteratedCovGrad_add, iteratedCovGrad_neg,
      SmoothCcTensor.toSection_add]
    rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) DQ)).toSection +
        (- CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) DQ)).toSection) x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (Equiv.swap (1 : Fin 3) 2) DQ)).toSection x +
      (- CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 1 3 (finRotate 3) DQ)).toSection x from rfl]
    rw [SmoothCcTensor.toSection_neg]
    rfl
  rw [hsubsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (3 + i) x _ _) ?_
  rw [DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_neg_fib (I := I) (M := M) g₀ 1 (3 + i) x]
  rw [hrs_eq (Equiv.swap (1 : Fin 3) 2), hrs_eq (finRotate 3)]
  have hDQsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i DQ).toSection x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x +
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x := by
    rw [hDQ_def, iteratedCovGrad_add, SmoothCcTensor.toSection_add]
    rfl
  have hD_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
      CA (i + 1) * WW := by
    rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 2 i
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x]
    refine le_trans (hCA g₁ T htie hδ_le hδ0 hbound (i + 1) x) ?_
    exact mul_le_mul_of_nonneg_left (hgsum_le_WW (i + 3) (le_refl _)) (hCA_nn (i + 1))
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i'
            (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
              (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) * AA i i') * WW := by
    intro i' hi'
    have hi'le : i' ≤ i := by
      rw [Finset.mem_range] at hi'; omega
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i'
          (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) *
          (CA i' * ∑ k ∈ Finset.range (i' + 2), Combinatorics.compositionGrid b k) := by
      refine le_trans (riemannianFiberNormSq_iteratedCovGrad_termSlotPass_connectionDifferenceTerm_le
        (I := I) (M := M) g₀ g₁ i' x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact hCA g₁ T htie hδ_le hδ0 hbound i' x
    have hA2 : (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) ≤
        ∑ l ∈ Finset.range (i + 1 - i'),
          CA l * ∑ k ∈ Finset.range (l + 2), Combinatorics.compositionGrid b k :=
      Finset.sum_le_sum fun l _ => hCA g₁ T htie hδ_le hδ0 hbound l x
    have hprod_nn1 : 0 ≤ ∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + l) x _
    have hfr_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    have hgsA_nn : 0 ≤ CA i' * ∑ k ∈ Finset.range (i' + 2),
        Combinatorics.compositionGrid b k :=
      mul_nonneg (hCA_nn i') (Finset.sum_nonneg fun k _ =>
        Combinatorics.compositionGrid_nonneg b hb k)
    have hpairsum : ∀ l ∈ Finset.range (i + 1 - i'),
        (CA i' * ∑ k ∈ Finset.range (i' + 2), Combinatorics.compositionGrid b k) *
          (CA l * ∑ k ∈ Finset.range (l + 2), Combinatorics.compositionGrid b k) ≤
        (CA i' * CA l * gridSumPairCount (i' + 2) (l + 2)) * WW := by
      intro l hl
      have hl_le : l ≤ i - i' := by
        rw [Finset.mem_range] at hl; omega
      have hgs := gridSum_mul_gridSum_le b hb (i' + 2) (l + 2) (i + 3) (by omega)
      calc (CA i' * ∑ k ∈ Finset.range (i' + 2), Combinatorics.compositionGrid b k) *
            (CA l * ∑ k ∈ Finset.range (l + 2), Combinatorics.compositionGrid b k)
          = (CA i' * CA l) *
              ((∑ k ∈ Finset.range (i' + 2), Combinatorics.compositionGrid b k) *
                (∑ k ∈ Finset.range (l + 2), Combinatorics.compositionGrid b k)) := by
            ring
        _ ≤ (CA i' * CA l) * (gridSumPairCount (i' + 2) (l + 2) *
              (∑ k ∈ Finset.range (i + 3), Combinatorics.compositionGrid b k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCA_nn i') (hCA_nn l))
            exact hgs
        _ ≤ (CA i' * CA l) * (gridSumPairCount (i' + 2) (l + 2) * WW) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCA_nn i') (hCA_nn l))
            refine mul_le_mul_of_nonneg_left ?_ (gridSumPairCount_nonneg _ _)
            exact hgsum_le_WW (i + 3) (le_refl _)
        _ = (CA i' * CA l * gridSumPairCount (i' + 2) (l + 2)) * WW := by ring
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i'
            (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
              (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) *
        ∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        ≤ ((Module.finrank ℝ E : ℝ) *
            (CA i' * ∑ k ∈ Finset.range (i' + 2), Combinatorics.compositionGrid b k)) *
          ∑ l ∈ Finset.range (i + 1 - i'),
            CA l * ∑ k ∈ Finset.range (l + 2), Combinatorics.compositionGrid b k :=
          mul_le_mul hA1 hA2 hprod_nn1 (mul_nonneg hfr_nn hgsA_nn)
      _ = (Module.finrank ℝ E : ℝ) *
          ∑ l ∈ Finset.range (i + 1 - i'),
            (CA i' * ∑ k ∈ Finset.range (i' + 2), Combinatorics.compositionGrid b k) *
              (CA l * ∑ k ∈ Finset.range (l + 2), Combinatorics.compositionGrid b k) := by
          rw [mul_assoc, Finset.mul_sum]
      _ ≤ (Module.finrank ℝ E : ℝ) *
          ∑ l ∈ Finset.range (i + 1 - i'),
            (CA i' * CA l * gridSumPairCount (i' + 2) (l + 2)) * WW := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpairsum) hfr_nn
      _ = ((Module.finrank ℝ E : ℝ) * AA i i') * WW := by
          have hAAval : AA i i' = ∑ l ∈ Finset.range (i + 1 - i'),
              CA i' * CA l * gridSumPairCount (i' + 2) (l + 2) := by rw [hAA_def]
          rw [hAAval, ← Finset.sum_mul]
          ring
  have hQ_le : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) ≤
      (operatorFieldApplicationGdiag (E := E) i *
        ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i') * WW := by
    rw [show quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁ =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 3
          (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) from rfl]
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 1 2 3
      (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
        (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x) ?_
    calc operatorFieldApplicationGdiag (E := E) i *
          ∑ i' ∈ Finset.range (i + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + i') x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i'
                  (Tensor.termSlotEndoPassZeroCc (I := I) (M := M) g₀
                    (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) *
              ∑ l ∈ Finset.range (i + 1 - i'),
                riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        ≤ operatorFieldApplicationGdiag (E := E) i *
            ∑ i' ∈ Finset.range (i + 1), ((Module.finrank ℝ E : ℝ) * AA i i') * WW :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (operatorFieldApplicationGdiag_nonneg (E := E) i)
      _ = (operatorFieldApplicationGdiag (E := E) i *
            ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i') * WW := by
          rw [← Finset.sum_mul]
          ring
  rw [hDQsec]
  have hsum_le := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (3 + i) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x)
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
      (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x)
  have hDQfull : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x +
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
        (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) ≤
      2 * (CA (i + 1) * WW) +
        2 * ((operatorFieldApplicationGdiag (E := E) i *
          ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i') * WW) := by
    refine le_trans hsum_le ?_
    linarith [hD_le, hQ_le]
  calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (3 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 3 i
          (quadraticConnectionDifferenceCc (I := I) (M := M) g₀ g₁)).toSection x)
      ≤ 2 * (2 * (CA (i + 1) * WW) +
          2 * ((operatorFieldApplicationGdiag (E := E) i *
            ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i') * WW)) +
        2 * (2 * (CA (i + 1) * WW) +
          2 * ((operatorFieldApplicationGdiag (E := E) i *
            ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i') * WW)) := by
        linarith [hDQfull]
    _ = (8 * CA (i + 1) + 8 * (operatorFieldApplicationGdiag (E := E) i *
          ∑ i' ∈ Finset.range (i + 1), (Module.finrank ℝ E : ℝ) * AA i i')) * WW := by
        ring

namespace Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma linearMap_trace_eq_orthoFrame_inner_sum (g₀ : SmoothRiemannianMetric I M)
    (x : M) (G : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) G =
      ∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x (G (smoothOrthoFrame (I := I) g₀ x i x))
          (smoothOrthoFrame (I := I) g₀ x i x) := by
  exact trace_eq_ortho_sum (I := I) (M := M) g₀ x G
    (fun i => smoothOrthoFrame (I := I) g₀ x i x)
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ x i j)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_om_eval_lc (x : M) (om : Tensor0SSpace 1 I x) (V : E) :
    Tensor0SSpace.toModel om (fun _ : Fin 1 => V) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm V) := by
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rfl

end Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem slotInsert_ricMixedSharp_sub_ricEndoRaised_eq_raise_doubleTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricEndoRaisedField (I := I) (M := M) g₀) =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 2
            (cometricDoubleTraceField (I := I) g₀ 2)
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))) := by
  classical
  set W2 : SmoothCcTensor g₀ 0 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 2
      (cometricDoubleTraceField (I := I) g₀ 2)
      (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) with hW2_def
  have hW2unitModel : ∀ (x : M) (mm : Fin 2 → E),
      unitModel (I := I) (M := M) g₀ 2 W2 x mm =
        ricciTensor (I := I) g₁ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (mm 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (mm 1)) -
          ricciTensor (I := I) g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (mm 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (mm 1)) := by
    intro x mm
    let mmt : Fin 2 → TangentSpace I x :=
      fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (mm i)
    have hsec : (W2.toSection x) =
        (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
            CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ 2 x).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁).toSection x) := by
      rw [hW2_def, OperatorField.operatorFieldComposition_toSection, cometricDoubleTraceField_toSection]
    rw [unitModel]
    rw [show (W2.toSection x) (unitTensor (I := I) (M := M) x) =
        CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ 2 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁).toSection x)
            (unitTensor (I := I) (M := M) x)) from by rw [hsec]; rfl]
    rw [cometricDoubleTraceFib_toModel]
    rw [modelDoubleTrace_apply]
    have hT : Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁).toSection x)
          (unitTensor (I := I) (M := M) x)) =
        unitModel (I := I) (M := M) g₀ 4
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x := rfl
    rw [hT]
    rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
      (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
      (unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x)
      mm]
    have hker : ∀ i : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x i x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x i x)) mm)) =
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x
            (smoothOrthoFrame (I := I) g₀ x i x) (mmt 0) (mmt 1))
            (smoothOrthoFrame (I := I) g₀ x i x) -
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x
              (smoothOrthoFrame (I := I) g₀ x i x) (mmt 0) (mmt 1))
              (smoothOrthoFrame (I := I) g₀ x i x) := by
      intro i
      rw [riemannLoweredBackgroundDifference_unitModel_apply]
      rw [show (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x i x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x i x)) mm) : Fin 4 → E) 2 = mm 0 from rfl,
        show (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x i x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₀ x i x)) mm) : Fin 4 → E) 3 = mm 1 from rfl]
      simp [mmt]
    rw [Finset.sum_congr rfl (fun i _ => hker i), Finset.sum_sub_distrib]
    have htr1 : (∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x
            (smoothOrthoFrame (I := I) g₀ x i x) (mmt 0) (mmt 1))
            (smoothOrthoFrame (I := I) g₀ x i x)) =
        ricciTensor (I := I) g₁ x (mmt 0) (mmt 1) := by
      rw [ricciTensor_apply (I := I) g₁ x (mmt 0) (mmt 1),
        linearMap_trace_eq_orthoFrame_inner_sum (I := I) (M := M) g₀ x
          (ricciEndo (I := I) g₁ x (mmt 0) (mmt 1))]
      rfl
    have htr0 : (∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x
            (smoothOrthoFrame (I := I) g₀ x i x) (mmt 0) (mmt 1))
            (smoothOrthoFrame (I := I) g₀ x i x)) =
        ricciTensor (I := I) g₀ x (mmt 0) (mmt 1) := by
      rw [ricciTensor_apply (I := I) g₀ x (mmt 0) (mmt 1),
        linearMap_trace_eq_orthoFrame_inner_sum (I := I) (M := M) g₀ x
          (ricciEndo (I := I) g₀ x (mmt 0) (mmt 1))]
      rfl
    rw [htr1, htr0]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoRaisedField (I := I) (M := M) g₀)).toSection x) =
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁)).toSection x -
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoRaisedField (I := I) (M := M) g₀)).toSection x from by
    rw [SmoothCcTensor.toSection_sub]; rfl]
  apply ContinuousLinearMap.ext
  intro om
  rw [sub_apply]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  beta_reduce
  rw [Tensor0SSpace.toModel_sub, sub_apply]
  rw [show ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x) om from rfl]
  rw [show ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoRaisedField (I := I) (M := M) g₀)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x (ricEndoRaisedFib (I := I) g₀ x) om from rfl]
  rw [slotInsertEndoFib_apply_eval, slotInsertEndoFib_apply_eval]
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om with hu_def
  have hupd : ∀ V : TangentSpace I x,
      Function.update m 0 (tangentSpaceModelContinuousLinearEquiv (I := I) x V) =
        fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x V := by
    intro V
    funext j
    fin_cases j
    rfl
  have hsharp_pair : ∀ α : TangentSpace I x →ₗ[ℝ] ℝ,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x α) = α u := by
    intro α
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x α) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x α) from rfl]
    rw [← inverseMetricSharpFib_inner (I := I) g₀ x om (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x α), ← hu_def]
    exact DifferentialGeometry.Geometry.Metric.inner_metricSharp_right (I := I) g₀ x α u
  have hLmix : Tensor0SSpace.toModel om
      (Function.update m 0
        (tangentLinearMapToModel (ricMixedSharpEndoFib (I := I) (M := M) g₀ g₁ x) (m 0))) =
      (ricciTensor (I := I) g₁ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))).toLinearMap u := by
    rw [tangentLinearMapToModel_apply]
    rw [ricMixedSharpEndoFib_apply (I := I) (M := M) g₀ g₁ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
    rw [hupd, toModel_om_eval_lc, ContinuousLinearEquiv.symm_apply_apply, hsharp_pair]
  have hLraised : Tensor0SSpace.toModel om
      (Function.update m 0
        (tangentLinearMapToModel (ricEndoRaisedFib (I := I) g₀ x) (m 0))) =
      (ricciTensor (I := I) g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))).toLinearMap u := by
    rw [tangentLinearMapToModel_apply]
    rw [ricEndoRaisedFib_apply (I := I) g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))]
    rw [hupd, toModel_om_eval_lc, ContinuousLinearEquiv.symm_apply_apply, hsharp_pair]
  rw [hLmix, hLraised]
  rw [Tensor.cometricRaiseSlot0Field_toSection]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        CometricDoubleTrace.cometricRaiseSlot0Fib g₀ 0 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) W2).toSection x)
            (unitTensor (I := I) (M := M) x))) om) =
      DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
        (inverseMetricSharpFib (I := I) g₀ x om)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) W2).toSection x)
          (unitTensor (I := I) (M := M) x)) from
    Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
  rw [DifferentialGeometry.Analysis.Sobolev.interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) (0 + 1) x
    (inverseMetricSharpFib (I := I) g₀ x om) _ m]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) W2).toSection x)
          (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) W2) x from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i : Fin 2 =>
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om)) m : Fin 2 → E)
          ((Equiv.swap (0 : Fin 2) 1) i)) =
      (![m 0, tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 2 → E) from by
    funext i
    fin_cases i <;>
      simp [hu_def]]
  rw [hW2unitModel x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

end RiemannLoweredDifference

open DifferentialGeometry.Geometry.Metric.Contraction in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_ricciMixedSharpBackgroundDifference_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
                Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cPhi, hcPhi_nn, hcPhi⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 4 2 (cometricDoubleTraceField (I := I) g₀ 2)
  refine ⟨fun i => operatorFieldApplicationGdiag (E := E) i * cPhi * (∑ l ∈ Finset.range (i + 1), CA l),
    fun i => mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i) hcPhi_nn)
      (Finset.sum_nonneg fun l _ => hCA_nn l), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  have hb : ∀ j : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  rw [slotInsert_ricMixedSharp_sub_ricEndoRaised_eq_raise_doubleTrace (I := I) (M := M) g₀ g₁]
  rw [Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 2
        (cometricDoubleTraceField (I := I) g₀ 2)
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁))) i x]
  rw [Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 2
      (cometricDoubleTraceField (I := I) g₀ 2)
      (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)) i x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 0 4 2 (cometricDoubleTraceField (I := I) g₀ 2)
    (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x) ?_
  have hAzero : ∀ m : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + (m + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 (m + 1)
          (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) = 0 := by
    intro m
    rw [← Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 4 2 m
      (cometricDoubleTraceField (I := I) g₀ 2) x]
    rw [show CovariantGradient.covGrad (I := I) (M := M) g₀ 4 2 (cometricDoubleTraceField (I := I) g₀ 2) =
        (0 : SmoothCcTensor g₀ 4 3) from
      cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ 2]
    rw [show CovariantGradient.iteratedCovGrad (I := I) g₀ 4 3 m (0 : SmoothCcTensor g₀ 4 3) =
        (0 : SmoothCcTensor g₀ 4 (3 + m)) from by
      induction m with
      | zero => rw [CovariantGradient.iteratedCovGrad_zero]
      | succ m' ih => rw [CovariantGradient.iteratedCovGrad_succ, ih, CovariantGradient.covGrad_zero]]
    rw [show ((0 : SmoothCcTensor g₀ 4 (3 + m)).toSection x) =
        (0 : TensorRSSpace 4 (3 + m) I x) from by
      rw [SmoothCcTensor.toSection_zero]; rfl]
    exact riemannianFiberNormSq_zero (I := I) (M := M) g₀ 4 (3 + m) x
  have hBmono : ∀ i' : ℕ,
      (∑ l ∈ Finset.range (i + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)) ≤
      ∑ l ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) := by
    intro i'
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) ?_
    intro l _ _
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _
  have hterm : ∀ i' ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i'
            (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) *
        (∑ l ∈ Finset.range (i + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)) ≤
      (if i' = 0 then
        cPhi * ∑ l ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)
      else 0) := by
    intro i' _
    match i' with
    | 0 =>
        rw [ite_eq_left rfl]
        have hA0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 0
              (cometricDoubleTraceField (I := I) g₀ 2)).toSection x) ≤ cPhi := by
          rw [CovariantGradient.iteratedCovGrad_zero]
          exact hcPhi x
        refine mul_le_mul hA0 (hBmono 0) (Finset.sum_nonneg fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l) x _) hcPhi_nn
    | (m + 1) =>
        rw [ite_eq_right (by omega)]
        rw [hAzero m, zero_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [Finset.sum_ite_eq' (Finset.range (i + 1)) 0]
  rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hBackgroundrid : (∑ l ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x)) ≤
      (∑ l ∈ Finset.range (i + 1), CA l) *
        tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
    calc (∑ l ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
            (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x))
        ≤ ∑ l ∈ Finset.range (i + 1), CA l *
            tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) l := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          have h := hCA g₁ T htie hδ_le hδ0 hbound l x
          rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x l] at h
          exact h
      _ ≤ ∑ l ∈ Finset.range (i + 1), CA l *
            tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
          refine Finset.sum_le_sum (fun l hl => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (hCA_nn l)
          exact tWindow_mono _ hb (by
            have := Finset.mem_range.mp hl
            omega)
      _ = (∑ l ∈ Finset.range (i + 1), CA l) *
            tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
          rw [Finset.sum_mul]
  rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
  calc operatorFieldApplicationGdiag (E := E) i *
        (cPhi * ∑ l ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x))
      ≤ operatorFieldApplicationGdiag (E := E) i * (cPhi * ((∑ l ∈ Finset.range (i + 1), CA l) *
          tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i)) := by
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
        exact mul_le_mul_of_nonneg_left hBackgroundrid hcPhi_nn
    _ = operatorFieldApplicationGdiag (E := E) i * cPhi * (∑ l ∈ Finset.range (i + 1), CA l) *
          tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
        ring

namespace Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

lemma diagonalGrid_arith (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (i : ℕ) (G : ℝ) (hG : 0 ≤ G)
    (CL CD cbg : ℕ → ℝ) (hCL_nn : ∀ k, 0 ≤ CL k) (hCD_nn : ∀ k, 0 ≤ CD k)
    (hcbg_nn : ∀ k, 0 ≤ cbg k)
    (t u ap : ℝ) (wj vl : ℕ → ℝ)
    (ht : t ≤ 2 * u + 2 * ap)
    (hu : u ≤ CL i * tWindow b i)
    (hap : ap ≤ G * ∑ j ∈ Finset.range (i + 1), wj j * ∑ l ∈ Finset.range (i + 1 - j), vl l)
    (hwj : ∀ j, j ≤ i → wj j ≤ (2 * CL j + 2 * cbg j) * tWindow b j)
    (hvl_nn : ∀ l, 0 ≤ vl l)
    (hvl : ∀ l, l ≤ i → vl l ≤ CD l * Combinatorics.compositionGrid b l) :
    t ≤ (2 * CL i + 2 * (G * ∑ j ∈ Finset.range (i + 1), (2 * CL j + 2 * cbg j) *
        ∑ l ∈ Finset.range (i + 1 - j), CD l * tWindowMulConst j l)) * tWindow b i := by
  have hstep : ∀ j ∈ Finset.range (i + 1),
      wj j * ∑ l ∈ Finset.range (i + 1 - j), vl l ≤
        ((2 * CL j + 2 * cbg j) * ∑ l ∈ Finset.range (i + 1 - j),
          CD l * tWindowMulConst j l) * tWindow b i := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ i := by omega
    have hcj_nn : 0 ≤ 2 * CL j + 2 * cbg j := by
      have := hCL_nn j
      have := hcbg_nn j
      linarith
    have h1 : wj j * ∑ l ∈ Finset.range (i + 1 - j), vl l ≤
        ((2 * CL j + 2 * cbg j) * tWindow b j) * ∑ l ∈ Finset.range (i + 1 - j), vl l :=
      mul_le_mul_of_nonneg_right (hwj j hj_le) (Finset.sum_nonneg (fun l _ => hvl_nn l))
    refine le_trans h1 ?_
    have h2 : ∀ l ∈ Finset.range (i + 1 - j), tWindow b j * vl l ≤
        CD l * tWindowMulConst j l * tWindow b i := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hl_le : l ≤ i := by omega
      have hjl : j + l ≤ i := by omega
      have h3 : tWindow b j * vl l ≤
          tWindow b j * (CD l * Combinatorics.compositionGrid b l) :=
        mul_le_mul_of_nonneg_left (hvl l hl_le) (tWindow_nonneg b hb j)
      refine le_trans h3 ?_
      rw [show tWindow b j * (CD l * Combinatorics.compositionGrid b l) =
          CD l * (tWindow b j * Combinatorics.compositionGrid b l) from by ring]
      calc CD l * (tWindow b j * Combinatorics.compositionGrid b l)
          ≤ CD l * (tWindowMulConst j l * tWindow b (j + l)) :=
            mul_le_mul_of_nonneg_left
              (tWindow_mul_antidiagonalTupleGrid_le b hb j l) (hCD_nn l)
        _ ≤ CD l * (tWindowMulConst j l * tWindow b i) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (tWindow_mono b hb hjl)
                (tWindowMulConst_nonneg j l)) (hCD_nn l)
        _ = CD l * tWindowMulConst j l * tWindow b i := by ring
    calc ((2 * CL j + 2 * cbg j) * tWindow b j) * ∑ l ∈ Finset.range (i + 1 - j), vl l
        = (2 * CL j + 2 * cbg j) * ∑ l ∈ Finset.range (i + 1 - j), tWindow b j * vl l := by
          rw [mul_assoc, Finset.mul_sum]
      _ ≤ (2 * CL j + 2 * cbg j) * ∑ l ∈ Finset.range (i + 1 - j),
            CD l * tWindowMulConst j l * tWindow b i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) hcj_nn
      _ = ((2 * CL j + 2 * cbg j) * ∑ l ∈ Finset.range (i + 1 - j),
            CD l * tWindowMulConst j l) * tWindow b i := by
          rw [← Finset.sum_mul]
          ring
  have hW_nn : 0 ≤ tWindow b i := tWindow_nonneg b hb i
  have hap2 : ap ≤ G * ((∑ j ∈ Finset.range (i + 1), (2 * CL j + 2 * cbg j) *
      ∑ l ∈ Finset.range (i + 1 - j), CD l * tWindowMulConst j l) * tWindow b i) := by
    refine le_trans hap ?_
    refine mul_le_mul_of_nonneg_left ?_ hG
    refine le_trans (Finset.sum_le_sum hstep) (le_of_eq ?_)
    rw [← Finset.sum_mul]
  have hu2 : u ≤ CL i * tWindow b i := hu
  calc t ≤ 2 * u + 2 * ap := ht
    _ ≤ 2 * (CL i * tWindow b i) + 2 * (G * ((∑ j ∈ Finset.range (i + 1),
          (2 * CL j + 2 * cbg j) * ∑ l ∈ Finset.range (i + 1 - j),
            CD l * tWindowMulConst j l) * tWindow b i)) := by linarith
    _ = (2 * CL i + 2 * (G * ∑ j ∈ Finset.range (i + 1), (2 * CL j + 2 * cbg j) *
          ∑ l ∈ Finset.range (i + 1 - j), CD l * tWindowMulConst j l)) * tWindow b i := by
        ring

end Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

omit [I.Boundaryless] in
theorem exists_ricEndoBackgroundDifferenceField_covariant_jet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CL, hCL_nn, hCL⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciMixedSharpBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricEndoRaisedField (I := I) (M := M) g₀))
  refine ⟨fun i => 2 * CL i + 2 * (operatorFieldApplicationGdiag (E := E) i *
      ∑ j ∈ Finset.range (i + 1), (2 * CL j + 2 * cbg j) *
        ∑ l ∈ Finset.range (i + 1 - j), CD l * tWindowMulConst j l),
    fun i => ?_, ?_⟩
  · have h1 : 0 ≤ operatorFieldApplicationGdiag (E := E) i := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h2 : 0 ≤ ∑ j ∈ Finset.range (i + 1), (2 * CL j + 2 * cbg j) *
        ∑ l ∈ Finset.range (i + 1 - j), CD l * tWindowMulConst j l :=
      Finset.sum_nonneg (fun j _ => mul_nonneg
        (by have := hCL_nn j; have := hcbg_nn j; linarith)
        (Finset.sum_nonneg (fun l _ => mul_nonneg (hCD_nn l) (tWindowMulConst_nonneg j l))))
    have h3 := mul_nonneg h1 h2
    have h4 := hCL_nn i
    linarith
  · intro g₁ T htie δ hδ_le hδ0 hbound i x
    have hb : ∀ j : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) :=
      fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
    rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
    have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x +
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x := by
      rw [slotInsertEndoCc_zero_ricEndoBackgroundDifference_telescope (I := I) (M := M) g₀ g₁,
        iteratedCovGrad_add (I := I) g₀ 1 1 i _ _, SmoothCcTensor.toSection_add]
      rfl
    have hLHS : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
                Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x) := by
      rw [hsec]
      exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + i) x _ _
    have hu : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x) ≤
        CL i * tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
      rw [tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
      exact hCL g₁ T htie hδ_le hδ0 hbound i x
    have hap := riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 1 1 1
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0 (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) x
    have hwj : ∀ j, j ≤ i → riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (2 * CL j + 2 * cbg j) *
          tWindow (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) j := by
      intro j hj
      have hsplit : Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) =
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoRaisedField (I := I) (M := M) g₀)) +
          Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricEndoRaisedField (I := I) (M := M) g₀) := by
        rw [sub_add_cancel]
      have hsec2 : (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))).toSection x =
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
              Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x +
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x := by
        conv_lhs => rw [hsplit]
        rw [iteratedCovGrad_add (I := I) g₀ 1 1 j _ _, SmoothCcTensor.toSection_add]
        rfl
      rw [hsec2]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + j) x _ _) ?_
      have hone : 1 ≤ tWindow (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) j :=
        one_le_tWindow _ hb j
      have hb1 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
              Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x) ≤
          CL j * tWindow (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) j := by
        rw [tWindow_eq_tripleSum (I := I) (M := M) g₀ T x j]
        exact hCL g₁ T htie hδ_le hδ0 hbound j x
      have hb2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x) ≤
          cbg j * tWindow (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) j :=
        le_trans (hcbg j x) (le_mul_of_one_le_right (hcbg_nn j) hone)
      linarith
    have hvl : ∀ l, l ≤ i → riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
        CD l * Combinatorics.compositionGrid
          (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) l := by
      intro l _
      rw [antidiagonalTupleGrid_eq_doubleSum (I := I) (M := M) g₀ T x l]
      exact hCD g₁ T htie hδ_le hδ0 hbound l x
    exact diagonalGrid_arith
      (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) hb i
      (operatorFieldApplicationGdiag (E := E) i) (operatorFieldApplicationGdiag_nonneg (E := E) i)
      CL CD cbg hCL_nn hCD_nn hcbg_nn
      (riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x))
      (riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoRaisedField (I := I) (M := M) g₀))).toSection x))
      (riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 1
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)))).toSection x))
      (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricMixedSharpEndoField (I := I) (M := M) g₀ g₁))).toSection x))
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x))
      hLHS hu hap hwj
      (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + l) x _)
      hvl

section RiemannMixedBiContr

def riemannMixedKernelBilin (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (p q : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun v0 => (g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x v0 p q))
      map_add' := fun v0 v0' => by
        rw [(riemannOp (leviCivitaConnection (I := I) g₁) x).map_add v0 v0',
          add_apply, add_apply, map_add]
      map_smul' := fun c v0 => by
        rw [(riemannOp (leviCivitaConnection (I := I) g₁) x).map_smul c v0,
          smul_apply, smul_apply, map_smul,
          RingHom.id_apply] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem riemannMixedKernelBilin_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (p q v0 v1 : TangentSpace I x) :
    riemannMixedKernelBilin (I := I) g₀ g₁ x p q v0 v1 =
      g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x v0 p q) v1 := by
  rw [riemannMixedKernelBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

def riemannMixedSummandFib (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (p q : TangentSpace I x) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace 2 I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        (Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q]) •
          Tensor0SSpace.ofModel (I := I) (x := x)
            (biForm₂ToModel E
              (tangentBilinearFormToModel (I := I) x
                (riemannMixedKernelBilin (I := I) g₀ g₁ x p q)))
      map_add' := fun D D' => by
        rw [Tensor0SSpace.toModel_add, add_apply, add_smul]
      map_smul' := fun c D => by
        rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_smul] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem riemannMixedSummandFib_toModel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (p q : TangentSpace I x) (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (riemannMixedSummandFib (I := I) g₀ g₁ x p q D) v =
      (Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]) *
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)) p q)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) := by
  rw [riemannMixedSummandFib, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Tensor0SSpace.toModel_smul, smul_apply,
    Tensor0SSpace.toModel_ofModel, biForm₂ToModel_apply,
    tangentBilinearFormToModel_apply, smul_eq_mul, riemannMixedKernelBilin_apply]

def riemannMixedBiContrFibFixedFrame (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  (2 : ℝ) • ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    riemannMixedSummandFib (I := I) g₀ g₁ x (B a x) (B b x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannMixedBiContrFibFixedFrame_toModel (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁ B x D) v =
      2 * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (B a x) (B b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (B a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (B b x)] := by
  classical
  rw [riemannMixedBiContrFibFixedFrame, smul_apply,
    Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  congr 1
  rw [sum_apply, ← Tensor0SSpace.toModelL_apply, map_sum,
    sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_apply, Tensor0SSpace.toModelL_apply, ← Tensor0SSpace.toModelL_apply,
    map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Tensor0SSpace.toModelL_apply, riemannMixedSummandFib_toModel]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem riemannMixedKernelBilin_homSection_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M)
    {p q : Π b : M, TangentSpace I b}
    (hp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% p))
    (hq : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% q)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        x (riemannMixedKernelBilin (I := I) g₀ g₁ x (p x) (q x))) := by
  classical
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (φ := fun x : M => riemannMixedKernelBilin (I := I) g₀ g₁ x (p x) (q x))
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun _ : M => ℝ)
    (φ := fun x : M => riemannMixedKernelBilin (I := I) g₀ g₁ x (p x) (q x) (Y x))
  intro W
  have h_scalar := Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannLoweredScalar_global (I := I) g₀ g₁ Y.contMDiff W.contMDiff hp hq
  intro x
  rw [contMDiffAt_section_iff]
  refine (h_scalar.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with y
  change riemannMixedKernelBilin (I := I) g₀ g₁ y (p y) (q y) (Y y) (W y) =
    (trivializationAt ℝ (Bundle.Trivial M ℝ) x ⟨y, _⟩).2
  rw [riemannMixedKernelBilin_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem riemannMixedBiContrFibFixedFrame_apply_section_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i)))
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁ B x (Y x))) := by
  classical
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) x
          (riemannMixedSummandFib (I := I) g₀ g₁ x (B a x) (B b x) (Y x))) := by
    intro a b
    have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Tensor0SSpace.toModel (Y x) ![(B a x : E), (B b x : E)]) := by
      have h := Multilinear.Bundle.contMDiff_section_apply (n := 2)
        (fun b => Y b) Y.contMDiff
        (![fun z => B a z, fun z => B b z])
        (by
          intro i
          fin_cases i
          · exact hB a
          · exact hB b)
      refine h.congr ?_
      intro x
      congr 1
      funext i
      fin_cases i <;> rfl
    have hbilin := Tensor.CovGrad.RicciDeTurck.SectionDifference.contMDiff_bilinSection_of_homSection (I := I)
      (fun x => riemannMixedKernelBilin (I := I) g₀ g₁ x (B a x) (B b x))
      (riemannMixedKernelBilin_homSection_contMDiff (I := I) g₀ g₁ (hB a) (hB b))
    have hsmul := ContMDiff.smul_section (f := fun x => Tensor0SSpace.toModel (Y x)
        ![(B a x : E), (B b x : E)])
      (s := fun x => Tensor0SSpace.ofModel (I := I) (x := x)
        (biForm₂ToModel (TangentSpace I x)
          (riemannMixedKernelBilin (I := I) g₀ g₁ x (B a x) (B b x))))
      hscalar hbilin
    refine hsmul.congr ?_
    intro x
    rfl
  set S : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯ :=
    fun a b =>
      { toFun := fun x : M => riemannMixedSummandFib (I := I) g₀ g₁ x (B a x) (B b x) (Y x)
        contMDiff_toFun := hsummand a b } with hS_def
  set Stot : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯ :=
    (2 : ℝ) • ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), S a b
    with hStot_def
  have hStot := Stot.contMDiff
  refine hStot.congr ?_
  intro x
  refine congrArg (TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x) ?_
  rw [riemannMixedBiContrFibFixedFrame, hStot_def, ContMDiffSection.coe_smul, Pi.smul_apply]
  have hcoeOuter : ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), S a b :
      Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
        Π z : M, Tensor0SSpace 2 I z) =
      ∑ a : Fin (Module.finrank ℝ E),
        ((∑ b : Fin (Module.finrank ℝ E), S a b :
          Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
          Π z : M, Tensor0SSpace 2 I z) :=
    map_sum (ContMDiffSection.coeAddHom I (Tensor0SModel 2 ℝ E) ∞
      (fun z : M => Tensor0SSpace 2 I z))
      (fun a => ∑ b : Fin (Module.finrank ℝ E), S a b) Finset.univ
  have hcoeInner : ∀ a : Fin (Module.finrank ℝ E),
      ((∑ b : Fin (Module.finrank ℝ E), S a b :
        Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
        Π z : M, Tensor0SSpace 2 I z) =
      ∑ b : Fin (Module.finrank ℝ E), ((S a b : Π z : M, Tensor0SSpace 2 I z)) := fun a =>
    map_sum (ContMDiffSection.coeAddHom I (Tensor0SModel 2 ℝ E) ∞
      (fun z : M => Tensor0SSpace 2 I z)) (fun b => S a b) Finset.univ
  have hsum : ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), S a b :
      Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
        Π z : M, Tensor0SSpace 2 I z) x =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (S a b : Π z : M, Tensor0SSpace 2 I z) x := by
    rw [hcoeOuter, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hcoeInner a, Finset.sum_apply]
  rw [hsum, smul_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem riemannMixedBiContrFibFixedFrame_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁ B x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun z : M => Tensor0SSpace 2 I z)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun z : M => Tensor0SSpace 2 I z)
    (φ := fun x : M => riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁ B x)
  intro Y
  exact riemannMixedBiContrFibFixedFrame_apply_section_contMDiff (I := I) g₀ g₁ B hB Y

def frameRiemannMixedKernel (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v0 v1 : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (g₀.inner x).flip v1 |>.comp
        ((riemannOp (leviCivitaConnection (I := I) g₁) x v0 p))
      map_add' := fun p p' => by
        ext q
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          (riemannOp (leviCivitaConnection (I := I) g₁) x v0).map_add p p', map_add]
      map_smul' := fun c p => by
        ext q
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          RingHom.id_apply, (riemannOp (leviCivitaConnection (I := I) g₁) x v0).map_smul c p, map_smul] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem frameRiemannMixedKernel_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (v0 v1 p q : TangentSpace I x) :
    frameRiemannMixedKernel (I := I) g₀ g₁ x v0 v1 p q =
      g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x v0 p q) v1 := by
  rw [frameRiemannMixedKernel, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

def riemannMixedBiContrFib (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁ (smoothOrthoFrame (I := I) g₀ x) x

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannMixedBiContrFib_eq_fixedFrame_on_neighborhood (g₀ g₁ : SmoothRiemannianMetric I M)
    (x₀ : M) {y : M} (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x₀) :
    riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ y =
      riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁ (smoothOrthoFrame (I := I) g₀ x₀) y := by
  classical
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [riemannMixedBiContrFib, riemannMixedBiContrFibFixedFrame_toModel,
    riemannMixedBiContrFibFixedFrame_toModel]
  apply congrArg (fun z : ℝ => 2 * z)
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let vt : Fin 2 → TangentSpace I y :=
    fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm (v i)
  let Dd : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (biForm₂ToModel (TangentSpace I y)).symm
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 y D)
  have hrewrite : ∀ (Bf : Fin (Module.finrank ℝ E) → TangentSpace I y),
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        g₀.inner y (riemannOp (leviCivitaConnection (I := I) g₁) y (vt 0) (Bf a) (Bf b)) (vt 1) *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) y (Bf a),
              tangentSpaceModelContinuousLinearEquiv (I := I) y (Bf b)] =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        frameRiemannMixedKernel (I := I) g₀ g₁ y (vt 0) (vt 1) (Bf a) (Bf b) *
          Dd (Bf a) (Bf b) := by
    intro Bf
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [frameRiemannMixedKernel_apply (I := I) g₀ g₁ y (vt 0) (vt 1) (Bf a) (Bf b)]
    dsimp only [Dd]
    rw [biForm₂ToModel_symm_apply]
    rfl
  rw [hrewrite (fun a => smoothOrthoFrame (I := I) g₀ y a y),
    hrewrite (fun a => smoothOrthoFrame (I := I) g₀ x₀ a y)]
  exact metric_doubleOrthonormalContraction_independent (I := I) g₀ y
    (frameRiemannMixedKernel (I := I) g₀ g₁ y (vt 0) (vt 1))
    Dd
    (fun a => smoothOrthoFrame (I := I) g₀ y a y)
    (fun a => smoothOrthoFrame (I := I) g₀ x₀ a y)
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g₀ y i j)
    (fun i j => smoothOrthoFrame_orthonormal (I := I) g₀ x₀ hy i j)

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem riemannMixedBiContrFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x))) := by
  classical
  intro x₀
  have h_fixed : ContMDiffAt I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (riemannMixedBiContrFibFixedFrame (I := I) g₀ g₁
          (smoothOrthoFrame (I := I) g₀ x₀) x))) x₀ :=
    riemannMixedBiContrFibFixedFrame_contMDiff (I := I) g₀ g₁ (smoothOrthoFrame (I := I) g₀ x₀)
      (fun i => smoothOrthoFrame_smooth (I := I) g₀ x₀ i) x₀
  refine h_fixed.congr_of_eventuallyEq ?_
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀] with y hy
  exact congrArg (TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
    (E := fun z : M => TensorRSSpace 2 2 I z) y)
    (congrArg TensorRSSpace.ofCLM
      (riemannMixedBiContrFib_eq_fixedFrame_on_neighborhood (I := I) g₀ g₁ x₀ hy))

def ricciOrderZeroRiemannMixedCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x))
      contMDiff_toFun := riemannMixedBiContrFib_contMDiff (I := I) (M := M) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ricciOrderZeroRiemannMixedCoeff_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (riemannMixedBiContrFib (I := I) (M := M) g₀ g₁ x)) := rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ricciOrderZeroRiemannMixedCoeff_self (g₀ : SmoothRiemannianMetric I M) :
    ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₀ =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [show ((ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₀).toSection x) D =
      riemannMixedBiContrFib (I := I) (M := M) g₀ g₀ x D from rfl]
  rw [show ((Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀).toSection x) D =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) g₀ x D from rfl]
  rw [riemannMixedBiContrFib, Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib, riemannMixedBiContrFibFixedFrame_toModel,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFibFixedFrame_toModel]

end RiemannMixedBiContr

end Spectral
end Analysis
end DifferentialGeometry

end

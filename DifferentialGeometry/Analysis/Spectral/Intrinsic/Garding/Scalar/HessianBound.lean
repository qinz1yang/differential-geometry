module

public import DifferentialGeometry.Analysis.Elliptic.ScalarHessGraph
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.RankZeroRealization
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.RankZeroInner
public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
private theorem rawLap_repr_delta
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) (x : M) :
    rawTensorConnLap (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection x =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toTensorRSSpace
        ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x)) := by
  rw [rawLap_repr_scalar (I := I) (M := M) g v hv x]
  rw [laplacian_levi_eq (I := I) g
    (reprScalar0_smooth (I := I) (M := M) v hv) x]

omit [BoundarylessManifold I M] in
theorem lap_energy_eq
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv)‖ ^ 2 := by
  let S : SmoothCcTensor g 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let L : SmoothCcTensor g 0 0 :=
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S
  change _ = ‖L‖ ^ 2
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun (I := I) (M := M) g 0 0 L]
  unfold Integration.L2.Pairing.tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [L, SmoothCcTensor.toFun_apply,
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply]
  rw [show rawTensorConnLap (I := I) g 0 0
      (fun y : M => S.toSection y) x =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toTensorRSSpace
          ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
            (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x)) by
      simpa only [S] using rawLap_repr_delta (I := I) (M := M) g v hv x]
  rw [inner_toRS0_scalar (I := I) (M := M) g x]
  ring

omit [BoundarylessManifold I M] in
private theorem repr_lap_inner
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 0
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0
          (tensorHsSmoothRepr (I := I) (M := M) v hv)).toFun
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toFun =
      ∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) *
        reprScalar0 (I := I) (M := M) v hv x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold Integration.L2.Pairing.tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply,
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply]
  rw [rawLap_repr_delta (I := I) (M := M) g v hv x]
  have hrepr_x :
      (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection x =
        (Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) v hv)
          (reprScalar0_smooth (I := I) (M := M) v hv)).toTensorRSField ∞ x := by
    exact congrArg (fun T => T x)
      (repr_eq_lift (I := I) (M := M) v hv).symm
  rw [hrepr_x]
  rw [Tensor0SField.toRS0_eq]
  rw [inner_toRS0_zero (I := I) (M := M) g x]
  have hlap : DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x)) =
      ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x := by
    exact (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).apply_symm_apply _
  have hrepr : DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      (Tensor0SField.fromScalarField ∞
        (reprScalar0 (I := I) (M := M) v hv)
        (reprScalar0_smooth (I := I) (M := M) v hv) x) =
      reprScalar0 (I := I) (M := M) v hv x := by
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (Tensor0SField.fromScalarField ∞
        (reprScalar0 (I := I) (M := M) v hv)
        (reprScalar0_smooth (I := I) (M := M) v hv) x) Fin.elim0 = _
    exact Tensor0SField.fromScalarField_apply ∞
      (reprScalar0 (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv) x Fin.elim0
  rw [hlap, hrepr]

omit [BoundarylessManifold I M] in
theorem grad_energy_eq
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ‖CovariantGradient.covGrad (I := I) (M := M) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv)‖ ^ 2 := by
  let S : SmoothCcTensor g 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let L : SmoothCcTensor g 0 0 :=
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S
  have hscalar :
      ∫ x, normGradSqFun (I := I) g
          (reprScalar0 (I := I) (M := M) v hv) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, reprScalar0 (I := I) (M := M) v hv x *
          ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have h := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      (I := I) g
      (reprScalar0_smooth (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv)
      (HasCompactSupport.of_compactSpace _)
    change ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, reprScalar0 (I := I) (M := M) v hv x *
        ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) at h
    exact h
  have htensor :
      ‖CovariantGradient.covGrad (I := I) (M := M) g 0 0 S‖ ^ 2 =
        -Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 0 L.toFun S.toFun := by
    rw [SmoothCcTensor.norm_def,
      tensorL2Norm_sq_toFun (I := I) (M := M) g 0 1
        (CovariantGradient.covGrad (I := I) (M := M) g 0 0 S)]
    simpa only [L] using
      (tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner_covariantTensor
        (I := I) (M := M) g 0 S)
  calc
    ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, reprScalar0 (I := I) (M := M) v hv x *
          ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hscalar
    _ = -∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) *
          reprScalar0 (I := I) (M := M) v hv x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      congr 1
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun x => mul_comm _ _)
    _ = -Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 0 L.toFun S.toFun := by
      rw [← repr_lap_inner (I := I) (M := M) g v hv]
    _ = ‖CovariantGradient.covGrad (I := I) (M := M) g 0 0 S‖ ^ 2 := htensor.symm

omit [BoundarylessManifold I M] in
theorem lap_energy_le
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖ ^ 2 := by
  rw [lap_energy_eq (I := I) (M := M) g v hv]
  have hL := rawLap_repr_norm (I := I) (M := M) g v hv
  rw [SmoothCcTensor.norm_toL2] at hL
  nlinarith [norm_nonneg
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0
      (tensorHsSmoothRepr (I := I) (M := M) v hv)), norm_nonneg v]

omit [BoundarylessManifold I M] in
theorem grad_energy_le
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, normGradSqFun (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖ ^ 2 := by
  rw [grad_energy_eq (I := I) (M := M) g v hv]
  have hG := grad_repr_norm (I := I) (M := M) g v hv
  rw [SmoothCcTensor.norm_toL2] at hG
  nlinarith [norm_nonneg
    (CovariantGradient.covGrad (I := I) (M := M) g 0 0
      (tensorHsSmoothRepr (I := I) (M := M) v hv)), norm_nonneg v]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem du_normSq
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1 (duSec (I := I) f hf x) =
      normGradSqFun (I := I) g f x := by
  rw [duSec_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_inner,
    inner0S_differential1FormFun_pair_eq_grad_inner]
  rfl

omit [BoundarylessManifold I M] in
theorem du_energy_le
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ∫ x, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 1
        (duSec (I := I)
          (reprScalar0 (I := I) (M := M) v hv)
          (reprScalar0_smooth (I := I) (M := M) v hv) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤ ‖v‖ ^ 2 := by
  simpa only [du_normSq] using grad_energy_le (I := I) (M := M) g v hv

theorem hess_energy_le
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        ∫ x, chartHessFrobeniusSq (I := I) g
            (reprScalar0 (I := I) (M := M) v hv) x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
          C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hgraph⟩ :=
    DifferentialGeometry.Analysis.Elliptic.scalar_hess_graph
      (I := I) (M := M) g
  refine ⟨1 + C, by linarith, ?_⟩
  intro v hv
  have hgraph' := hgraph
    (f := reprScalar0 (I := I) (M := M) v hv)
    (reprScalar0_smooth (I := I) (M := M) v hv)
  have hlap := lap_energy_le (I := I) (M := M) g v hv
  have hgrad := grad_energy_le (I := I) (M := M) g v hv
  calc
    ∫ x, chartHessFrobeniusSq (I := I) g
        (reprScalar0 (I := I) (M := M) v hv) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        (∫ x, (ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v hv)⟩ x) ^ 2
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
          C * ∫ x, normGradSqFun (I := I) g
            (reprScalar0 (I := I) (M := M) v hv) x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hgraph'
    _ ≤ ‖v‖ ^ 2 + C * ‖v‖ ^ 2 :=
      add_le_add hlap (mul_le_mul_of_nonneg_left hgrad hC)
    _ = (1 + C) * ‖v‖ ^ 2 := by ring

theorem hessSec_energy_le
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
        (hv : (Function.support v.coeff).Finite),
        ∫ x, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2
            (leviHessSec (I := I) g
              (reprScalar0 (I := I) (M := M) v hv)
              (reprScalar0_smooth (I := I) (M := M) v hv) x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
          C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hess⟩ := hess_energy_le (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro v hv
  simpa only [hessSec_normSq] using hess v hv

end Spectral
end Analysis
end DifferentialGeometry

end

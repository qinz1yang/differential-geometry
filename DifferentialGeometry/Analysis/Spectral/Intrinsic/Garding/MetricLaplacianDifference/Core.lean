module

public import Mathlib.Analysis.Normed.Operator.Extend
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.LinearMap
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Retag
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.FiniteSpectralRepresentation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Submodule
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
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev ScalarH2Core (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs.finiteSupportSubmodule
    (I := I) (M := M) (g := g) (r := 0) (s := 0) 2

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem toRS0_sub {x : M} (A B : Tensor0SSpace 0 I x) :
    Tensor0SSpace.toTensorRSSpace (A - B) =
      Tensor0SSpace.toTensorRSSpace A - Tensor0SSpace.toTensorRSSpace B := by
  apply ContinuousLinearMap.ext
  intro c
  change (Coordinates.tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • (A - B) =
    (Coordinates.tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • A -
      (Coordinates.tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x) c • B
  exact smul_sub _ _ _

noncomputable def lapDiffSec
    (g h : SmoothRiemannianMetric I M) :
    ScalarH2Core (I := I) (M := M) g →ₗ[Real] SmoothCcTensor g 0 0 :=
  ((SmoothCcTensor.retagEquiv h g 0 0).toLinearMap.comp
      ((rawConnLapLin (I := I) h 0 0).comp
        ((SmoothCcTensor.retagEquiv g h 0 0).toLinearMap.comp
          (finiteReprLin (I := I) (M := M) g 0 0 2)))) -
    (rawConnLapLin (I := I) g 0 0).comp
      (finiteReprLin (I := I) (M := M) g 0 0 2)

omit [BoundarylessManifold I M] in
theorem lapDiffSec_apply
    (g h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) g) (x : M) :
    (lapDiffSec (I := I) (M := M) g h v).toSection x =
      Tensor0SSpace.toTensorRSSpace
        ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x)) := by
  simp only [lapDiffSec, LinearMap.sub_apply, LinearMap.comp_apply,
    finiteReprLin_apply, rawConnLapLin_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  change rawTensorConnLap (I := I) h 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x -
      rawTensorConnLap (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v.1 v.2).toSection x = _
  rw [← repr_eq_lift (I := I) (M := M) v.1 v.2]
  rw [rawLap_scalar (I := I) (M := M) h
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x,
    rawLap_scalar (I := I) (M := M) g
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x]
  rw [laplacian_levi_eq (I := I) h
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x,
    laplacian_levi_eq (I := I) g
      (reprScalar0_smooth (I := I) (M := M) v.1 v.2) x]
  rw [← toRS0_sub]
  rw [map_sub]

noncomputable def lapDiffCore
    (g h : SmoothRiemannianMetric I M) :
    ScalarH2Core (I := I) (M := M) g →ₗ[Real] Integration.L2.Hilbert.TensorL2 0 0 g :=
  (SmoothCcTensor.toL2 (g := g) (r := 0) (s := 0)).toLinearMap.comp
    (lapDiffSec (I := I) (M := M) g h)

omit [BoundarylessManifold I M] in
theorem lapDiffCore_pair
    (q h : SmoothRiemannianMetric I M)
    (v w : ScalarH2Core (I := I) (M := M) q) :
    inner Real (lapDiffCore (I := I) (M := M) q h v)
        (SmoothCcTensor.toL2
          (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)) =
      ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x) *
          reprScalar0 (I := I) (M := M) w.1 w.2 x
        ∂(riemannianVolumeMeasure (I := I) (M := M) q) := by
  change inner Real
      (SmoothCcTensor.toL2 (lapDiffSec (I := I) (M := M) q h v))
      (SmoothCcTensor.toL2
        (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2)) = _
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_def]
  unfold Integration.L2.Pairing.tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply]
  rw [lapDiffSec_apply (I := I) (M := M) q h v x]
  have hrepr_x :
      (tensorHsSmoothRepr (I := I) (M := M) w.1 w.2).toSection x =
        (Coordinates.Field.Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) w.1 w.2)
          (reprScalar0_smooth (I := I) (M := M) w.1 w.2)).toTensorRSField ∞ x := by
    exact congrArg (fun T => T x)
      (repr_eq_lift (I := I) (M := M) w.1 w.2).symm
  rw [hrepr_x, Coordinates.Field.Tensor0SField.toRS0_eq,
    inner_toRS0_zero (I := I) (M := M) q x]
  have hlap :
      (Coordinates.tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x)
        ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x)) =
        ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
          ΔG (I := I) q ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x := by
    change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hrepr :
      (Coordinates.tensor0SSpaceEvalScalar (𝕜 := Real) (I := I) (M := M) x)
        (Coordinates.Field.Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) w.1 w.2)
          (reprScalar0_smooth (I := I) (M := M) w.1 w.2) x) =
        reprScalar0 (I := I) (M := M) w.1 w.2 x := by
    rw [Tensor0SSpace.evalScalar_apply]
    change Tensor0SSpace.toModel
      (Coordinates.Field.Tensor0SField.fromScalarField ∞
        (reprScalar0 (I := I) (M := M) w.1 w.2)
        (reprScalar0_smooth (I := I) (M := M) w.1 w.2) x) Fin.elim0 = _
    exact Coordinates.Field.Tensor0SField.fromScalarField_apply ∞
      (reprScalar0 (I := I) (M := M) w.1 w.2)
      (reprScalar0_smooth (I := I) (M := M) w.1 w.2) x Fin.elim0
  rw [hlap, hrepr]

omit [BoundarylessManifold I M] in
theorem lapDiffCore_sq
    (g h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) g) :
    ‖lapDiffCore (I := I) (M := M) g h v‖ ^ 2 =
      ∫ x, (ΔG (I := I) h ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x -
            ΔG (I := I) g ⟨_, (reprScalar0_smooth (I := I) (M := M) v.1 v.2)⟩ x) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  change ‖SmoothCcTensor.toL2
      (lapDiffSec (I := I) (M := M) g h v)‖ ^ 2 = _
  rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun (I := I) (M := M) g 0 0
      (lapDiffSec (I := I) (M := M) g h v)]
  unfold Integration.L2.Pairing.tensorL2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [SmoothCcTensor.toFun_apply]
  rw [lapDiffSec_apply (I := I) (M := M) g h v x]
  rw [inner_toRS0_scalar (I := I) (M := M) g x]
  ring

theorem lapDiffCore_norm
    (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M)
        (v : ScalarH2Core (I := I) (M := M) g),
        (Module.finrank Real E : Real) *
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
              (I := I) Set.univ 1 h g g <= (1 / 2 : Real) →
          ‖lapDiffCore (I := I) (M := M) g h v‖ <=
            Real.sqrt C *
              |DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
                (I := I) Set.univ 1 h g g| * ‖v‖ := by
  obtain ⟨C, hC, henergy⟩ := lapDiff_energy_le (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro h v hsmall
  let rho : Real :=
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g
  have hsq :
      ‖lapDiffCore (I := I) (M := M) g h v‖ ^ 2 <=
        C * rho ^ 2 * ‖v‖ ^ 2 := by
    rw [lapDiffCore_sq (I := I) (M := M) g h v]
    simpa only [rho, Submodule.norm_coe] using henergy h v.1 v.2 hsmall
  have hrhs :
      (Real.sqrt C * |rho| * ‖v‖) ^ 2 =
        C * rho ^ 2 * ‖v‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, sq_abs]
  have hrhs0 : 0 <= Real.sqrt C * |rho| * ‖v‖ := by positivity
  rw [← hrhs] at hsq
  nlinarith [norm_nonneg
    (lapDiffCore (I := I) (M := M) g h v)]

noncomputable def lapDiffOp
    (g h : SmoothRiemannianMetric I M) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2 →L[Real] Integration.L2.Hilbert.TensorL2 0 0 g :=
  (lapDiffCore (I := I) (M := M) g h).extendOfNorm
    (ScalarH2Core (I := I) (M := M) g).subtype

theorem lapDiffOp_apply_scalarH2Core
    (g h : SmoothRiemannianMetric I M)
    (v : ScalarH2Core (I := I) (M := M) g)
    (hsmall : (Module.finrank Real E : Real) *
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
          (I := I) Set.univ 1 h g g <= (1 / 2 : Real)) :
    lapDiffOp (I := I) (M := M) g h v.1 =
      lapDiffCore (I := I) (M := M) g h v := by
  obtain ⟨C, hC, hbound⟩ := lapDiffCore_norm (I := I) (M := M) g
  let B : Real := Real.sqrt C *
    |DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g|
  have hdense :
      DenseRange (ScalarH2Core (I := I) (M := M) g).subtype :=
    (Tensor.SobolevScale.Embedding.tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := g) (r := 0) (s := 0) (σ := 2)).denseRange_val
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨B, ?_⟩
  intro w
  simpa only [B, Submodule.coe_subtype, Submodule.norm_coe] using hbound h w hsmall

theorem lapDiffOp_norm
    (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 <= C ∧
      ∀ (h : SmoothRiemannianMetric I M),
        (Module.finrank Real E : Real) *
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
              (I := I) Set.univ 1 h g g <= (1 / 2 : Real) →
          ‖lapDiffOp (I := I) (M := M) g h‖ <=
            Real.sqrt C *
              |DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
                (I := I) Set.univ 1 h g g| := by
  obtain ⟨C, hC, hbound⟩ := lapDiffCore_norm (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro h hsmall
  let B : Real := Real.sqrt C *
    |DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn
      (I := I) Set.univ 1 h g g|
  have hB : 0 <= B := by positivity
  have hdense :
      DenseRange (ScalarH2Core (I := I) (M := M) g).subtype :=
    (Tensor.SobolevScale.Embedding.tensorHsFiniteSupportSubmodule_dense
      (I := I) (M := M) (g := g) (r := 0) (s := 0) (σ := 2)).denseRange_val
  apply LinearMap.opNorm_extendOfNorm_le hdense hB
  intro w
  simpa only [B, Submodule.coe_subtype, Submodule.norm_coe] using hbound h w hsmall

end Spectral
end Analysis
end DifferentialGeometry

end

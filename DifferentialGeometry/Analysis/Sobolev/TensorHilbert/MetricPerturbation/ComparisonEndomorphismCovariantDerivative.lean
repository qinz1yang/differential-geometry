module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Perturbation (metricCauchySchwarzBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm)

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma real_le_of_sq_le_mul_self {N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h : N ^ 2 ≤ K * N) : N ≤ K := by
  rcases eq_or_lt_of_le hN with h0 | hpos
  · rw [← h0]; exact hK
  · nlinarith

local instance TensorHilbert.MetricPerturbation.tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def metricComparisonDifferenceEndomorphismField (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
  contMDiff_toFun := metricComparisonDifferenceEndomorphism_contMDiff (I := I) g₀ g₁

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem inverseMetricSharpFib_g0FlatY_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (inverseMetricSharpFib (I := I) g₁ b (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (Y b)))) := by
  have hsharpY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (DifferentialGeometry.Geometry.Metric.metricSharp
          (I := I) g₁ b ((g₀.inner b (Y b)).toLinearMap))) := by
    apply metricSharp_contMDiff_total (I := I) g₁
    intro γ j
    exact metricFlat_chartComponent_contMDiffOn (I := I) g₀ Y γ j
  refine hsharpY.congr (fun x => ?_)
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM_eq_metricSharp (I := I) g₀ g₁ x (Y x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem mdiffAtCotangent_cotangentToCLM_g0FlatCLM
    (g₀ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    MDiffAtCotangent (I := I)
      (fun b : M => cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (Y b))) x := by
  have heq : (fun b : M => cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (Y b))) =
      metricFlat (I := I) g₀ (fun b : M => Y b) := by
    funext b
    apply ContinuousLinearMap.ext
    intro w
    rw [metricFlat_apply]
    change cotangentToDual (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (Y b)) w = _
    exact DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₀ b (Y b) w
  rw [heq]
  exact metricFlat_mdiff (I := I) g₀ (Y.contMDiff.mdifferentiableAt (by norm_num))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem endoCov_gInvDiffRaisedField_apply
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    ((Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) x v) (Y x) =
      - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (metricComparisonEndomorphism (I := I) g₀ g₁ x (Y x)) v
      + inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            (-(cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (Y x))).comp
                ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v)).toLinearMap) := by
  classical
  set β : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I b := fun b : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (Y b) with hβdef
  set gradY : TangentSpace I x := (leviCivitaConnection (I := I) g₀).toFun (fun y : M => Y y) x v with hgradY
  have hYmd := Y.mdifferentiableAt (x := x)
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) g₁ y) (β y))) x :=
    ((inverseMetricSharpFib_g0FlatY_contMDiff (I := I) g₀ g₁ Y) x).mdifferentiableAt
      (by norm_num)
  have hβ₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) g₀ y) (β y))) x := by
    have hcong : (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) g₀ y) (β y))) =
        (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (Y y)) := by
      funext y
      rw [hβdef]
      rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) g₀ y (Y y)]
    rw [hcong]
    exact Y.mdifferentiableAt (x := x)
  have hβcot : MDiffAtCotangent (I := I) (fun b : M => cotangentToCLM (I := I) (β b)) x :=
    mdiffAtCotangent_cotangentToCLM_g0FlatCLM (I := I) g₀ Y x
  have hsharpY_mdiff :=
    ((inverseMetricSharpFib_g0FlatY_contMDiff (I := I) g₀ g₁ Y) x).mdifferentiableAt
      (by norm_num)
  have hΛapply : (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ : Π y : M, _) =
      fun y : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ y := rfl
  have hLeibniz := Spectral.Tensor.CovGrad.OperatorField.Calculus.endoCovariantDerivative_apply (I := I) (M := M) g₀
    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) Y x v
  rw [hLeibniz]
  have hΛval : ∀ y : M, (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ y) (Y y) =
      (inverseMetricSharpFib (I := I) g₁ y) (β y) - Y y := by
    intro y
    rw [hβdef]
    change DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ y (Y y) = _
    rw [DifferentialGeometry.Geometry.Metric.metricComparisonDifferenceEndomorphism_apply]
  have hΛx : (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ x) gradY =
      (inverseMetricSharpFib (I := I) g₁ x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x gradY) - gradY := by
    change DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x gradY = _
    rw [DifferentialGeometry.Geometry.Metric.metricComparisonDifferenceEndomorphism_apply]
  have hsplit : (leviCivitaConnection (I := I) g₀)
    (fun y : M => (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ y) (Y y)) x v =
      (leviCivitaConnection (I := I) g₀).toFun (fun y : M => (inverseMetricSharpFib (I := I) g₁ y) (β y)) x v
        - (leviCivitaConnection (I := I) g₀).toFun (fun y : M => Y y) x v := by
    have hfun : (fun y : M => (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ y) (Y y)) =
        (fun y : M => (inverseMetricSharpFib (I := I) g₁ y) (β y)) - (fun y : M => Y y) := by
      funext y
      rw [Pi.sub_apply, hΛval y]
    have hop : (leviCivitaConnection (I := I) g₀).toFun
          (fun y : M => (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁ y) (Y y)) x =
        (leviCivitaConnection (I := I) g₀).toFun
            (fun y : M => (inverseMetricSharpFib (I := I) g₁ y) (β y)) x
          - (leviCivitaConnection (I := I) g₀).toFun (fun y : M => Y y) x := by
      rw [hfun]
      exact cov_toFun_sub (leviCivitaConnection (I := I) g₀) hsharpY_mdiff hYmd
    have hopv := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hop
    simpa using hopv
  rw [hsplit]
  have hcross := covGrad_inverseMetricSharpFib_cross (I := I) g₀ g₁ β hβ hβcot v
  rw [hcross]
  have hT1 : inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b : M => cotangentToCLM (I := I) (β b)) x v)) =
      inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x gradY) := by
    have hB := inverseMetricSharpField_covGrad_eq_zero (I := I) g₀ β hβ₀ v
    have hseceq : (fun b : M => (inverseMetricSharpFib (I := I) g₀ b) (β b)) =
        (fun y : M => Y y) := by
      funext y
      rw [hβdef, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) g₀ y (Y y)]
    rw [hseceq] at hB
    have hflat : DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x gradY =
        dualToCotangent (I := I)
          ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b : M => cotangentToCLM (I := I) (β b)) x v) := by
      rw [hgradY, hB,
        DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₀ x _]
    rw [hflat]
  rw [hT1, hΛx]
  rw [show (inverseMetricSharpFib (I := I) g₁ x) (β x) =
      metricComparisonEndomorphism (I := I) g₀ g₁ x (Y x) from by
    rw [hβdef, metricComparisonEndomorphism_apply]]
  abel

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance TensorHilbert.MetricPerturbation.tensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem sqrt_inner_endoCov_gInvDiffRaisedField_le
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ < 1 / 2) (_hδ0 : 0 ≤ δ)
      (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x
          (((Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) x v) (Y x))
          (((Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) x v) (Y x))) ≤
        C * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x (Y x) (Y x)) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ := connectionDifference_gFibreNorm_le_iteratedCovGrad (I := I) (M := M) g₀
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound Y x v
  have hcoeff : 0 < 1 - δ := by linarith
  set w : TangentSpace I x := Y x with hw_def
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv_def
  set Nw : ℝ := Real.sqrt (g₀.inner x w w) with hNw_def
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNw_nn : 0 ≤ Nw := Real.sqrt_nonneg _
  have hinv_le : 1 / (1 - δ) ≤ 2 := by rw [div_le_iff₀ hcoeff]; linarith
  set EC : TangentSpace I x :=
    ((Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) x v) (Y x) with hEC_def
  set T2 : TangentSpace I x :=
    - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (metricComparisonEndomorphism (I := I) g₀ g₁ x w) v
    with hT2_def
  set T3 : TangentSpace I x :=
    inverseMetricSharpFib (I := I) g₁ x
      (dualToCotangent (I := I)
        (-(cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w)).comp
            ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v)).toLinearMap)
    with hT3_def
  have hEC_eq : EC = T2 + T3 := by
    rw [hEC_def, hT2_def, hT3_def, hw_def]
    exact DifferentialGeometry.Analysis.Sobolev.endoCov_gInvDiffRaisedField_apply (I := I) (M := M) g₀ g₁ Y x v
  have hgir := sqrt_inner_metricComparisonEndomorphism_le (I := I) g₀ g₁
    (ccTensorBilinSymm (I := I) g₀ T) (fun y a b => h y a b)
    (by linarith : δ < 1) hδ0 hbound x w
  rw [← hNw_def] at hgir
  have hT2_bound : Real.sqrt (g₀.inner x T2 T2) ≤ 2 * C₀ * G * Nv * Nw := by
    have hraw := hpw g₁ T h hδ hδ0 hbound x (metricComparisonEndomorphism (I := I) g₀ g₁ x w) v
    rw [← hNv_def] at hraw
    have hT2_sq : g₀.inner x T2 T2 =
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (metricComparisonEndomorphism (I := I) g₀ g₁ x w) v)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (metricComparisonEndomorphism (I := I) g₀ g₁ x w) v) := by
      simp only [hT2_def, map_neg, neg_apply, neg_neg]
    rw [hT2_sq]
    refine hraw.trans ?_
    have hgir' : Real.sqrt (g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x w)
        (metricComparisonEndomorphism (I := I) g₀ g₁ x w)) ≤ 2 * Nw := by
      refine hgir.trans ?_
      exact mul_le_mul_of_nonneg_right hinv_le hNw_nn
    calc C₀ * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
              DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
            Real.sqrt (g₀.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x w)
              (metricComparisonEndomorphism (I := I) g₀ g₁ x w)) * Nv
        ≤ C₀ * G * (2 * Nw) * Nv := by
          rw [← hG_def]
          gcongr
      _ = 2 * C₀ * G * Nv * Nw := by ring
  have hT3_bound : Real.sqrt (g₀.inner x T3 T3) ≤ 2 * C₀ * G * Nv * Nw := by
    set Dfun : TangentSpace I x →L[ℝ] ℝ :=
      (-(cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w)).comp
          ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v)) with hDfun_def
    set p : TangentSpace I x :=
      inverseMetricSharpFib (I := I) g₀ x (dualToCotangent (I := I) Dfun.toLinearMap)
      with hp_def
    have hT3eq : T3 = inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x p) := by
      rw [hT3_def]
      congr 1
      exact (DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) g₀ x
        (dualToCotangent (I := I) Dfun.toLinearMap)).symm
    set Np : ℝ := Real.sqrt (g₀.inner x p p) with hNpdef
    have hNp_nn : 0 ≤ Np := Real.sqrt_nonneg _
    have hpp_nn : 0 ≤ g₀.inner x p p := metric_inner_self_nonneg (I := I) (M := M) g₀ x p
    have hNp_sq : Np ^ 2 = g₀.inner x p p := Real.sq_sqrt hpp_nn
    have hDval : ∀ z : TangentSpace I x, Dfun z =
        - g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) := by
      intro z
      rw [hDfun_def, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
      change - cotangentToDual (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) = _
      rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
    have hpz : ∀ z : TangentSpace I x, g₀.inner x p z = Dfun z := by
      intro z
      rw [hp_def, inverseMetricSharpFib_inner (I := I) g₀ x
        (dualToCotangent (I := I) Dfun.toLinearMap) z]
      rw [cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]
      rfl
    have hpp_val : g₀.inner x p p =
        - g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v) := by
      rw [hpz p, hDval p]
    have hconn_p := hpw g₁ T h hδ hδ0 hbound x p v
    rw [← hNv_def, ← hNpdef] at hconn_p
    have hconnG : Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)) ≤ C₀ * G * Np * Nv := hconn_p
    have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x w
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)
    rw [← hNw_def] at hcs
    have hNp_le : Np ≤ C₀ * G * Nv * Nw := by
      have hpp_le : g₀.inner x p p ≤
          Nw * Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)) := by
        rw [hpp_val]
        calc - g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)
            ≤ |g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)| := neg_le_abs _
          _ ≤ Nw * Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)) := hcs
      have hKnn : 0 ≤ C₀ * G * Nv * Nw :=
        mul_nonneg (mul_nonneg (mul_nonneg hC₀0 hG_nn) hNv_nn) hNw_nn
      have hchain : Nw * Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v)) ≤
          Nw * (C₀ * G * Np * Nv) :=
        mul_le_mul_of_nonneg_left hconnG hNw_nn
      have hpp_le2 : g₀.inner x p p ≤ (C₀ * G * Nv * Nw) * Np := by
        refine hpp_le.trans (hchain.trans ?_)
        exact le_of_eq (by ring)
      exact real_le_of_sq_le_mul_self hNp_nn hKnn (by rw [hNp_sq]; exact hpp_le2)
    have hsharp := norm_inverseMetricSharpFib_g0Flat_le (I := I) g₀ g₁
      (ccTensorBilinSymm (I := I) g₀ T) (fun y a b => h y a b)
      (by linarith : δ < 1) hδ0 hbound x p
    rw [← hNpdef] at hsharp
    rw [hT3eq]
    refine hsharp.trans ?_
    have hstep : (1 / (1 - δ)) * Np ≤ 2 * Np :=
      mul_le_mul_of_nonneg_right hinv_le hNp_nn
    refine hstep.trans ?_
    calc 2 * Np ≤ 2 * (C₀ * G * Nv * Nw) := by linarith
      _ = 2 * C₀ * G * Nv * Nw := by ring
  have htri : Real.sqrt (g₀.inner x EC EC) ≤
      Real.sqrt (g₀.inner x T2 T2) + Real.sqrt (g₀.inner x T3 T3) := by
    rw [hEC_eq]
    exact SmoothRiemannianMetric.gNorm_add_le (I := I) g₀ x T2 T3
  refine htri.trans ?_
  have hsum : Real.sqrt (g₀.inner x T2 T2) + Real.sqrt (g₀.inner x T3 T3) ≤
      (2 * C₀ * G * Nv * Nw) + (2 * C₀ * G * Nv * Nw) := add_le_add hT2_bound hT3_bound
  refine hsum.trans ?_
  exact le_of_eq (by ring)

end InnerProductSpaceModel

end Sobolev
end Analysis
end DifferentialGeometry

end

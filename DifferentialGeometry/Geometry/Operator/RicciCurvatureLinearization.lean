module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.FibreOperators
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.PathLinearization
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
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
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Geometry.Operator




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

section NormedVelocitySecondCovGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def secondCovGradVelocity (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 0 4 where
  toSection :=
    (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection
  hasCompactSupport :=
    (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).hasCompactSupport

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
def unitTensorEval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) : ℝ :=
  TensorField.Tensor0SSpace.eval
    (unitEvalSection (I := I) (M := M) g n W x) v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitEvalSection_eval_eq_unitTensorEval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    TensorField.Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g n W x) v =
      unitTensorEval (I := I) (M := M) g n W x v := rfl


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_add_two (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (S + S') x =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S' x := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_add_two_apply (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → TangentSpace I x) :
    unitTensorEval (I := I) (M := M) g₀ 2 (S + S') x v =
      unitTensorEval (I := I) (M := M) g₀ 2 S x v +
        unitTensorEval (I := I) (M := M) g₀ 2 S' x v := by
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (S + S') x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) = _
  rw [unitModel_add_two, add_apply]
  rfl

end NormedVelocitySecondCovGrad

private lemma zero_mem_metricPerturbationPathDomain' {δ δ' : ℝ} (hδ'_lt : δ' < 1) :
    (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
  change |1 - (0 : ℝ)| * δ' + |(0 : ℝ)| * δ < 1
  rw [sub_zero, abs_one, abs_zero, one_mul, zero_mul, add_zero]
  exact hδ'_lt

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma dualToCotangent_smul_c {x : M} (c : ℝ) (α : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (c • α)
      = c • dualToCotangent (I := I) (x := x) α := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_smul, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma ccTensorBilin_smul_c (g : SmoothRiemannianMetric I M) (c : ℝ)
    (S : SmoothCcTensor g 0 2) (b : M) (p q : TangentSpace I b) :
    Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g (c • S) b p q = c * Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g S b p
      q := by
  rfl

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma iteratedCovGrad_smul_c (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    CovariantGradient.iteratedCovGrad (I := I) g r s j (c • w) = c • CovariantGradient.iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [CovariantGradient.iteratedCovGrad_zero]
  | succ j ih => rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_succ, ih, CovariantGradient.covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_smul_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (c : ℝ) (W : SmoothCcTensor g 0 n) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n (c • W) x =
      c • Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n W x := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_sub_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (S S' : SmoothCcTensor g 0 n) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n (S - S') x =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n S x - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n S' x := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitTensorEval_smul_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (c : ℝ) (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    unitTensorEval (I := I) (M := M) g n (c • W) x v =
      c * unitTensorEval (I := I) (M := M) g n W x v := by
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n (c • W) x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) = _
  rw [unitModel_smul_gen, smul_apply, smul_eq_mul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitTensorEval_sub_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (S S' : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    unitTensorEval (I := I) (M := M) g n (S - S') x v =
      unitTensorEval (I := I) (M := M) g n S x v -
        unitTensorEval (I := I) (M := M) g n S' x v := by
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n (S - S') x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) = _
  rw [unitModel_sub_gen, sub_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitTensorEval_eq_unitModel (g : SmoothRiemannianMetric I M) {n : ℕ}
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    unitTensorEval (I := I) (M := M) g n W x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n W x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := rfl


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def tangentOfModel (x : M) (u : E) : TangentSpace I x :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tangentOfModel_eq (x : M) (u : E) :
    tangentOfModel (I := I) x u = (u : TangentSpace I x) := by
  let uT : TangentSpace I x := u
  change (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u = uT
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (tangentSpaceModelContinuousLinearEquiv_apply (I := I) x uT).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_unitTensorEval_modelArgs (g : SmoothRiemannianMetric I M) {n : ℕ}
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g n W x v =
      unitTensorEval (I := I) (M := M) g n W x
        (fun i => tangentOfModel (I := I) x (v i)) := by
  rw [unitTensorEval_eq_unitModel]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_three_apply_tangent (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 3) (x : M) (a b c : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3 W x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
      unitTensorEval (I := I) (M := M) g 3 W x ![a, b, c] := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma koszulPair_eq_smul_dual_linearizedKoszul
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (Zf Yf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0)
        Zf Yf b =
      ((0 : ℝ) - s) • dualToCotangent (I := I)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Yf b) (Zf b)) := by
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs)
  have h0mem : (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    zero_mem_metricPerturbationPathDomain' hδ'_lt
  have hcd := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    (s₀ := s) (s := 0) hsmem h0mem b (Yf b) (Zf b)
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec, hcd]
  have hlm : ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0).inner b
      (((0 : ℝ) - s) •
        DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) b
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Yf b) (Zf b)))).toLinearMap =
      ((0 : ℝ) - s) •
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Yf b) (Zf b)) := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.smul_apply]
    change ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0).inner b
      (((0 : ℝ) - s) • DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) b _)) z = _
    rw [map_smul, smul_apply,
      DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  rw [hlm, dualToCotangent_smul_c]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitEval_bilin_eq (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (y : M) (m : Fin 2 → TangentSpace I y) :
    (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
        (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
          S.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) m =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g S y (m 0) (m 1) := by
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply]
  rw [show Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g S y ![m 0, m 1] =
      TensorField.Tensor0SSpace.toModel
        (TensorField.Mixed.ccTensorMultilinear (I := I) g S y : TensorField.Tensor0SSpace 2 I y)
        ![m 0, m 1] from rfl]
  conv_lhs => rw [hm]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma velocity_unitEval_domDomCongr_swap
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) :
    (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
          (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  apply TensorField.tensor0SSpace_ext 2 y
  intro m
  change TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I y →L[ℝ]
          TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) m =
    TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I y →L[ℝ]
          TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
      (fun i => m ((Equiv.swap (0 : Fin 2) 1) i))
  have hswapargs : TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
      (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 1) (m 0) := by
    change (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
      (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 1) (m 0)
    have hswapvec : (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) = ![m 1, m 0] := by
      funext i
      fin_cases i <;> simp
    rw [hswapvec, unitEval_bilin_eq (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y]
    simp
  have hargs : TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) m =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 0) (m 1) := by
    change (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
      (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) m = _
    rw [unitEval_bilin_eq (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y]
  rw [hargs, hswapargs]
  rw [show Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 0) (m 1) =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y (m 0) (m 1) from rfl]
  rw [show Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 1) (m 0) =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y (m 1) (m 0) from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm, Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm,
    ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
  ring

section NormedUnitEvaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitEval_tensorSectionMDiffAt (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) :
    TensorSectionMDiffAt (I := I) n
      (fun y : M =>
        (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace n I y from
          W.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x := by
  have hsm := ContMDiff.clm_bundle_apply (b := id) W.toSection.contMDiff
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff
  exact ((hsm x).mdifferentiableAt (by simp))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma unitModel_covGrad_eval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin (n + 1) → TangentSpace I x) :
    unitTensorEval (I := I) (M := M) g (n + 1) (CovariantGradient.covGrad (I := I) (M := M) g 0 n W) x v =
      TensorField.Tensor0SSpace.eval
        (show TensorField.Tensor0SSpace n I x from
          TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g)
            (fun y : M =>
              (show TensorField.Tensor0SSpace 0 I y →L[ℝ]
                  TensorField.Tensor0SSpace n I y from
                W.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (v 0))
        (Matrix.vecTail v) := by
  change TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I x →L[ℝ]
          TensorField.Tensor0SSpace (n + 1) I x from
        (CovariantGradient.covGrad (I := I) (M := M) g 0 n W).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v = _
  rw [CovariantGradient.covGrad_toSection_apply_natural (I := I) (M := M) g 0 n W x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) v]
  congr 1
  rw [CovariantGradient.tensorCovDerivAt_def]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [TensorNabla.TensorRS.tensorRSCovariantDerivative_apply (I := I) (M := M) 0 n
    (leviCivitaConnection (I := I) g) W.toSection (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)) x (v 0)]
  rw [show (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) x (v 0)) = 0 from
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (leviCivitaConnection (I := I) g) x (v 0)]
  rw [map_zero, sub_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma inverseMetricSharpFib_dualToCotangent (g : SmoothRiemannianMetric I M)
    (x : M) (φ : Module.Dual ℝ (TangentSpace I x)) :
    inverseMetricSharpFib (I := I) g x (dualToCotangent (I := I) φ) =
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g x φ := by
  rw [inverseMetricSharpFib_apply, cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
private lemma cotangentToCLM_smul_c {x : M} (c : ℝ) (β : TensorField.Tensor0SSpace 1 I x) :
    cotangentToCLM (I := I) (c • β) = c • cotangentToCLM (I := I) β := by
  apply ContinuousLinearMap.ext
  intro w
  rw [smul_apply]
  rw [show (cotangentToCLM (I := I) (c • β)) w = cotangentToDual (I := I) (c • β) w from rfl]
  rw [show (cotangentToCLM (I := I) β) w = cotangentToDual (I := I) β w from rfl]
  rw [cotangentToDual_apply, cotangentToDual_apply]
  rfl

end NormedUnitEvaluation

section NormedToModelApply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma toModel_apply_tangent {n : ℕ} (x : M)
    (D : TensorField.Tensor0SSpace n I x) (m : Fin n → TangentSpace I x) :
    TensorField.Tensor0SSpace.toModel D m =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin n => TangentSpace I x) ℝ from D) m := rfl

end NormedToModelApply

omit [SigmaCompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem cotangentCov_linearizedKoszul_eval
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    ((cotangentCov (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))).toFun
        (fun b : M => cotangentToCLM (I := I)
          (dualToCotangent (I := I)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Y b) (Z b)))) x (X x)) ζ =
      (1 / 2 : ℝ) *
          (unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Z x, Y x, ζ]
            + unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
                (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Y x, Z x, ζ]
            - unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
                (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
              (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
              ![(leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                  (fun b => Z b) x (X x), Y x, ζ]
            + unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![Z x, (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Y b) x (X x), ζ]
            + unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![(leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Y b) x (X x), Z x, ζ]
            + unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![Y x, (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Z b) x (X x), ζ]
            - unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![ζ, (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Z b) x (X x), Y x]
            - unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![ζ, Z x, (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Y b) x (X x)]) := by
  classical
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs)
  have h0mem : (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    zero_mem_metricPerturbationPathDomain' hδ'_lt
  have hsne : (0 : ℝ) - s ≠ 0 := by
    have h0 : (0 : ℝ) - s < 0 := by linarith [hs.1]
    exact ne_of_lt h0
  have hbil : ∀ (b : M) (u w : TangentSpace I b),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (((0 : ℝ) - s) • Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b u w =
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0).inner b u w -
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner b u w := by
    intro b u w
    rw [ccTensorBilin_smul_c,
      Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc_bilin (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' s b u w]
    have haff := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.metricPerturbationPath_inner_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      (s₀ := s) (s := 0) hsmem h0mem b u w
    linarith [haff]
  have h996 := Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0)
    (((0 : ℝ) - s) • Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) hbil X Y Z x ζ
  rw [cotangentToDual_dualToCotangent] at h996
  have hθ₀ : (fun b : M => cotangentToCLM (I := I)
        (dualToCotangent (I := I)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Y b) (Z b)))) =
      ((0 : ℝ) - s)⁻¹ • (fun b : M => cotangentToCLM (I := I)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) Z Y b)) := by
    funext b
    rw [Pi.smul_apply,
      koszulPair_eq_smul_dual_linearizedKoszul (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs Z Y b,
      cotangentToCLM_smul_c, smul_smul, inv_mul_cancel₀ hsne, one_smul]
  have hsc := (cotangentCov
      (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ'
        s))).isCovariantDerivativeOnUniv.smul_const
    (σ := fun b : M => cotangentToCLM (I := I)
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) Z Y b))
    (x := x) (((0 : ℝ) - s)⁻¹)
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) Z Y x)
    (Set.mem_univ x)
  rw [ContinuousLinearMap.coe_coe] at h996
  rw [hθ₀, hsc, smul_apply, smul_apply, smul_eq_mul]
  rw [h996]
  simp_rw [unitEvalSection_eval_eq_unitTensorEval]
  simp_rw [iteratedCovGrad_smul_c, CovariantGradient.covGrad_smul, unitTensorEval_smul_gen]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma velocity_covGrad_swap12
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (a b c : TangentSpace I x) :
    unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, c] =
      unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, c, b] := by
  rw [unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x ![a, b, c],
    (unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x ![a, c, b])]
  simp only [Matrix.cons_val_zero, Matrix.tail_cons]
  have hnat := Tensor.CovGrad.Permutation.tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 1
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (Equiv.swap (0 : Fin 2) 1)
    (fun y : M =>
      (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
    (fun y : M =>
      (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 2 I y from
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
    x a
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x)
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x)
    (fun y => velocity_unitEval_domDomCongr_swap (I := I) g₀ T T' hδ hδ' s y)
  have happ := congrArg
    (fun T : TensorField.Tensor0SSpace 2 I x =>
      TensorField.Tensor0SSpace.eval T ![b, c]) hnat
  have happ' : TensorField.Tensor0SSpace.eval
      (show TensorField.Tensor0SSpace 2 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show TensorField.Tensor0SSpace 0 I y →L[ℝ]
                TensorField.Tensor0SSpace 2 I y from
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x a) ![b, c] =
    TensorField.Tensor0SSpace.eval
      (show TensorField.Tensor0SSpace 2 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show TensorField.Tensor0SSpace 0 I y →L[ℝ]
                TensorField.Tensor0SSpace 2 I y from
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x a)
      (fun i => (![b, c] : Fin 2 → TangentSpace I x) ((Equiv.swap (0 : Fin 2) 1) i)) := by
    exact happ
  have hvec : (fun i => (![b, c] : Fin 2 → TangentSpace I x) ((Equiv.swap (0 : Fin 2) 1) i)) =
      ![c, b] := by
    funext i
    fin_cases i <;> simp
  rw [hvec] at happ'
  exact happ'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma velocity_covGrad_unitEval_domDomCongr_swap12
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) :
    (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 3 I y from
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 3) 2)
        (show ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace I y) ℝ from
          (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 3 I y from
            (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  apply TensorField.tensor0SSpace_ext 3 y
  intro m
  change TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I y →L[ℝ]
          TensorField.Tensor0SSpace 3 I y from
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) m =
    TensorField.Tensor0SSpace.eval
      ((show TensorField.Tensor0SSpace 0 I y →L[ℝ]
          TensorField.Tensor0SSpace 3 I y from
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
      (fun i => m ((Equiv.swap (1 : Fin 3) 2) i))
  have h1 : ∀ (mm : Fin 3 → TangentSpace I y),
      TensorField.Tensor0SSpace.eval
        ((show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 3 I y from
            (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) mm =
      unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) y mm := fun mm => rfl
  rw [h1, h1]
  have hm : m = ![m 0, m 1, m 2] := by
    funext i
    fin_cases i <;> simp
  have hmσ : (fun i => m ((Equiv.swap (1 : Fin 3) 2) i)) = ![m 0, m 2, m 1] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hmσ]
  conv_lhs => rw [hm]
  exact velocity_covGrad_swap12 (I := I) g₀ T T' hδ hδ' s y (m 0) (m 1) (m 2)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma velocity_secondCovGrad_swap23
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (a b c d : TangentSpace I x) :
    unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
        (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, c, d] =
      unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
        (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, d, c] := by
  have hunf : CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) =
      CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 3
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) := rfl
  rw [hunf]
  rw [unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, c, d],
    (unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, d, c])]
  simp only [Matrix.cons_val_zero, Matrix.tail_cons]
  have hnat := Tensor.CovGrad.Permutation.tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 2
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (Equiv.swap (1 : Fin 3) 2)
    (fun y : M =>
      (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 3 I y from
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
    (fun y : M =>
      (show TensorField.Tensor0SSpace 0 I y →L[ℝ] TensorField.Tensor0SSpace 3 I y from
        (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
    x a
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x)
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x)
    (fun y => velocity_covGrad_unitEval_domDomCongr_swap12 (I := I) g₀ T T' hδ hδ' s y)
  have happ := congrArg
    (fun T : TensorField.Tensor0SSpace 3 I x =>
      TensorField.Tensor0SSpace.eval T ![b, c, d]) hnat
  have happ' : TensorField.Tensor0SSpace.eval
      (show TensorField.Tensor0SSpace 3 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show TensorField.Tensor0SSpace 0 I y →L[ℝ]
                TensorField.Tensor0SSpace 3 I y from
              (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x a) ![b, c, d] =
    TensorField.Tensor0SSpace.eval
      (show TensorField.Tensor0SSpace 3 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3
          (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show TensorField.Tensor0SSpace 0 I y →L[ℝ]
                TensorField.Tensor0SSpace 3 I y from
              (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x a)
      (fun i => (![b, c, d] : Fin 3 → TangentSpace I x) ((Equiv.swap (1 : Fin 3) 2) i)) := by
    exact happ
  have hvec : (fun i => (![b, c, d] : Fin 3 → TangentSpace I x) ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![b, d, c] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hvec] at happ'
  exact happ'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma lkc_eq_endpoint_flat
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (b : M) (u ζ : TangentSpace I b) :
    Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b u ζ =
      (1 - s)⁻¹ •
        ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
          (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ)).toLinearMap := by
  classical
  have h1mem : (1 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.one_mem_metricPerturbationPathDomain hδ_lt
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs)
  have hne : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs.2)
  ext z
  have hkey := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hsmem h1mem b u ζ
  have hinner : (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ) z =
      (1 - s) *
        Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b u ζ z := by
    rw [hkey, map_smul, smul_apply, smul_eq_mul,
      DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  rw [LinearMap.smul_apply]
  rw [show (((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ)).toLinearMap) z =
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
        (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ) z from rfl]
  rw [hinner, smul_eq_mul]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lkc_basis_contMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  classical
  have hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b))) :=
    Connection.ConnectionDifference.connectionDifference_contMDiff (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      Z.contMDiff Y.contMDiff
  have hflat : ContMDiff I (I.prod 𝓘(ℝ, TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => TensorField.Tensor0SSpace 1 I z) b
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
          (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (Tensor.CovGrad.ConnectionDifference.g0FlatField_contMDiff (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)) hΛ
  set Kf : Cₛ^∞⟮I; TensorField.Tensor0SModel 1 ℝ E,
      (fun z : M => TensorField.Tensor0SSpace 1 I z)⟯ :=
    ⟨fun b : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
      (Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)), hflat⟩ with hKf
  have hbase := cotangentSection_chartComponent_contMDiffOn (I := I) Kf α j
  have heq : ∀ b ∈ (chartAt H α).source,
      Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) =
        (1 - s)⁻¹ *
          TensorField.Tensor0SSpace.toModel (Kf b)
            (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) := by
    intro b _
    rw [lkc_eq_endpoint_flat (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs b (Z b) (Y b)]
    rw [LinearMap.smul_apply, smul_eq_mul]
    congr 1
  have hcomb : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (1 - s)⁻¹ *
        TensorField.Tensor0SSpace.toModel (Kf b)
          (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source :=
    contMDiffOn_const.mul hbase
  exact hcomb.congr heq

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma metricSharp_linearizedKoszulCovec_contMDiff
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)))) := by
  apply metricSharp_contMDiff_total (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (cv := fun b : M =>
      Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b))
  intro α j
  exact lkc_basis_contMDiffOn (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs Y Z α j

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covDerivLinearizedConn_inner_towers
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner x
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)
          (fun b => X b) (fun b => Y b) (fun b => Z b) x) ζ =
      (1 / 2 : ℝ) *
        (unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
            (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Y x, Z x, ζ]
          + unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Z x, Y x, ζ]
          - unitTensorEval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (CovariantGradient.iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, ζ, Y x, Z x]) := by
  classical
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) y)
          (dualToCotangent (I := I)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y))))) x := by
    have hfun : (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) y)
          (dualToCotangent (I := I)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y))))) =
        (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
          (DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) y
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y)))) := by
      funext y
      rw [inverseMetricSharpFib_dualToCotangent]
    rw [hfun]
    exact ((metricSharp_linearizedKoszulCovec_contMDiff (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs Y Z
      x).mdifferentiableAt
      (by simp))
  have hpar := inverseMetricSharpField_covGrad_eq_zero
    (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (fun y : M => dualToCotangent (I := I)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y)))
    hβ (X x)
  have hfield : (fun b : M =>
      Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedConnSharp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)) =
      (fun b : M => (inverseMetricSharpFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b)
        (dualToCotangent (I := I)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)))) := by
    funext b
    rw [inverseMetricSharpFib_dualToCotangent]
    rfl
  rw [Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn]
  rw [map_sub, map_sub, sub_apply, sub_apply]
  rw [hfield, hpar]
  rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_dualToCotangent,
    ContinuousLinearMap.coe_coe]
  rw [cotangentCov_linearizedKoszul_eval (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs X Z Y x ζ]
  rw [show Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedConnSharp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x (Z x)
      (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (fun b => X b) (fun b => Y b) x) =
    DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x (Z x)
        (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun b => X b) (fun b => Y b) x)) from rfl]
  rw [show Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedConnSharp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x
      (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (fun b => X b) (fun b => Z b) x) (Y x) =
    DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
      (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x
        (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun b => X b) (fun b => Z b) x) (Y x)) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.inner_metricSharp,
    DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  rw [Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec_apply, Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec_apply]
  rw [covApply_apply, covApply_apply]
  simp_rw [unitModel_three_apply_tangent]
  ring

private def perm4_1023 : Equiv.Perm (Fin 4) :=
  Analysis.Parabolic.RicciLinearization.ConnectionDifference.permOfImages ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)

private lemma vec4_update_zero {F : Type*} (a b c d z : F) :
    Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec4_update_three {F : Type*} (a b c d z : F) :
    Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by
  funext k
  fin_cases k <;> simp [Function.update]

private def cmmSlotPairCLM (D : TensorField.Tensor0SModel 4 ℝ E) (p q : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun om => ContinuousMultilinearMap.toContinuousLinearMap
        (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![(0 : E), p, q, om] (0 : Fin 4)
      map_add' := fun om om' => by
        apply ContinuousLinearMap.ext
        intro u
        rw [add_apply]
        change (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
            (Function.update ![(0 : E), p, q, om + om'] 0 u) =
          (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
              (Function.update ![(0 : E), p, q, om] 0 u) +
            (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
              (Function.update ![(0 : E), p, q, om'] 0 u)
        rw [vec4_update_zero, vec4_update_zero, vec4_update_zero]
        have hupd : (![u, p, q, om + om'] : Fin 4 → E) =
            Function.update ![u, p, q, om] 3 (om + om') := by
          rw [vec4_update_three]
        rw [hupd]
        rw [ContinuousMultilinearMap.map_update_add
          (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![u, p, q, om] 3 om om']
        rw [vec4_update_three, vec4_update_three]
      map_smul' := fun c om => by
        apply ContinuousLinearMap.ext
        intro u
        rw [RingHom.id_apply, smul_apply]
        change (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
            (Function.update ![(0 : E), p, q, (c • om)] 0 u) =
          c • (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
              (Function.update ![(0 : E), p, q, om] 0 u)
        rw [vec4_update_zero, vec4_update_zero]
        have hupd : (![u, p, q, (c • om)] : Fin 4 → E) =
            Function.update ![u, p, q, om] 3 (c • om) := by
          rw [vec4_update_three]
        rw [hupd]
        rw [ContinuousMultilinearMap.map_update_smul
          (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![u, p, q, om] 3 c om]
        rw [vec4_update_three] }

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorRank4OuterSlotBilinearCLM_apply (D : TensorField.Tensor0SModel 4 ℝ E)
    (p q om u : E) :
    cmmSlotPairCLM (E := E) D p q om u = D ![u, p, q, om] := by
  change (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
      (Function.update ![(0 : E), p, q, om] 0 u) = D ![u, p, q, om]
  rw [vec4_update_zero]

private def sharpCovCLM (g₁ : SmoothRiemannianMetric I M) (x : M) :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  (cometricLmodel (I := I) g₁ x).comp (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def tangentSharpCovCLM (g₁ : SmoothRiemannianMetric I M) (x : M)
    (φ : E →L[ℝ] ℝ) : TangentSpace I x :=
  tangentOfModel (I := I) x (sharpCovCLM (I := I) (M := M) g₁ x φ)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def modelBasisTangent (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  B.map (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toLinearEquiv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tangent_model_equiv_tangentOfModel (x : M) (u : E) :
    tangentSpaceModelContinuousLinearEquiv (I := I) x (tangentOfModel (I := I) x u) = u := by
  exact ContinuousLinearEquiv.apply_symm_apply _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma modelBasisTangent_apply (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (i : Fin (Module.finrank ℝ E)) :
    modelBasisTangent (I := I) x B i = tangentOfModel (I := I) x (B i) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma tangentSharpCovCLM_inner (g₁ : SmoothRiemannianMetric I M) (x : M)
    (φ : E →L[ℝ] ℝ) (u : TangentSpace I x) :
    g₁.inner x (tangentSharpCovCLM (I := I) (M := M) g₁ x φ) u =
      φ (tangentSpaceModelContinuousLinearEquiv (I := I) x u) := by
  rw [tangentSharpCovCLM, tangentOfModel_eq]
  change g₁.inner x
      (cometricLmodel (I := I) g₁ x
        (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)) u = _
  exact DifferentialGeometry.Geometry.Metric.Contraction.cometricLmodel_covectorOfCLM_inner (I := I) g₁ x φ u

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sharpCovCLM_apply (g₁ : SmoothRiemannianMetric I M) (x : M) (φ : E →L[ℝ] ℝ) :
    sharpCovCLM (I := I) (M := M) g₁ x φ =
      cometricLmodel (I := I) g₁ x
        (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma inner_sharpCovCLM (g₁ : SmoothRiemannianMetric I M) (x : M)
    (φ : E →L[ℝ] ℝ) (u : TangentSpace I x) :
    g₁.inner x (sharpCovCLM (I := I) (M := M) g₁ x φ) u = φ (u : E) := by
  rw [sharpCovCLM_apply]
  exact DifferentialGeometry.Geometry.Metric.Contraction.cometricLmodel_covectorOfCLM_inner (I := I) g₁ x φ u

section NormedContinuousDualBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma cDualBasis_eq_coord (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : Fin (Module.finrank ℝ E)) :
    B.cDualBasis k = LinearMap.toContinuousLinearMap (B.coord k) := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  exact congrArg (fun L : E →ₗ[ℝ] ℝ => LinearMap.toContinuousLinearMap L)
    (congrFun (Module.Basis.coe_dualBasis B) k)

end NormedContinuousDualBasis

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_dual_coeff_symm (g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (k l : Fin (Module.finrank ℝ E)) :
    B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) =
      B.cDualBasis k (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l)) := by
  rw [← inner_sharpCovCLM (I := I) g₁ x (B.cDualBasis l)
    (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))]
  rw [← inner_sharpCovCLM (I := I) g₁ x (B.cDualBasis k)
    (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l))]
  exact g₁.symm x _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sharpCov_basis_expand (g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (k : Fin (Module.finrank ℝ E)) :
    sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k) =
      ∑ l : Fin (Module.finrank ℝ E),
        (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) • B l := by
  have hl : ∀ l : Fin (Module.finrank ℝ E),
      B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) =
        B.repr (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) l := by
    intro l
    rw [cDualBasis_eq_coord (E := E)]
    rfl
  rw [show (∑ l : Fin (Module.finrank ℝ E),
      (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) • B l) =
      ∑ l : Fin (Module.finrank ℝ E),
        (B.repr (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) l) • B l from
    Finset.sum_congr rfl (fun l _ => by rw [hl l])]
  exact (B.sum_repr (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma bilinCLM_diag_swap (g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Λ : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E),
        Λ (B k) (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) =
      ∑ k : Fin (Module.finrank ℝ E),
        Λ (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) (B k) := by
  have hexp : ∀ k, sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k) =
      ∑ l : Fin (Module.finrank ℝ E),
        (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) • B l :=
    fun k => sharpCov_basis_expand (I := I) g₁ x B k
  calc
    (∑ k : Fin (Module.finrank ℝ E),
        Λ (B k) (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)))
        = ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) *
              Λ (B k) (B l) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          conv_lhs => rw [hexp k]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [map_smul, smul_eq_mul]
    _ = ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
            (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) *
              Λ (B k) (B l) := Finset.sum_comm
    _ = ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
            (B.cDualBasis k (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l))) *
              Λ (B k) (B l) := by
          refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [sharp_dual_coeff_symm (I := I) g₁ x B l k]
    _ = ∑ l : Fin (Module.finrank ℝ E),
            Λ (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l)) (B l) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          conv_rhs => rw [hexp l]
          rw [map_sum, sum_apply]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [map_smul, smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_trace_basis_indep (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : TensorField.Tensor0SModel 4 ℝ E) (p q : E) :
    (∑ i : Fin (Module.finrank ℝ E),
        D ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)]) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![(Module.finBasis ℝ E k : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)] := by
  have h := Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.cDualBasis_trace_basis_indep (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
    ((cmmSlotPairCLM (E := E) D p q).comp (sharpCovCLM (I := I) (M := M) g₁ x))
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).comp (sharpCovCLM (I := I) (M := M) g₁ x))
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis k) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)) =
      ∑ i : Fin (Module.finrank ℝ E),
        D ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)] from
    Finset.sum_congr rfl (fun i _ => by
      rw [ContinuousLinearMap.comp_apply, tensorRank4OuterSlotBilinearCLM_apply])] at h
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).comp (sharpCovCLM (I := I) (M := M) g₁ x))
        ((Module.finBasis ℝ E).cDualBasis k) ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![(Module.finBasis ℝ E k : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)] from
    Finset.sum_congr rfl (fun k _ => by
      rw [ContinuousLinearMap.comp_apply, tensorRank4OuterSlotBilinearCLM_apply])] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_trace_swap (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : TensorField.Tensor0SModel 4 ℝ E) (p q : E) :
    (∑ i : Fin (Module.finrank ℝ E),
        D ![(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)]) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k), p, q,
          (Module.finBasis ℝ E k : E)] := by
  rw [slotPair_trace_basis_indep (I := I) g₁ x D p q]
  have hswap := bilinCLM_diag_swap (I := I) g₁ x (Module.finBasis ℝ E)
    ((cmmSlotPairCLM (E := E) D p q).flip)
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).flip) ((Module.finBasis ℝ E) k)
        (sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k))) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![(Module.finBasis ℝ E k : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)] from
    Finset.sum_congr rfl (fun k _ => by
      rw [ContinuousLinearMap.flip_apply, tensorRank4OuterSlotBilinearCLM_apply])] at hswap
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).flip)
        (sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k))
        ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k), p, q,
          (Module.finBasis ℝ E k : E)] from
    Finset.sum_congr rfl (fun k _ => by
      rw [ContinuousLinearMap.flip_apply, tensorRank4OuterSlotBilinearCLM_apply])] at hswap
  exact hswap

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_trace_swap_tangent (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : TensorField.Tensor0SSpace 4 I x) (p q : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D
          ![DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i, p, q,
            tangentSharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)]) =
      ∑ k : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D
          ![tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((Module.finBasis ℝ E).cDualBasis k), p, q,
            modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
  change (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i),
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i))]) =
    ∑ k : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((Module.finBasis ℝ E).cDualBasis k)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (modelBasisTangent (I := I) x (Module.finBasis ℝ E) k)]
  have h := slotPair_trace_swap (I := I) g₁ x
    (TensorField.Tensor0SSpace.toModel D)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x q)
  simpa only [tangentSharpCovCLM, modelBasisTangent_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.tangent_model_equiv_centered_chart_basis, tangent_model_equiv_tangentOfModel] using h

private def perm4_1032 : Equiv.Perm (Fin 4) :=
  Analysis.Parabolic.RicciLinearization.ConnectionDifference.permOfImages ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)

omit [NeZero (Module.finrank ℝ E)] in
private lemma domDomCongr_0312_eval (D : TensorField.Tensor0SModel 4 ℝ E) (a b c d : E) :
    ContinuousMultilinearMap.domDomCongr Analysis.Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleOneThreeTwo
      (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![a, b, c, d] = D ![a, d, b, c] := by
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma domDomCongr_1032_eval (D : TensorField.Tensor0SModel 4 ℝ E) (a b c d : E) :
    ContinuousMultilinearMap.domDomCongr perm4_1032
      (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![a, b, c, d] = D ![b, a, d, c] := by
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma domDomCongr_1203_eval (D : TensorField.Tensor0SModel 4 ℝ E) (a b c d : E) :
    ContinuousMultilinearMap.domDomCongr Analysis.Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneTwo
      (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![a, b, c, d] = D ![b, c, a, d] := by
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma eval_domDomCongr_0312 (x : M) (D : TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    TensorField.Tensor0SSpace.eval
        (TensorField.Tensor0SSpace.domDomCongr D Analysis.Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleOneThreeTwo) ![a, b, c, d] =
      TensorField.Tensor0SSpace.eval D ![a, d, b, c] := by
  rw [TensorField.Tensor0SSpace.eval_domDomCongr]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma eval_domDomCongr_1203 (x : M) (D : TensorField.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    TensorField.Tensor0SSpace.eval
        (TensorField.Tensor0SSpace.domDomCongr D Analysis.Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneTwo) ![a, b, c, d] =
      TensorField.Tensor0SSpace.eval D ![b, c, a, d] := by
  rw [TensorField.Tensor0SSpace.eval_domDomCongr]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_diag_swap_tangent (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : TensorField.Tensor0SSpace 4 I x) (p q : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D
          ![p, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i,
            tangentSharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i), q]) =
      ∑ i : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D
          ![p, tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i),
            DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i, q] := by
  change (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]) =
    ∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i),
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]
  have hswap := bilinCLM_diag_swap (I := I) g₁ x (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)
    ((cmmSlotPairCLM (E := E)
      (ContinuousMultilinearMap.domDomCongr perm4_1032
        (TensorField.Tensor0SSpace.toModel D))
      (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
      (tangentSpaceModelContinuousLinearEquiv (I := I) x q)).flip)
  simpa only [ContinuousLinearMap.flip_apply, tensorRank4OuterSlotBilinearCLM_apply,
    domDomCongr_1032_eval, DifferentialGeometry.Geometry.Coordinates.Frame.tangent_model_equiv_centered_chart_basis,
    tangentSharpCovCLM, tangent_model_equiv_tangentOfModel] using hswap

private lemma finCons_vec3_eq {F : Type*} (a b c d : F) :
    (Fin.cons a ![b, c, d] : Fin 4 → F) = ![a, b, c, d] := by
  funext i
  fin_cases i <;> rfl

private lemma finCons_cons_pair_eq {F : Type*} (a b : F) (v : Fin 2 → F) :
    (Fin.cons a (Fin.cons b v) : Fin 4 → F) = ![a, b, v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
private lemma lichnerowiczCoefficient_unitTensorEval
  (g₀ g₁ : SmoothRiemannianMetric I M) (Q : SmoothCcTensor g₀ 0 4)
  (x : M) (v : Fin 2 → TangentSpace I x) : unitTensorEval (I := I) (M := M) g₀ 2
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
        (1 / 2 : ℝ) • Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁)
      Q) x v =
    (1 / 2 : ℝ) *
      ((∑ k : Fin (Module.finrank ℝ E),
          unitTensorEval (I := I) (M := M) g₀ 4 Q x
                ![tangentSharpCovCLM (I := I) (M := M)
                  g₁ x
                  ((Module.finBasis ℝ E).cDualBasis k), v 0, v 1,
                  modelBasisTangent (I := I) x (Module.finBasis ℝ E) k])
        + (∑ k : Fin (Module.finrank ℝ E),
            unitTensorEval (I := I) (M := M) g₀ 4 Q x
                ![tangentSharpCovCLM (I := I) (M := M)
                  g₁ x
                  ((Module.finBasis ℝ E).cDualBasis k), v 1, v 0,
                  modelBasisTangent (I := I) x (Module.finBasis ℝ E) k])
        - (∑ k : Fin (Module.finrank ℝ E),
            unitTensorEval (I := I) (M := M) g₀ 4 Q x
                ![tangentSharpCovCLM (I := I) (M := M)
                  g₁ x
                  ((Module.finBasis ℝ E).cDualBasis k),
                  modelBasisTangent (I := I) x (Module.finBasis ℝ E) k, v 0, v 1]))
    - (1 / 2 : ℝ) *
        (∑ k : Fin (Module.finrank ℝ E),
          unitTensorEval (I := I) (M := M) g₀ 4 Q x
                ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
                  g₁ x
                  ((Module.finBasis ℝ E).cDualBasis k),
                  modelBasisTangent (I := I) x (Module.finBasis ℝ E) k]) := by
  classical
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
    unitTensorEval_sub_gen, unitTensorEval_smul_gen]
  rw [unitTensorEval_eq_unitModel, unitTensorEval_eq_unitModel]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace (I := I) (M := M) g₀
    g₁ Q x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))]
  rw [Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff_apply_eq (I := I) (M := M) g₀
    g₁ Q x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))]
  simp_rw [unitModel_eq_unitTensorEval_modelArgs]
  have hargsFront : ∀ (k : Fin (Module.finrank ℝ E)) (p q : TangentSpace I x),
      (fun i => tangentOfModel (I := I) x
        ((Fin.cons
          (cometricLmodel (I := I) g₁ x
            (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q,
            (Module.finBasis ℝ E) k] : Fin 4 → E) i)) =
        ![tangentSharpCovCLM (I := I) (M := M)
            g₁ x
            ((Module.finBasis ℝ E).cDualBasis k), p, q,
          modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
    intro k p q
    funext i
    fin_cases i
    · rfl
    · exact ContinuousLinearEquiv.symm_apply_apply _ _
    · exact ContinuousLinearEquiv.symm_apply_apply _ _
    · rfl
  have hargsPair : ∀ k : Fin (Module.finrank ℝ E),
      (fun i => tangentOfModel (I := I) x
        ((Fin.cons
          (cometricLmodel (I := I) g₁ x
            (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k)
            (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) : Fin 4 → E) i)) =
        ![tangentSharpCovCLM (I := I) (M := M)
            g₁ x
            ((Module.finBasis ℝ E).cDualBasis k),
          modelBasisTangent (I := I) x (Module.finBasis ℝ E) k, v 0, v 1] := by
    intro k
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact ContinuousLinearEquiv.symm_apply_apply _ _
    · exact ContinuousLinearEquiv.symm_apply_apply _ _
  have htrace : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm
          (TensorField.Tensor0SSpace.toModel
            ((show TensorField.Tensor0SSpace 0 I x →L[ℝ]
                TensorField.Tensor0SSpace 4 I x from
              Q.toSection x)
              (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k)
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)))) =
      unitTensorEval (I := I) (M := M) g₀ 4 Q x
                ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
                  g₁ x
                  ((Module.finBasis ℝ E).cDualBasis k),
                  modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        Q x _ = _
    rw [unitModel_eq_unitTensorEval_modelArgs]
    have hp0 : Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm 0 = 2 := by decide
    have hp1 : Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm 1 = 3 := by decide
    have hp2 : Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm 2 = 0 := by decide
    have hp3 : Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm 3 = 1 := by decide
    have hargs : (fun i => tangentOfModel (I := I) x
        ((Fin.cons
          (cometricLmodel (I := I) g₁ x
            (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k)
            (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) : Fin 4 → E)
          (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm i))) =
      ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
        g₁ x
        ((Module.finBasis ℝ E).cDualBasis k),
        modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
      funext i
      fin_cases i
      · have h := congrFun (hargsPair k) (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm (0 : Fin 4))
        rw [hp0] at h
        exact h
      · have h := congrFun (hargsPair k) (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm (1 : Fin 4))
        rw [hp1] at h
        exact h
      · have h := congrFun (hargsPair k) (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm (2 : Fin 4))
        rw [hp2] at h
        exact h
      · have h := congrFun (hargsPair k) (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm (3 : Fin 4))
        rw [hp3] at h
        exact h
    rw [hargs]
  simp_rw [hargsFront, hargsPair]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm
          (TensorField.Tensor0SSpace.toModel
            ((show TensorField.Tensor0SSpace 0 I x →L[ℝ]
                TensorField.Tensor0SSpace 4 I x from
              Q.toSection x)
              (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k)
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))))) =
      ∑ k : Fin (Module.finrank ℝ E),
        unitTensorEval (I := I) (M := M) g₀ 4 Q x
                ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
                  g₁ x
                  ((Module.finBasis ℝ E).cDualBasis k),
                  modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] from
    Finset.sum_congr rfl (fun k _ => htrace k)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]


omit [SigmaCompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma linearizedKoszulCovec_eq_koszulCovGradCovec_general
    (g G : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 0 2)
    (hD : ∀ (b : M) (u w : TangentSpace I b),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g D b u w = G.inner b u w - g.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    cotangentToCLM (I := I)
      (dualToCotangent (I := I)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) g D b (Y b) (Z b))) =
      cotangentToCLM (I := I)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g G Z Y b) := by
  have hDsymm : ∀ (b : M) (u w : TangentSpace I b),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g D b u w =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g D b w u := by
    intro b u w
    rw [hD b u w, hD b w u, G.symm b u w, g.symm b u w]
  have hg : ∀ (b : M) (u w : TangentSpace I b),
      G.inner b u w = g.inner b u w + ccTensorBilinSymm (I := I) g D b u w := by
    intro b u w
    rw [ccTensorBilinSymm_apply]
    have h := hD b u w
    have hs := hDsymm b u w
    linarith
  apply ContinuousLinearMap.ext
  intro ζ
  change cotangentToDual (I := I)
      (dualToCotangent (I := I)
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) g D b (Y b) (Z b))) ζ =
    cotangentToDual (I := I) (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g G Z Y b) ζ
  rw [cotangentToDual_dualToCotangent, Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec_dual_apply]
  rw [Tensor.CovGrad.ConnectionDifference.connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I)
    (g₀ := g) (g₁ := G) (T := D) hg b (Y b) (Z b) ζ]
  have hsymm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g D = D :=
    ccTensor02Symm_eq_self (I := I) (M := M) g D hDsymm
  rw [hsymm]
  rw [Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec_apply]
  rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem cotangentCov_linearizedKoszul_eval_general
    (g G : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 0 2)
    (hD : ∀ (b : M) (u w : TangentSpace I b),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g D b u w = G.inner b u w - g.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    ((cotangentCov (leviCivitaConnection (I := I) g)).toFun
        (fun b : M => cotangentToCLM (I := I)
          (dualToCotangent (I := I)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) g D b (Y b) (Z b)))) x (X x)) ζ =
      (1 / 2 : ℝ) *
          (unitTensorEval (I := I) (M := M) g 4
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x ![X x, Z x, Y x, ζ]
            + unitTensorEval (I := I) (M := M) g 4
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x ![X x, Y x, Z x, ζ]
            - unitTensorEval (I := I) (M := M) g 4
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (unitTensorEval (I := I) (M := M) g 3
              (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
              ![(leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), Y x, ζ]
            + unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![Z x, (leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x), ζ]
            + unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![(leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x), Z x, ζ]
            + unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![Y x, (leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), ζ]
            - unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![ζ, (leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), Y x]
            - unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![ζ, Z x, (leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x)]) := by
  classical
  have hθ₀ : (fun b : M => cotangentToCLM (I := I)
        (dualToCotangent (I := I)
          (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) g D b (Y b) (Z b)))) =
      (fun b : M => cotangentToCLM (I := I)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g G Z Y b)) := by
    funext b
    exact linearizedKoszulCovec_eq_koszulCovGradCovec_general (I := I) g G D hD Z Y b
  have h996 := Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g G D hD X Y Z x ζ
  rw [cotangentToDual_dualToCotangent] at h996
  calc
    ((cotangentCov (leviCivitaConnection (I := I) g)).toFun
        (fun b : M => cotangentToCLM (I := I)
          (dualToCotangent (I := I)
            (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedKoszulCovec (I := I) g D b (Y b) (Z b)))) x (X x)) ζ
        = ((cotangentCov (leviCivitaConnection (I := I) g)).toFun
            (fun b : M => cotangentToCLM (I := I)
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g G Z Y b)) x (X x)) ζ := by
          rw [hθ₀]
    _ = (1 / 2 : ℝ) *
          ((unitEvalSection (I := I) (M := M) g 4
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x).eval ![X x, Z x, Y x, ζ]
            + (unitEvalSection (I := I) (M := M) g 4
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x).eval ![X x, Y x, Z x, ζ]
            - (unitEvalSection (I := I) (M := M) g 4
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x).eval ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          ((unitEvalSection (I := I) (M := M) g 3
              (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x).eval
              ![(leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), Y x, ζ]
            + (unitEvalSection (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x).eval
                ![Z x, (leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x), ζ]
            + (unitEvalSection (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x).eval
                ![(leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x), Z x, ζ]
            + (unitEvalSection (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x).eval
                ![Y x, (leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), ζ]
            - (unitEvalSection (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x).eval
                ![ζ, (leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), Y x]
            - (unitEvalSection (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x).eval
                ![ζ, Z x, (leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x)]) := h996
    _ = (1 / 2 : ℝ) *
          (unitTensorEval (I := I) (M := M) g 4
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x ![X x, Z x, Y x, ζ]
            + unitTensorEval (I := I) (M := M) g 4
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x ![X x, Y x, Z x, ζ]
            - unitTensorEval (I := I) (M := M) g 4
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 D) x ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (unitTensorEval (I := I) (M := M) g 3
              (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
              ![(leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), Y x, ζ]
            + unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![Z x, (leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x), ζ]
            + unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![(leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x), Z x, ζ]
            + unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![Y x, (leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), ζ]
            - unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![ζ, (leviCivitaConnection (I := I) g).toFun (fun b => Z b) x (X x), Y x]
            - unitTensorEval (I := I) (M := M) g 3
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 D) x
                ![ζ, Z x, (leviCivitaConnection (I := I) g).toFun (fun b => Y b) x (X x)]) := by
          rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem linearizedRicciAt_eq_lichnerowicz_velocitySecondCovGrad_aux
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (x : M) (v : Fin 2 → TangentSpace I x) :
    linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
      unitTensorEval (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s)) x v := by
  classical
  let g₁ : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  let W : SmoothCcTensor g₁ 0 2 := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.realizedVelocityCc (I := I) g₀ T T' hδ hδ' s
  let D : TensorField.Tensor0SSpace 4 I x :=
    unitEvalSection (I := I) (M := M) g₁ 4 (CovariantGradient.iteratedCovGrad (I := I) g₁ 0 2 2 W) x
  let Bc : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x
  let Tc : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    tangentSharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).cDualBasis i)
  let Bm : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    modelBasisTangent (I := I) x (Module.finBasis ℝ E)
  let Tm : Fin (Module.finrank ℝ E) → TangentSpace I x := fun k =>
    tangentSharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)
  rw [show Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
        (1 / 2 : ℝ) • Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁ from rfl]
  rw [lichnerowiczCoefficient_unitTensorEval (I := I) g₀ g₁
    (secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s) x v]
  have hks := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.linearizedRicciAt_eq_palatini_covDeriv (I := I) (g₀ := g₀) (T := T) (T' := T')
    (x := x) (v := v 0) (w := v 1) hδ_lt hδ hδ'_lt hδ' (s₀ := s) hs
  rw [hks]
  change (∑ i : Fin (Module.finrank ℝ E),
      Bc.repr
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (v 1)) x -
          Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 1)) x) i) =
    (1 / 2 : ℝ) *
        (((∑ k : Fin (Module.finrank ℝ E),
            TensorField.Tensor0SSpace.eval D ![Tm k, v 0, v 1, Bm k]) +
          (∑ k : Fin (Module.finrank ℝ E),
            TensorField.Tensor0SSpace.eval D ![Tm k, v 1, v 0, Bm k])) -
        (∑ k : Fin (Module.finrank ℝ E),
          TensorField.Tensor0SSpace.eval D ![Tm k, Bm k, v 0, v 1])) -
      (1 / 2 : ℝ) *
        (∑ k : Fin (Module.finrank ℝ E),
          TensorField.Tensor0SSpace.eval D ![v 0, v 1, Tm k, Bm k])
  have hsum : ∀ i : Fin (Module.finrank ℝ E),
      Bc.repr
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (v 1)) x -
          Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 1)) x) i =
        (1 / 2 : ℝ) *
            (TensorField.Tensor0SSpace.eval D ![Bc i, v 0, v 1, Tc i] +
              TensorField.Tensor0SSpace.eval D ![Bc i, v 1, v 0, Tc i] -
              TensorField.Tensor0SSpace.eval D ![Bc i, Tc i, v 0, v 1]) -
          (1 / 2 : ℝ) *
            (TensorField.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i] +
              TensorField.Tensor0SSpace.eval D ![v 0, v 1, Bc i, Tc i] -
              TensorField.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1]) := by
    intro i
    have hrepr : ∀ W₀ : TangentSpace I x,
        Bc.repr W₀ i = g₁.inner x W₀ (Tc i) := by
      intro W₀
      simp only [Bc, Tc, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_repr]
      rw [g₁.symm x W₀]
      rw [tangentSharpCovCLM_inner, DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply,
        cDualBasis_eq_coord]
      rfl
    rw [map_sub, Finsupp.sub_apply, hrepr, hrepr]
    let Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (Bc i),
        smoothExtensionTangent_contMDiff (I := I) x (Bc i)⟩
    let V0f : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 0),
        smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩
    let V1f : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 1),
        smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩
    have hBix : (Bi x : TangentSpace I x) = Bc i := by
      change smoothExtensionTangent (I := I) x (Bc i) x = Bc i
      exact smoothExtensionTangent_eq (I := I) x (Bc i)
    have hV0x : (V0f x : TangentSpace I x) = v 0 := by
      change smoothExtensionTangent (I := I) x (v 0) x = v 0
      exact smoothExtensionTangent_eq (I := I) x (v 0)
    have hV1x : (V1f x : TangentSpace I x) = v 1 := by
      change smoothExtensionTangent (I := I) x (v 1) x = v 1
      exact smoothExtensionTangent_eq (I := I) x (v 1)
    have hA := covDerivLinearizedConn_inner_towers (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs
      Bi V0f V1f x (Tc i)
    have hB := covDerivLinearizedConn_inner_towers (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs
      V0f Bi V1f x (Tc i)
    rw [hBix, hV0x, hV1x] at hA hB
    change g₁.inner x
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) g₁ W
          (smoothExtensionTangent (I := I) x (Bc i))
          (smoothExtensionTangent (I := I) x (v 0))
          (smoothExtensionTangent (I := I) x (v 1)) x) (Tc i) =
      (1 / 2 : ℝ) *
        (TensorField.Tensor0SSpace.eval D ![Bc i, v 0, v 1, Tc i] +
          TensorField.Tensor0SSpace.eval D ![Bc i, v 1, v 0, Tc i] -
          TensorField.Tensor0SSpace.eval D ![Bc i, Tc i, v 0, v 1]) at hA
    change g₁.inner x
        (Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.covDerivLinearizedConn (I := I) g₁ W
          (smoothExtensionTangent (I := I) x (v 0))
          (smoothExtensionTangent (I := I) x (Bc i))
          (smoothExtensionTangent (I := I) x (v 1)) x) (Tc i) =
      (1 / 2 : ℝ) *
        (TensorField.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i] +
          TensorField.Tensor0SSpace.eval D ![v 0, v 1, Bc i, Tc i] -
          TensorField.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1]) at hB
    exact congrArg₂ (fun a b : ℝ => a - b) hA hB
  simp_rw [hsum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hTA1 : (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.eval D ![Bc i, v 0, v 1, Tc i]) =
      ∑ k : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D ![Tm k, v 0, v 1, Bm k] := by
    simpa only [Bc, Tc, Bm, Tm] using
      slotPair_trace_swap_tangent (I := I) g₁ x D (v 0) (v 1)
  have hTA2 : (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.eval D ![Bc i, v 1, v 0, Tc i]) =
      ∑ k : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D ![Tm k, v 1, v 0, Bm k] := by
    simpa only [Bc, Tc, Bm, Tm] using
      slotPair_trace_swap_tangent (I := I) g₁ x D (v 1) (v 0)
  have hTA3 : (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.eval D ![Bc i, Tc i, v 0, v 1]) =
      ∑ k : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D ![Tm k, Bm k, v 0, v 1] := by
    simpa only [Bc, Tc, Bm, Tm, eval_domDomCongr_0312] using
      slotPair_trace_swap_tangent (I := I) g₁ x
        (TensorField.Tensor0SSpace.domDomCongr D Analysis.Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleOneThreeTwo) (v 0) (v 1)
  have hTB2 : (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.eval D ![v 0, v 1, Bc i, Tc i]) =
      ∑ k : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D ![v 0, v 1, Tm k, Bm k] := by
    simpa only [Bc, Tc, Bm, Tm, eval_domDomCongr_1203] using
      slotPair_trace_swap_tangent (I := I) g₁ x
        (TensorField.Tensor0SSpace.domDomCongr D Analysis.Parabolic.RicciLinearization.ConnectionDifference.permutationFinFourCycleZeroOneTwo) (v 0) (v 1)
  have hmid : (∑ i : Fin (Module.finrank ℝ E),
      TensorField.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i]) =
      ∑ i : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1] := by
    have hstep1 : ∀ i : Fin (Module.finrank ℝ E),
        TensorField.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i] =
          TensorField.Tensor0SSpace.eval D ![v 0, Bc i, Tc i, v 1] := by
      intro i
      change unitTensorEval (I := I) (M := M) g₁ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₁ 0 2 2 W) x ![v 0, Bc i, v 1, Tc i] =
        unitTensorEval (I := I) (M := M) g₁ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₁ 0 2 2 W) x ![v 0, Bc i, Tc i, v 1]
      exact velocity_secondCovGrad_swap23 (I := I) g₀ T T' hδ hδ' s x
        (v 0) (Bc i) (v 1) (Tc i)
    calc
      (∑ i : Fin (Module.finrank ℝ E),
          TensorField.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i]) =
          ∑ i : Fin (Module.finrank ℝ E),
            TensorField.Tensor0SSpace.eval D ![v 0, Bc i, Tc i, v 1] :=
        Finset.sum_congr rfl (fun i _ => hstep1 i)
      _ = ∑ i : Fin (Module.finrank ℝ E),
          TensorField.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1] := by
        simpa only [Bc, Tc] using
          slotPair_diag_swap_tangent (I := I) g₁ x D (v 0) (v 1)
  rw [hTA1, hTA2, hTA3, hTB2, hmid, add_sub_cancel_left]




end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Operator



open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem ricci_hasDerivAt_eq_lichnerowicz
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (x : M) (v : Fin 2 → TangentSpace I x) :
    HasDerivAt
      (fun t => ricciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) x (v 0) (v 1))
      (unitTensorEval (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (secondCovGradVelocity (I := I) g₀ T T' hδ hδ' s)) x v) s := by
  have hderiv : HasDerivAt
      (fun t => ricciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)
        x (v 0) (v 1))
      (linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s) s := by
    have h := (hasDerivAt_ricciTensor_realizedMetricPath (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x (v 0) (v 1)).1 s hs
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    change ricciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)
        x (v 0) (v 1) =
      ricciTensor (I := I)
        (realizedMetricPath (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
          (le_max_left 0 (min t 1))
          (max_le zero_le_one (le_trans (min_le_right t 1) (le_refl 1)))) x (v 0) (v 1)
    rw [realizedMetricPath_eq_metricPerturbationPath (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      (le_max_left 0 (min t 1))
      (max_le zero_le_one (le_trans (min_le_right t 1) (le_refl 1)))
      (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
        (Set.mem_Icc.mpr ⟨le_max_left 0 (min t 1),
          max_le zero_le_one (le_trans (min_le_right t 1) (le_refl 1))⟩))]
    have hclamp : max 0 (min t 1) = t := by
      rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
    rw [hclamp]
  rw [linearizedRicciAt_eq_lichnerowicz_velocitySecondCovGrad_aux (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' hs x v] at hderiv
  exact hderiv



end DifferentialGeometry.Geometry.Operator

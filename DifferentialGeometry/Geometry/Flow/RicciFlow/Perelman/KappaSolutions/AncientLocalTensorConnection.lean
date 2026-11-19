module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLeviCivitaLimit
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.TensorLieDeriv
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private theorem solution_connectionEndomorphism_continuousWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (p : M) (y : E) :
    ContinuousWithinAt
      (fun s => connectionEndomorphismInChartL (S.family.connection s) p y) (Iic b) t := by
  classical
  apply continuousWithinAt_clm_apply.mpr
  intro X
  apply continuousWithinAt_clm_apply.mpr
  intro v
  by_cases hy : y ∈ (extChartAt I p).target
  · simp only [connectionEndomorphismInChartL_apply_of_mem _ p hy]
    have hbase : (extChartAt I p).symm y ∈
        (trivializationAt E (TangentSpace I) p).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I p).map_target hy
    exact ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
      ((extChartAt I p).symm y)).continuous.continuousAt.comp_continuousWithinAt
        (solution_leviCivita_continuousWithinAt S hS hcarrier hregular ht
          (tangentConstInChart p v) ((extChartAt I p).symm y)
          (mdifferentiableAt_tangentConstInChart_of_mem v hbase) _)
  · simp only [connectionEndomorphismInChartL_apply_of_notMem _ p hy]
    exact continuousWithinAt_const

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

section
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorLieDeriv
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

local instance ancientLocalTensorC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)

private theorem solution_localCovariantTensor_continuousWithinAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (ht : t ≤ b) (n : ℕ)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (α : (x : M) → Tensor0SSpace n I x) (x : M) :
    ContinuousWithinAt
      (fun s => localCovariantDerivTensor0SAt n (S.family.connection s) X α x) (Iic b) t := by
  have hGamma : ContinuousWithinAt
      (fun s => connectionEndomorphismInChart (S.family.connection s) (fun p => X p) x
        (extChartAt I x x)) (Iic b) t := by
    apply continuousWithinAt_clm_apply.mpr
    intro v
    simp only [← connectionEndomorphismInChartL_apply_center_modelVector]
    exact ((solution_connectionEndomorphism_continuousWithinAt S hS hcarrier hregular ht
      x (extChartAt I x x)).clm_apply continuousWithinAt_const).clm_apply
        continuousWithinAt_const
  unfold localCovariantDerivTensor0SAt covariantDerivTensor0SModelWithin
    covariantDerivTensor0SModelAt
  simp only [← Bundle.Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (Tensor0SModel n ℝ E) (fun p : M => Tensor0SSpace n I p) x)
    (FiberBundle.mem_baseSet_trivializationAt' x)]
  apply ((trivializationAt (Tensor0SModel n ℝ E)
    (fun p : M => Tensor0SSpace n I p) x).symmL ℝ x).continuous.continuousAt.comp_continuousWithinAt
  apply continuousWithinAt_const.sub
  have hCorrection := ((lieDerivCorrectionOpL (𝕜 := ℝ) (E := E) n).continuous.continuousAt.comp_continuousWithinAt
    hGamma).clm_apply
      (continuousWithinAt_const : ContinuousWithinAt
        (fun _ : ℝ => tensor0SModelInChart n x α (extChartAt I x x)) (Iic b) t)
  simpa only [Function.comp_apply, lieDeriv_correctionOpL_apply,
    lieDeriv_correctionL_apply] using hCorrection

private theorem solution_localCovariantTensor_mem_at_terminal
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b)
    (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (n : ℕ) (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (α : (x : M) → Tensor0SSpace n I x) (x : M)
    (K : Submodule ℝ (Tensor0SSpace n I x))
    (hmem : ∀ t ∈ Ioo a b,
      localCovariantDerivTensor0SAt n (S.family.connection t) X α x ∈ K) :
    localCovariantDerivTensor0SAt n (S.family.connection b) X α x ∈ K := by
  apply K.closed_of_finiteDimensional.mem_of_tendsto
    ((solution_localCovariantTensor_continuousWithinAt S hS hcarrier hregular le_rfl
      n X α x).mono Iio_subset_Iic_self)
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact hmem t ht

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
end

module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.SecondDerivativeChartHessian
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.ChartComponents
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SecondCovDerivChartProjEuclidGlobal
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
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
import all Mathlib.Topology.Neighborhoods

@[expose] public section


open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedCovGrad2_chartComponent_decomposition (g₀ : SmoothRiemannianMetric I M)
    (h : SmoothCcTensor g₀ 0 2) (x : M)
    (Jdx : Fin (2 + 2) → Fin (Module.finrank ℝ E)) :
    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 (2 + 2)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 h) x ![] Jdx
        ((extChartAt I x).symm
          ((toEuclidean (E := E)).symm (toEuclidean (E := E) (extChartAt I x x)))) =
      euclidPartial (E := E) (Jdx 0)
          (fun y' =>
            euclidPartial (E := E) ((Matrix.vecTail Jdx) 0)
                (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2
                  h x ![] (Matrix.vecTail (Matrix.vecTail Jdx)))) y'
              + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 2 h x
                  ((Matrix.vecTail Jdx) 0) ![]
                  (Matrix.vecTail (Matrix.vecTail Jdx)) y')
          (toEuclidean (E := E) (extChartAt I x x))
        + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x (Jdx 0) ![]
            (Matrix.vecTail Jdx) (toEuclidean (E := E) (extChartAt I x x)) := by
  have hmemsrc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hy : toEuclidean (E := E) (extChartAt I x x) ∈
      chartTargetEuclid (I := I) (M := M) x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) x hmemsrc
  exact Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.chartCovariantSecondGrad_chartHessian_sub_correction (I := I) (M := M) g₀ h x
    ![] Jdx hy

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_add
    (l : Fin (Module.finrank ℝ E))
    {f h : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
    euclidPartial (E := E) l (fun z => f z + h z) y =
      euclidPartial (E := E) l f y + euclidPartial (E := E) l h y := by
  rw [euclidPartial_def, euclidPartial_def, euclidPartial_def, fderiv_fun_add hf hh,
    add_apply]

noncomputable def secondOrderCovariantDerivativeCorrection (g₀ : SmoothRiemannianMetric I M)
    (h : SmoothCcTensor g₀ 0 2) (x : M)
    (Jdx : Fin (2 + 2) → Fin (Module.finrank ℝ E)) : ℝ :=
  euclidPartial (E := E) (Jdx 0)
      (fun y' => Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 2 h x
        ((Matrix.vecTail Jdx) 0) ![]
        (Matrix.vecTail (Matrix.vecTail Jdx)) y')
      (toEuclidean (E := E) (extChartAt I x x))
    + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x (Jdx 0) ![]
        (Matrix.vecTail Jdx) (toEuclidean (E := E) (extChartAt I x x))

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedCovGrad1_chartComponent_decomposition (g₀ : SmoothRiemannianMetric I M)
    (h : SmoothCcTensor g₀ 0 2) (x : M)
    (Jdx : Fin (2 + 1) → Fin (Module.finrank ℝ E)) :
    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 (2 + 1)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 h) x ![] Jdx
        ((extChartAt I x).symm
          ((toEuclidean (E := E)).symm (toEuclidean (E := E) (extChartAt I x x)))) =
      euclidPartial (E := E) (Jdx 0)
          (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2
            h x ![] (Matrix.vecTail Jdx)))
          (toEuclidean (E := E) (extChartAt I x x))
        + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 2 h x
            (Jdx 0) ![] (Matrix.vecTail Jdx)
            (toEuclidean (E := E) (extChartAt I x x)) := by
  have hmemsrc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hy : toEuclidean (E := E) (extChartAt I x x) ∈
      chartTargetEuclid (I := I) (M := M) x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) x hmemsrc
  have hcg : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 h = CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h := by
    rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
  rw [hcg]
  exact Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.tensorChartComponentRaw_covGrad (I := I) (M := M) g₀ 0 2 h x ![] Jdx hy

noncomputable def firstOrderCovariantDerivativeCorrection (g₀ : SmoothRiemannianMetric I M)
    (h : SmoothCcTensor g₀ 0 2) (x : M)
    (Jdx : Fin (2 + 1) → Fin (Module.finrank ℝ E)) : ℝ :=
  Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 2 h x
    (Jdx 0) ![] (Matrix.vecTail Jdx) (toEuclidean (E := E) (extChartAt I x x))

def unitModel3SlotBilin
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (i j : Fin 3) (hij : i ≠ j) (base : Fin 3 → E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => LinearMap.toContinuousLinearMap
        { toFun := fun v => f (Function.update (Function.update base i c) j v)
          map_add' := fun v1 v2 => by
            rw [f.map_update_add (Function.update base i c) j v1 v2]
          map_smul' := fun r v => by
            rw [f.map_update_smul (Function.update base i c) j r v]; rfl }
      map_add' := fun c1 c2 => by
        ext v
        change f (Function.update (Function.update base i (c1 + c2)) j v) =
          f (Function.update (Function.update base i c1) j v) +
          f (Function.update (Function.update base i c2) j v)
        rw [Function.update_comm hij c1 v base, Function.update_comm hij c2 v base,
          Function.update_comm hij (c1 + c2) v base]
        rw [f.map_update_add (Function.update base j v) i c1 c2]
      map_smul' := fun r c => by
        ext v
        change f (Function.update (Function.update base i (r • c)) j v) =
          r • f (Function.update (Function.update base i c) j v)
        rw [Function.update_comm hij c v base, Function.update_comm hij (r • c) v base]
        rw [f.map_update_smul (Function.update base j v) i r c] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma lowerOrderCoeff02_eqOn_chartChristoffelEuclid
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (m : Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin 2 → Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g₀ 0 2 x m ![] ![] Jdx Jdx')
      (fun y =>
        - (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0) y *
              (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)
            + chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1) y *
              (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0)))
      (chartTargetEuclid (I := I) (M := M) x) := by
  classical
  intro y hy
  change Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g₀ 0 2 x m ![] ![] Jdx Jdx' y =
      - (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0) y *
            (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)
          + chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1) y *
            (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0))
  rw [Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, ite_true, mul_one, zero_sub]
  rw [Fin.sum_univ_two]
  rw [Elliptic.TensorRegularity.CovDeriv.outputSlotCoeff_eq_entry_mul_const (I := I) (M := M) g₀ 2 x m 0 Jdx Jdx' hy,
    Elliptic.TensorRegularity.CovDeriv.outputSlotCoeff_eq_entry_mul_const (I := I) (M := M) g₀ 2 x m 1 Jdx Jdx' hy]
  have hb_base : (extChartAt I x).symm ((toEuclidean (E := E)).symm y) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) x hy
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I x).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hphi_b : extChartAt I x
      ((extChartAt I x).symm ((toEuclidean (E := E)).symm y)) =
      (toEuclidean (E := E)).symm y :=
    (extChartAt I x).right_inv hy_pre
  rw [Elliptic.TensorRegularity.CovDeriv.chartLeviCivitaParallelCLM_coordEntry_eq_chartChristoffel (I := I) g₀ x hb_base m (Jdx' 0)
    (Jdx 0),
    Elliptic.TensorRegularity.CovDeriv.chartLeviCivitaParallelCLM_coordEntry_eq_chartChristoffel (I := I) g₀ x hb_base m (Jdx' 1)
      (Jdx 1)]
  rw [hphi_b]
  rw [show ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x (Jdx 0) m (Jdx' 0) ((toEuclidean (E := E)).symm y) =
      chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0) y from rfl,
    show ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x (Jdx 1) m (Jdx' 1) ((toEuclidean (E := E)).symm y) =
      chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1) y from rfl]
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {(1 : Fin 2)} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {(0 : Fin 2)} := by decide
  rw [herase0, herase1]
  simp only [Finset.prod_singleton]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma gradCoeff02_center_eq
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (m : Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin 2 → Fin (Module.finrank ℝ E)) :
    Elliptic.TensorRegularity.CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g₀ 0 2 x m ![] ![] Jdx Jdx'
        (toEuclidean (E := E) (extChartAt I x x)) =
      - (ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x (Jdx 0) m (Jdx' 0) (extChartAt I x x) *
            (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)
          + ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x (Jdx 1) m (Jdx' 1) (extChartAt I x x) *
            (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0)) := by
  classical
  have hcenter : (toEuclidean (E := E)) (extChartAt I x x) ∈
      chartTargetEuclid (I := I) (M := M) x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) x (mem_chart_source H x)
  have hround : (extChartAt I x).symm
      ((toEuclidean (E := E)).symm ((toEuclidean (E := E)) (extChartAt I x x))) = x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) x (mem_chart_source H x)
  have hsymm : ((toEuclidean (E := E)).symm ((toEuclidean (E := E)) (extChartAt I x x))) =
      extChartAt I x x := (toEuclidean (E := E)).symm_apply_apply _
  unfold Elliptic.TensorRegularity.CovDeriv.secondCovDerivLowerOrderGradCoeff
  rw [lowerOrderCoeff02_eqOn_chartChristoffelEuclid (I := I) (M := M) g₀ x m Jdx Jdx' hcenter]
  simp only [chartChristoffelEuclid_def, hsymm]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma valueCoeff02_center_eq
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (m a : Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin 2 → Fin (Module.finrank ℝ E)) :
    Elliptic.TensorRegularity.CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g₀ 0 2 x m a ![] ![] Jdx Jdx'
        (toEuclidean (E := E) (extChartAt I x x)) =
      - (euclidPartial (E := E) a
              (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0))
              (toEuclidean (E := E) (extChartAt I x x)) *
            (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)
          + euclidPartial (E := E) a
              (chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1))
              (toEuclidean (E := E) (extChartAt I x x)) *
            (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0)) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) x) :=
    chartTargetEuclid_isOpen (I := I) (M := M) x
  have hcenter : (toEuclidean (E := E)) (extChartAt I x x) ∈
      chartTargetEuclid (I := I) (M := M) x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) x (mem_chart_source H x)
  unfold Elliptic.TensorRegularity.CovDeriv.secondCovDerivLowerOrderValueCoeff
  have heq : Set.EqOn
      (Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g₀ 0 2 x m ![] ![] Jdx Jdx')
      (fun y =>
        - (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0) y *
              (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)
            + chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1) y *
              (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0)))
      (chartTargetEuclid (I := I) (M := M) x) :=
    lowerOrderCoeff02_eqOn_chartChristoffelEuclid (I := I) (M := M) g₀ x m Jdx Jdx'
  rw [euclidPartial_def,
    Filter.EventuallyEq.fderiv_eq (heq.eventuallyEq_of_mem (hopen.mem_nhds hcenter))]
  rw [← euclidPartial_def]
  have hd0 : DifferentiableAt ℝ
      (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0))
      (toEuclidean (E := E) (extChartAt I x x)) :=
    ((chartChristoffelEuclid_contDiffOn (I := I) g₀ x (Jdx 0) m (Jdx' 0)).differentiableOn
      (by norm_cast)).differentiableAt (hopen.mem_nhds hcenter)
  have hd1 : DifferentiableAt ℝ
      (chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1))
      (toEuclidean (E := E) (extChartAt I x x)) :=
    ((chartChristoffelEuclid_contDiffOn (I := I) g₀ x (Jdx 1) m (Jdx' 1)).differentiableOn
      (by norm_cast)).differentiableAt (hopen.mem_nhds hcenter)
  rw [show (fun y =>
        - (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0) y *
              (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)
            + chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1) y *
              (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0))) =
      (fun y =>
        (chartChristoffelEuclid (I := I) g₀ x (Jdx 0) m (Jdx' 0) y *
            (- (if Jdx 1 = Jdx' 1 then (1 : ℝ) else 0)))
          + (chartChristoffelEuclid (I := I) g₀ x (Jdx 1) m (Jdx' 1) y *
            (- (if Jdx 0 = Jdx' 0 then (1 : ℝ) else 0)))) from by
    funext y; ring]
  rw [euclidPartial_add a
    (hd0.mul_const _) (hd1.mul_const _)]
  rw [euclidPartial_def, euclidPartial_def, fderiv_mul_const hd0 _, fderiv_mul_const hd1 _,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← euclidPartial_def, ← euclidPartial_def]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
lemma firstOrderCovariantDerivativeCorrection_center_eq
    (g₀ : SmoothRiemannianMetric I M) (h : SmoothCcTensor g₀ 0 2) (x : M)
    (a b c : Fin (Module.finrank ℝ E)) :
    firstOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ h x ![a, b, c] =
      (- ∑ r : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a b r (extChartAt I x x) *
            Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![r, c] x)
      + (- ∑ r : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a c r (extChartAt I x x) *
            Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![b, r] x) := by
  classical
  rw [firstOrderCovariantDerivativeCorrection]
  rw [show (Matrix.vecTail (![a, b, c] : Fin (2 + 1) → Fin (Module.finrank ℝ E))) = ![b, c] from by
    funext j; fin_cases j <;> rfl]
  rw [show (![a, b, c] : Fin (2 + 1) → Fin (Module.finrank ℝ E)) 0 = a from rfl]
  exact Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.covDerivLowerOrderTerm_rankZeroTwo_center_eq (I := I) (M := M) g₀ h x a b c

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma sum_two_slot_indicator_collapse
    (Cc Cd : Fin (Module.finrank ℝ E) → ℝ)
    (F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
    (c d : Fin (Module.finrank ℝ E)) :
    (∑ J' : Fin 2 → Fin (Module.finrank ℝ E),
        (Cc (J' 0) * (if d = J' 1 then (1 : ℝ) else 0) +
          Cd (J' 1) * (if c = J' 0 then (1 : ℝ) else 0)) *
          F (J' 0) (J' 1)) =
      (∑ a0 : Fin (Module.finrank ℝ E), Cc a0 * F a0 d) +
        (∑ a1 : Fin (Module.finrank ℝ E), Cd a1 * F c a1) := by
  classical
  rw [← (finTwoArrowEquiv (Fin (Module.finrank ℝ E))).symm.sum_comp
    (fun J' : Fin 2 → Fin (Module.finrank ℝ E) =>
      (Cc (J' 0) * (if d = J' 1 then (1 : ℝ) else 0) +
        Cd (J' 1) * (if c = J' 0 then (1 : ℝ) else 0)) *
        F (J' 0) (J' 1))]
  rw [Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinner : ∀ a0 : Fin (Module.finrank ℝ E),
      (∑ a1 : Fin (Module.finrank ℝ E),
        (Cc a0 * (if d = a1 then (1 : ℝ) else 0) +
          Cd a1 * (if c = a0 then (1 : ℝ) else 0)) * F a0 a1) =
        Cc a0 * F a0 d +
          (if c = a0 then (1 : ℝ) else 0) * (∑ a1 : Fin (Module.finrank ℝ E), Cd a1 * F a0 a1) := by
    intro a0
    rw [show (∑ a1 : Fin (Module.finrank ℝ E),
          (Cc a0 * (if d = a1 then (1 : ℝ) else 0) +
            Cd a1 * (if c = a0 then (1 : ℝ) else 0)) * F a0 a1) =
        (∑ a1 : Fin (Module.finrank ℝ E),
          Cc a0 * (if d = a1 then (1 : ℝ) else 0) * F a0 a1) +
        (∑ a1 : Fin (Module.finrank ℝ E),
          (if c = a0 then (1 : ℝ) else 0) * (Cd a1 * F a0 a1)) from by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a1 _ => ?_); ring]
    congr 1
    · rw [Finset.sum_eq_single d]
      · rw [ite_eq_left rfl]; ring
      · intro a1 _ ha1; rw [ite_eq_right (fun h => ha1 h.symm)]; ring
      · intro h; exact absurd (Finset.mem_univ d) h
    · rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a0 _ => hinner a0)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single c]
  · rw [ite_eq_left rfl, one_mul]
  · intro a0 _ ha0; rw [ite_eq_right (fun h => ha0 h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ c) h

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma secondOrderCovariantDerivativePairTerm1_center_eq
    (g₀ : SmoothRiemannianMetric I M) (h : SmoothCcTensor g₀ 0 2) (x : M)
    (a b c d : Fin (Module.finrank ℝ E)) :
    euclidPartial (E := E) a
        (fun y' => Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 2 h x b ![] ![c, d] y')
        (toEuclidean (E := E) (extChartAt I x x)) =
      ((- ∑ r : Fin (Module.finrank ℝ E),
            euclidPartial (E := E) a
                (chartChristoffelEuclid (I := I) g₀ x c b r)
                (toEuclidean (E := E) (extChartAt I x x)) *
              Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![r, d] x)
        + (- ∑ r : Fin (Module.finrank ℝ E),
            euclidPartial (E := E) a
                (chartChristoffelEuclid (I := I) g₀ x d b r)
                (toEuclidean (E := E) (extChartAt I x x)) *
              Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, r] x))
      + ((- ∑ r : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x c b r (extChartAt I x x) *
              euclidPartial (E := E) a
                (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                  ![r, d]))
                (toEuclidean (E := E) (extChartAt I x x)))
        + (- ∑ r : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x d b r (extChartAt I x x) *
              euclidPartial (E := E) a
                (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                  ![c, r]))
                (toEuclidean (E := E) (extChartAt I x x)))) := by
  classical
  set Y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (E := E) (extChartAt I x x) with hY
  have hcenter : Y ∈ chartTargetEuclid (I := I) (M := M) x := by
    rw [hY]; exact Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) x
      (mem_chart_source H x)
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) x) :=
    chartTargetEuclid_isOpen (I := I) (M := M) x
  rw [Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.euclidPartial_covDerivLowerOrderTerm_rankZeroTwo_center_eq_sum (I := I) (M := M) g₀ h x a b c d]
  have : Unique (Fin 0 → Fin (Module.finrank ℝ E)) :=
    ⟨⟨![]⟩, fun f => by funext j; exact absurd j.2 (by simp)⟩
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (![] : Fin 0 → Fin (Module.finrank ℝ E))]
  · have hraweq : ∀ J' : Fin 2 → Fin (Module.finrank ℝ E),
        Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid (I := I) (M := M) g₀ 0 2 x h ![] J' Y =
          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] J' x := by
      intro J'
      rw [hY, Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid_def,
        Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) x (mem_chart_source H x)]
    have hdReq : ∀ J' : Fin 2 → Fin (Module.finrank ℝ E),
        euclidPartial (E := E) a (Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid (I := I) (M := M) g₀ 0 2 x h ![] J') Y =
          euclidPartial (E := E) a
            (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] J'))
              Y := by
      intro J'
      have heqraw : Set.EqOn (Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid (I := I) (M := M) g₀ 0 2 x h ![] J')
          (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] J'))
          (chartTargetEuclid (I := I) (M := M) x) :=
        Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid_eqOn_chartPushed (I := I) (M := M) g₀ 0 2 x h ![] J'
      rw [euclidPartial_def, euclidPartial_def,
        Filter.EventuallyEq.fderiv_eq (heqraw.eventuallyEq_of_mem (hopen.mem_nhds hcenter))]
    have hsummand : ∀ J' : Fin 2 → Fin (Module.finrank ℝ E),
        Elliptic.TensorRegularity.CovDeriv.secondCovDerivLowerOrderValueCoeff (I := I) (M := M) g₀ 0 2 x b a ![] ![] ![c, d] J' Y *
            Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid (I := I) (M := M) g₀ 0 2 x h ![] J' Y +
          Elliptic.TensorRegularity.CovDeriv.secondCovDerivLowerOrderGradCoeff (I := I) (M := M) g₀ 0 2 x b ![] ![] ![c, d] J' Y *
            euclidPartial (E := E) a (Elliptic.TensorRegularity.CovDeriv.rawComponentEuclid (I := I) (M := M) g₀ 0 2 x h ![] J') Y =
          (((fun r => - euclidPartial (E := E) a (chartChristoffelEuclid (I := I) g₀ x c b r) Y)
            (J' 0) *
                (if d = J' 1 then (1 : ℝ) else 0) +
              (fun r => - euclidPartial (E := E) a (chartChristoffelEuclid (I := I) g₀ x d b r) Y)
                (J' 1) *
                (if c = J' 0 then (1 : ℝ) else 0)) *
            (fun p q => Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![p, q] x) (J' 0)
              (J' 1)) +
          (((fun r => - ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x c b r (extChartAt I x x)) (J' 0) *
                (if d = J' 1 then (1 : ℝ) else 0) +
              (fun r => - ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x d b r (extChartAt I x x)) (J' 1) *
                (if c = J' 0 then (1 : ℝ) else 0)) *
            (fun p q => euclidPartial (E := E) a
              (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                ![p, q])) Y)
              (J' 0) (J' 1)) := by
      intro J'
      have hv := valueCoeff02_center_eq (I := I) (M := M) g₀ x b a ![c, d] J'
      have hg := gradCoeff02_center_eq (I := I) (M := M) g₀ x b ![c, d] J'
      have hJeq : (![J' 0, J' 1] : Fin 2 → Fin (Module.finrank ℝ E)) = J' := by
        funext j; fin_cases j <;> rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hY] at hv hg
      rw [hv, hg, hraweq J', hdReq J']
      simp only [hJeq]
      by_cases hd : d = J' 1 <;> by_cases hc : c = J' 0 <;>
        simp only [hd, hc, ite_true, ite_false] <;> ring
    rw [Finset.sum_congr rfl (fun J' _ => hsummand J')]
    rw [Finset.sum_add_distrib]
    rw [sum_two_slot_indicator_collapse
        (fun r => - euclidPartial (E := E) a (chartChristoffelEuclid (I := I) g₀ x c b r) Y)
        (fun r => - euclidPartial (E := E) a (chartChristoffelEuclid (I := I) g₀ x d b r) Y)
        (fun p q => Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![p, q] x) c d,
      sum_two_slot_indicator_collapse
        (fun r => - ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x c b r (extChartAt I x x))
        (fun r => - ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x d b r (extChartAt I x x))
        (fun p q => euclidPartial (E := E) a
          (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![p, q])) Y)
            c d]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_) <;>
      refine Finset.sum_congr rfl (fun r _ => ?_) <;> ring
  · intro b' _ hb'
    exact absurd (Subsingleton.elim b' ![]) hb'
  · intro hcontra; exact absurd (Finset.mem_univ _) hcontra

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rawCompCovGrad03_center_eq
    (g₀ : SmoothRiemannianMetric I M) (h : SmoothCcTensor g₀ 0 2) (x : M)
    (p q r : Fin (Module.finrank ℝ E)) :
    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x ![] ![p, q, r] x =
      euclidPartial (E := E) p
          (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![q, r]))
          (toEuclidean (E := E) (extChartAt I x x))
        + ((- ∑ t : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x p q t (extChartAt I x x) *
                Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, r] x)
          + (- ∑ t : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x p r t (extChartAt I x x) *
                Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![q, t] x)) := by
  classical
  have hcenter : (toEuclidean (E := E)) (extChartAt I x x) ∈
      chartTargetEuclid (I := I) (M := M) x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) (M := M) x (mem_chart_source H x)
  have hround : (extChartAt I x).symm
      ((toEuclidean (E := E)).symm ((toEuclidean (E := E)) (extChartAt I x x))) = x :=
    Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt (I := I) (M := M) x (mem_chart_source H x)
  rw [show Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x ![] ![p, q, r] x =
      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x ![] ![p, q, r]
        ((extChartAt I x).symm
          ((toEuclidean (E := E)).symm ((toEuclidean (E := E)) (extChartAt I x x)))) from by
    rw [hround] ]
  rw [Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.tensorChartComponentRaw_covGrad (I := I) (M := M) g₀ 0 2 h x ![] ![p, q, r] hcenter]
  rw [show (Matrix.vecTail (![p, q, r] : Fin (2 + 1) → Fin (Module.finrank ℝ E))) = ![q, r] from by
    funext j; fin_cases j <;> rfl]
  rw [show (![p, q, r] : Fin (2 + 1) → Fin (Module.finrank ℝ E)) 0 = p from rfl]
  rw [Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.covDerivLowerOrderTerm_rankZeroTwo_center_eq (I := I) (M := M) g₀ h x p q r]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma secondOrderCovariantDerivativePairTerm2_center_eq
    (g₀ : SmoothRiemannianMetric I M) (h : SmoothCcTensor g₀ 0 2) (x : M)
    (a b c d : Fin (Module.finrank ℝ E)) :
    Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x a ![] ![b, c, d]
        (toEuclidean (E := E) (extChartAt I x x)) =
      (- ∑ r : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a b r (extChartAt I x x) *
            (euclidPartial (E := E) r
                (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                  ![c, d]))
                (toEuclidean (E := E) (extChartAt I x x))
              + ((- ∑ t : Fin (Module.finrank ℝ E),
                    ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x r c t (extChartAt I x x) *
                      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, d] x)
                + (- ∑ t : Fin (Module.finrank ℝ E),
                    ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x r d t (extChartAt I x x) *
                      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, t] x))))
      + (- ∑ r : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a c r (extChartAt I x x) *
            (euclidPartial (E := E) b
                (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                  ![r, d]))
                (toEuclidean (E := E) (extChartAt I x x))
              + ((- ∑ t : Fin (Module.finrank ℝ E),
                    ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b r t (extChartAt I x x) *
                      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, d] x)
                + (- ∑ t : Fin (Module.finrank ℝ E),
                    ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b d t (extChartAt I x x) *
                      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![r, t] x))))
      + (- ∑ r : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a d r (extChartAt I x x) *
            (euclidPartial (E := E) b
                (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                  ![c, r]))
                (toEuclidean (E := E) (extChartAt I x x))
              + ((- ∑ t : Fin (Module.finrank ℝ E),
                    ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b c t (extChartAt I x x) *
                      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, r] x)
                + (- ∑ t : Fin (Module.finrank ℝ E),
                    ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b r t (extChartAt I x x) *
                      Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, t] x)))) := by
  classical
  rw [Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.covDerivLowerOrderTerm_rankZeroThree_center_eq (I := I) (M := M) g₀
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x a b c d]
  rw [show (∑ r : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a b r (extChartAt I x x) *
          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x ![] ![r, c, d] x) =
      ∑ r : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a b r (extChartAt I x x) *
          (euclidPartial (E := E) r
              (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                ![c, d]))
              (toEuclidean (E := E) (extChartAt I x x))
            + ((- ∑ t : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x r c t (extChartAt I x x) *
                    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, d] x)
              + (- ∑ t : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x r d t (extChartAt I x x) *
                    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, t] x))) from by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [rawCompCovGrad03_center_eq (I := I) (M := M) g₀ h x r c d] ]
  rw [show (∑ r : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a c r (extChartAt I x x) *
          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x ![] ![b, r, d] x) =
      ∑ r : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a c r (extChartAt I x x) *
          (euclidPartial (E := E) b
              (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                ![r, d]))
              (toEuclidean (E := E) (extChartAt I x x))
            + ((- ∑ t : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b r t (extChartAt I x x) *
                    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, d] x)
              + (- ∑ t : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b d t (extChartAt I x x) *
                    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![r, t] x))) from by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [rawCompCovGrad03_center_eq (I := I) (M := M) g₀ h x b r d] ]
  rw [show (∑ r : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a d r (extChartAt I x x) *
          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 h) x ![] ![b, c, r] x) =
      ∑ r : Fin (Module.finrank ℝ E),
        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a d r (extChartAt I x x) *
          (euclidPartial (E := E) b
              (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                ![c, r]))
              (toEuclidean (E := E) (extChartAt I x x))
            + ((- ∑ t : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b c t (extChartAt I x x) *
                    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, r] x)
              + (- ∑ t : Fin (Module.finrank ℝ E),
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b r t (extChartAt I x x) *
                    Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, t] x))) from by
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [rawCompCovGrad03_center_eq (I := I) (M := M) g₀ h x b c r] ]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma secondOrderCovariantDerivativeCorrection_center_eq
    (g₀ : SmoothRiemannianMetric I M) (h : SmoothCcTensor g₀ 0 2) (x : M)
    (a b c d : Fin (Module.finrank ℝ E)) :
    secondOrderCovariantDerivativeCorrection (I := I) (M := M) g₀ h x ![a, b, c, d] =
      (((- ∑ r : Fin (Module.finrank ℝ E),
              euclidPartial (E := E) a
                  (chartChristoffelEuclid (I := I) g₀ x c b r)
                  (toEuclidean (E := E) (extChartAt I x x)) *
                Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![r, d] x)
          + (- ∑ r : Fin (Module.finrank ℝ E),
              euclidPartial (E := E) a
                  (chartChristoffelEuclid (I := I) g₀ x d b r)
                  (toEuclidean (E := E) (extChartAt I x x)) *
                Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, r] x))
        + ((- ∑ r : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x c b r (extChartAt I x x) *
                euclidPartial (E := E) a
                  (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                    ![r, d]))
                  (toEuclidean (E := E) (extChartAt I x x)))
          + (- ∑ r : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x d b r (extChartAt I x x) *
                euclidPartial (E := E) a
                  (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                    ![c, r]))
                  (toEuclidean (E := E) (extChartAt I x x)))))
      + ((- ∑ r : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a b r (extChartAt I x x) *
              (euclidPartial (E := E) r
                  (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                    ![c, d]))
                  (toEuclidean (E := E) (extChartAt I x x))
                + ((- ∑ t : Fin (Module.finrank ℝ E),
                      ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x r c t (extChartAt I x x) *
                        Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, d] x)
                  + (- ∑ t : Fin (Module.finrank ℝ E),
                      ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x r d t (extChartAt I x x) *
                        Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, t] x))))
        + ((- ∑ r : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a c r (extChartAt I x x) *
                (euclidPartial (E := E) b
                    (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                      ![r, d]))
                    (toEuclidean (E := E) (extChartAt I x x))
                  + ((- ∑ t : Fin (Module.finrank ℝ E),
                        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b r t (extChartAt I x x) *
                          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, d] x)
                    + (- ∑ t : Fin (Module.finrank ℝ E),
                        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b d t (extChartAt I x x) *
                          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![r, t] x))))
          + (- ∑ r : Fin (Module.finrank ℝ E),
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x a d r (extChartAt I x x) *
                (euclidPartial (E := E) b
                    (Integration.Measure.Chart.chartPushedRaw I x (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![]
                      ![c, r]))
                    (toEuclidean (E := E) (extChartAt I x x))
                  + ((- ∑ t : Fin (Module.finrank ℝ E),
                        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b c t (extChartAt I x x) *
                          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![t, r] x)
                    + (- ∑ t : Fin (Module.finrank ℝ E),
                        ChartBridge.Christoffel.chartChristoffel (I := I) g₀ x b r t (extChartAt I x x) *
                          Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g₀ 0 2 h x ![] ![c, t]
                            x)))))) := by
  classical
  rw [secondOrderCovariantDerivativeCorrection]
  rw [show (Matrix.vecTail (![a, b, c, d] : Fin (2 + 2) → Fin (Module.finrank ℝ E))) = ![b, c, d]
    from by
    funext j; fin_cases j <;> rfl]
  rw [show (Matrix.vecTail (![b, c, d] : Fin (2 + 1) → Fin (Module.finrank ℝ E))) = ![c, d] from by
    funext j; fin_cases j <;> rfl]
  rw [show (![a, b, c, d] : Fin (2 + 2) → Fin (Module.finrank ℝ E)) 0 = a from rfl]
  rw [show (![b, c, d] : Fin (2 + 1) → Fin (Module.finrank ℝ E)) 0 = b from rfl]
  rw [secondOrderCovariantDerivativePairTerm1_center_eq (I := I) (M := M) g₀ h x a b c d]
  rw [secondOrderCovariantDerivativePairTerm2_center_eq (I := I) (M := M) g₀ h x a b c d]
  ring




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField

end

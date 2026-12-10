module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.MetricDifference
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinder
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum

@[expose] public section

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow

abbrev Model := (𝓡 2).prod 𝓘(ℝ)
private abbrev Param := EuclideanSpace ℝ (Fin 2) × ℝ
abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := 𝓡 3) (M := M))
  {g : SmoothRiemannianMetric (𝓡 3) M} {δ : ℝ} {k : ℕ} {x₀ : M}
  (d : normalizedDatum g x₀ δ k)

def cylinderBufferSolution (δ : ℝ) :
    SolutionBasic.SolutionFamily (I := Model) (M := bufferedCylinder δ) :=
  ({ metric := shrinkingCylinderMetric (E := Space) } :
    SolutionBasic.SolutionFamily (I := Model) (M := Metric.sphere (0 : Space) 1 × ℝ)).localPullback
        Subtype.val (DifferentialGeometry.isLocalDiffeomorph_subtype_val (bufferedCylinder δ))

theorem cylinderBufferSolution_isSolutionOn (δ : ℝ) : IsSolutionOn (cylinderBufferSolution δ) (Analysis.TimeInterval.RealTimeInterval.closedOpen (-2) 1 (by norm_num)) := by
  have : IsManifold Model ∞ (Metric.sphere (0 : Space) 1 × ℝ) := inferInstance
  have : T2Space (Metric.sphere (0 : Space) 1 × ℝ) := inferInstance
  have : IsManifold Model ∞ (bufferedCylinder δ) := inferInstance
  have : IsManifold Model 1 (bufferedCylinder δ) := inferInstance
  have : T2Space (bufferedCylinder δ) := inferInstance
  exact (shrinkingCylinderMetric_isSolutionOn_interval (E := Space) (by norm_num : (-2 : ℝ) < 1)
    le_rfl).localPullback Subtype.val
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val (bufferedCylinder δ))

theorem cylinderBufferSolution_metric_zero (δ : ℝ) :
    (cylinderBufferSolution δ).metric 0 = referenceMetric δ := by
  have : IsManifold Model ∞ (Metric.sphere (0 : Space) 1 × ℝ) := inferInstance
  have : T2Space (Metric.sphere (0 : Space) 1 × ℝ) := inferInstance
  have : IsManifold Model ∞ (bufferedCylinder δ) := inferInstance
  have : T2Space (bufferedCylinder δ) := inferInstance
  change localPullMetric (shrinkingCylinderMetric (E := Space) 0) Subtype.val
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val (bufferedCylinder δ)) = referenceMetric δ
  rw [localPullMetric_subtype_val,shrinkingCylinderMetric_zero]
  rfl

private theorem cylinder_metric_error_from_terminal
    {D : Analysis.TimeInterval.RealTimeInterval} (U : SolutionBasic.SolutionFamily (I := Model) (M := bufferedCylinder δ))
    (hU : IsSolutionOn U D) (hc : Icc (-1 : ℝ) 0 ⊆ D.carrier)
    (hr : Ioo (-1 : ℝ) 0 ⊆ D.regular) (q : ℕ) (x : bufferedCylinder δ) {L : ℝ}
    (hb : ∀ t ∈ Ioo (-1 : ℝ) 0,
      Real.sqrt (normSq0S (referenceMetric δ) x (q + 2)
        ((Convergence.CovariantDerivative.covDerivOfField (referenceMetric δ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionRicField U t) q) x -
         (Convergence.CovariantDerivative.covDerivOfField (referenceMetric δ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionRicField (cylinderBufferSolution δ) t) q) x)) ≤ L)
    {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) 0) :
    metricDerivNorm q (U.metric t) ((cylinderBufferSolution δ).metric t) (referenceMetric δ) x ≤
      metricDerivNorm q (U.metric 0) (referenceMetric δ) (referenceMetric δ) x + 2 * L * (-t) := by
  let : SigmaCompactSpace (bufferedCylinder δ) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen Model (bufferedCylinder δ).isOpen)
  have : IsManifold Model ∞ (bufferedCylinder δ) := inferInstance
  have : IsManifold Model 1 (bufferedCylinder δ) := inferInstance
  have : T2Space (bufferedCylinder δ) := inferInstance
  have hmc : Icc (-1 : ℝ) 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen (-2) 1 (by norm_num)).carrier := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hmr : Ioo (-1 : ℝ) 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen (-2) 1 (by norm_num)).regular := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  calc
    _ ≤ metricDerivNorm q (U.metric 0) ((cylinderBufferSolution δ).metric 0)
        (referenceMetric δ) x + 2 * L * (0 - t) := by
      exact metricDerivNorm_le_terminal_add_of_ricci_difference_bound
        (E := Param) (I := Model)
        (M := bufferedCylinder δ) (D := D)
        (D' := Analysis.TimeInterval.RealTimeInterval.closedOpen (-2) 1 (by norm_num))
        U (cylinderBufferSolution δ) hU (cylinderBufferSolution_isSolutionOn δ)
        (referenceMetric δ) q x (by norm_num : (-1 : ℝ) < 0) hc hmc hr hmr hb ht
    _ = _ := by rw [cylinderBufferSolution_metric_zero,zero_sub]

theorem fixed_neck_chart_metric_error_le_of_ricci_difference
    (hS : IsSolutionOn S D)
    (Phi : bufferedCylinder δ → M) (hPhi : IsLocalDiffeomorph Model (𝓡 3) ∞ Phi)
    (hterminal : localPullMetric (S.metric 0) Phi hPhi = d.normalizedMetric)
    (hcarrier : Icc (-1 : ℝ) 0 ⊆ D.carrier)
    (hregular : Ioo (-1 : ℝ) 0 ⊆ D.regular)
    (q : ℕ) (hq : q ≤ k) (x : bufferedCylinder δ) (hx : x ∈ controlledCylinder δ)
    {L : ℝ}
    (hbound : ∀ v ∈ Ioo (-1 : ℝ) 0,
      Real.sqrt (normSq0S (referenceMetric δ) x (q + 2)
        ((Convergence.CovariantDerivative.covDerivOfField (referenceMetric δ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionRicField (S.localPullback Phi hPhi) v) q) x -
         (Convergence.CovariantDerivative.covDerivOfField (referenceMetric δ) (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionRicField (cylinderBufferSolution δ) v) q) x)) ≤ L)
    {v : ℝ} (hv : v ∈ Ioc (-1 : ℝ) 0) :
    metricDerivNorm q ((S.localPullback Phi hPhi).metric v)
      ((cylinderBufferSolution δ).metric v) (referenceMetric δ) x < δ + 2 * L * (-v) := by
  have : IsManifold Model ∞ (bufferedCylinder δ) := inferInstance
  have : IsManifold Model 1 (bufferedCylinder δ) := inferInstance
  have : T2Space (bufferedCylinder δ) := inferInstance
  let SPB : SolutionBasic.SolutionFamily (I := Model) (M := bufferedCylinder δ) := S.localPullback Phi hPhi
  have hb := cylinder_metric_error_from_terminal SPB
    (hS.localPullback Phi hPhi) hcarrier hregular q x hbound hv
  have hzero : metricDerivNorm q (SPB.metric 0)
      (referenceMetric δ) (referenceMetric δ) x < δ := by
    change metricDerivNorm q (localPullMetric (S.metric 0) Phi hPhi) _ _ _ < _
    rw [hterminal]
    exact metricDerivNorm_lt_of_sup_lt (controlledCylinder δ) k d.normalizedMetric
      (referenceMetric δ) (referenceMetric δ) d.error_lt hq hx
  exact hb.trans_lt (add_lt_add_left hzero (2 * L * (-v)))

end DifferentialGeometry.RicciFlow

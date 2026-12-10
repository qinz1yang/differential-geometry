module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.CylinderPinchingLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.TerminalCylinder
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section


set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Compactness.Limits

open Set Filter _root_.Bundle
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {δ : ℕ → ℝ}

theorem exists_subsequence_converges_to_shrinkingCylinder_of_neck_terminal_convergence
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : ∀ n : ℕ, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) D)
    {a : ℝ} (ha : a < 0)
    (hslab : Icc a 0 ⊆ D.carrier) (hreg : Ico a 0 ⊆ D.regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (hcurv : ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc a 0, ∀ x ∈ K, CurvatureOperator.Derivatives.curvDerivNorm q ((S n i).metric t) x ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a 0 →
      (fun i => ((S n (i - N n)).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (Q : ℕ → ℝ) (hQpos : ∀ i, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinching : ∀ n, ∀ t ∈ Icc a 0, ∀ᶠ i in atTop, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n),
      curvatureOperatorLowerBoundAt ((S n i).metric t) x
        (metricAlgebraicCurvatureTensorAt ((S n i).metric t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q (i + N n)) Phi
          (metricScalarAt ((S n i).metric t) x)))
    {C : ℝ}
    (hbound : ∀ n, ∀ t ∈ Icc a 0, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n), ∀ᶠ i in atTop,
      normSq0S ((S n i).metric t) x 4 (metricRm04At ((S n i).metric t) x) ≤ C) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧
      ∀ n, ∀ K : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc a 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
            (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) < η := by
  obtain ⟨rho, hrho, G, hGzero, hGsol, hcone, _, _, hRm, hconv⟩ :=
    exists_global_complete_nonnegative_neck_limit_of_curvature_bound
      hδ hδlim S hS ha hslab hreg hterminal hcurv N hcompat hPhi Q hQpos hQ hpinching hbound
  let T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder) := { metric := G }
  have hzero : T.metric 0 = Geometry.Metric.roundCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2) :=
    hGzero.trans DifferentialGeometry.Geometry.Neck.roundCylinderMetric_eq_geometry
  have hmodel := metric_eq_shrinkingCylinderMetric_of_terminal_roundCylinderMetric
    T hGsol ha Subset.rfl Subset.rfl hcone
    ⟨100 ^ 2 * (9 * Real.sqrt C) ^ 2, by positivity, hRm⟩ hzero
  refine ⟨rho, hrho, ?_⟩
  intro n K hK p η hη
  obtain ⟨j, hj⟩ := hconv n K hK p η hη
  refine ⟨j, fun i hi t ht => ?_⟩
  have h := hj i hi t ht
  have heq : G t = DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t := hmodel t ht
  rwa [heq] at h

end DifferentialGeometry.RicciFlow.Compactness.Limits
